import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s34846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138728) (lf 90117) (lf 90117)) (node (lf 126456052375714) (lf 123158187999296) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166964745) (lf 1103492972534120516) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958125) (lf 999900283084193824) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 954873081494143048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8043681238323460374586) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 792708307113869320) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 116558434312338) (lf 8043699234030272217112) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957843482) (lf 8265123241897275113548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867162) (lf 765688907835981836) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359031)) (node (node (lf 14966579355) (lf 102266124582956) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1103492969312894996) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 7453340371076686266388) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408225))) (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 125358016593996) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 6493884492663606050824) (lf 113813212455107) (lf 113813212455107)) (node (lf 111830139851395718072385586) (lf 828753601907441700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302673) (lf 116557561544788) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 8265042170506912530496) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 909801896888844296) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 909820588586516522) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233353) (lf 918828887084204072) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953559213) (lf 9150593983432754987092) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 891789697402585100) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 123705863905425) (lf 7527172396562072010796) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 1103492970118201376) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 7010483408616565243930) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359083))) (node (node (node (lf 13221601413) (lf 15301640203) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 126458870415456) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 6493947543058389352456) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 101166076264484) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 7822338331533634011208) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14967005383) (lf 666609716033650700) (lf 14967005383) (lf 14967005383)) (node (lf 3375389) (lf 909835988728627270) (lf 3375389) (lf 3375389))) (node (node (lf 6107160603) (lf 864791188308672552) (lf 6107160603) (lf 6107160603)) (node (lf 106115691372703) (lf 1103478674856214536) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 828750302298767380) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 11476983971) (lf 8486484153190006341676) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 1103512761596231716) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 828755800259641370) (lf 16711983305) (lf 16711983305)) (lf 3539315))) (node (node (node (lf 83572548509828) (lf 1116992772475125814) (lf 83572548509828) (lf 83572548509828)) (node (lf 8707709976289488437388) (lf 8043699250522946633782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 738665111048454152) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 90165859713060) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 8264961083723387158552) (lf 12013707411) (lf 12013707411)) (node (lf 12819292327) (lf 981894677043822664) (lf 12819292327) (lf 12819292327)) (node (lf 12691900407449987383320) (lf 828750301761896460) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3309863) (lf 909834882774548548) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873855795212) (lf 954875276826345512) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 175926222913568) (lf 1103478675124649996) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212065) (lf 738671708655091732) (lf 123710025212065) (lf 123710025212065)) (lf 3539285)) (node (node (lf 1026915284114751620) (lf 12214681654) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 1103486374122078256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315497005) (lf 828752502127362080) (lf 7315497005) (lf 7315497005)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 9329000488) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 134703462613062) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973843120) (lf 7453367399271520305184) (lf 15973843120) (lf 15973843120))) (node (node (lf 112711552835717) (lf 1008916277022687304) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 900822187169611834) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 101164197216264) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3547567) (lf 882796792335859750) (lf 3547567) (lf 3547567))) (node (node (lf 12282175635) (lf 8265096191712208519192) (lf 12282175635) (lf 12282175635)) (node (lf 103916399648923) (lf 8412724216084984234060) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 855785093665898508) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 720660610626617370) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 882786896731209748) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 12483387450) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 119860995244116) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 630578719991365640) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 747687703466000420) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 7822338327135587500096) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 1071931485487562760) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 101166881570864) (lf 3260687) (lf 3260687))) (node (node (lf 10268876937) (lf 12214255656) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244527) (lf 9150593986731289870426) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 5903651739295679725588) (lf 14832804045) (lf 14832804045)) (lf 3178821)) (node (node (lf 1008894837821472912) (lf 8412616112101741101100) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926090784102505085681668) (lf 1103473179177041956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 720660608143589402) (lf 16040911047) (lf 16040911047)) (lf 3506539))) (node (node (node (lf 73735) (lf 868359) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 15301689444) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 6051252706886319079432) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716307161204) (lf 7453340379872779288612) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5436219409) (lf 112160387203096) (lf 5436219409) (lf 5436219409)) (node (lf 1396149973036711974) (lf 8486421118188385828936) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14899888326) (lf 6051225687487578062860) (lf 14899888326) (lf 14899888326)) (node (lf 3490077) (lf 111063023157322) (lf 3490077) (lf 3490077))) (node (node (lf 120409073901723) (lf 954865381221548072) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 1103490769484300296) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 7453205263087864905748) (lf 14967070879) (lf 14967070879)) (lf 3490125)) (node (node (lf 15235113123) (lf 1026915280154820652) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 1103486373450989606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930565173291) (lf 891813891624452122) (lf 59930565173291) (lf 59930565173291)) (lf 3424633))) (node (node (node (lf 109961364504713) (lf 102263910383674) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228259887) (lf 8043735279319965663286) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 7231871349203642138632) (lf 6375989323) (lf 6375989323)) (node (lf 134156258083004) (lf 7453250308979743342630) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1728659) (lf 837753100688637976) (lf 1728659) (lf 1728659)) (node (lf 136901614297241) (lf 9150593976835685220424) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 7453205258689818394636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 8191264204709729747014) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1008922871206674472) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 1103492968776024076) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101313184) (lf 828753600833699860) (lf 15101313184) (lf 15101313184)) (lf 3359067)) (node (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 134702926594110) (lf 13893181639) (lf 13893181639)) (node (lf 15906676941) (lf 828753601639006240) (lf 15906676941) (lf 15906676941)) (lf 116557561364487)))) (node (node (node (node (lf 1204357) (lf 819749699509993516) (lf 1204357) (lf 1204357)) (node (lf 1333088032240467976) (lf 123158724870216) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512009) (lf 134705073340496) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 891800692518862880) (lf 974947) (lf 974947))) (node (node (lf 918828891447050372) (lf 981896878281670732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622121) (lf 8265123232001670463546) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 7453340364479616499720) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 909818390100131878) (lf 3227913) (lf 3227913))) (node (node (lf 12282224787) (lf 9150566928849641881624) (lf 12282224787) (lf 12282224787)) (node (lf 102816351084699) (lf 1026932872340865100) (lf 102816351084699) (lf 102816351084699)) (node (lf 761947) (lf 101164465651724) (lf 761947) (lf 761947)) (lf 3506491)) (node (node (lf 6509830161) (lf 126455380754476) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 909811794976522266) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 909808494495481876) (lf 15369789605) (lf 15369789605)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 14227947604) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 6124985639985762959368) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 828759099465662500) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 1117019160754192486) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 9150539929242110165056) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 6124985642184786214924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3424537) (lf 882802289357127728) (lf 3424537) (lf 3424537))) (node (node (lf 12416393353) (lf 13690830888) (lf 12416393353) (lf 12416393353)) (node (lf 34638576148527) (lf 9150612004428334268512) (lf 34638576148527) (lf 34638576148527)) (node (lf 1576312652513787934) (lf 7010456383720266088468) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162439)) (node (node (lf 1335331) (lf 8265060173910305767468) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 101166076616740) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 6493992588950267789338) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309935))) (node (node (node (lf 22541129293829) (lf 16644137080) (lf 22541129293829) (lf 22541129293829)) (node (lf 103915728511117) (lf 16643981418) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464516) (lf 7231844327605877866504) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007723) (lf 882795692824231972) (lf 1007723) (lf 1007723))) (node (node (lf 10805715081) (lf 125354526933016) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091763) (lf 8265096218100487585864) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 7010456379322219577356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 7453376422963449479230) (lf 3277089) (lf 3277089))) (node (node (lf 981886983751221386) (lf 1026926274868150312) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819292335) (lf 1103503963624030216) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 6272631656766815633428) (lf 53332690018385) (lf 53332690018385)) (lf 3260753)) (node (node (lf 55528088969221) (lf 105565330604086) (lf 55528088969221) (lf 55528088969221)) (node (lf 8412670172895966150788) (lf 134701315194918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261609002) (lf 7453340374375221149722) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321))) (node (node (node (lf 352267) (lf 954868683447631936) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 9150539923744552026166) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 747672310840082440) (lf 7449862223) (lf 7449862223)) (node (lf 1818814) (lf 7453277330577507614758) (lf 1818814) (lf 1818814))) (node (node (lf 1677893651) (lf 9150449835259330035736) (lf 1677893651) (lf 1677893651)) (node (lf 136351858475160) (lf 1035937872572366920) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357895706) (lf 7231862344203410636812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309867) (lf 999910174259544138) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 1117012562409111592) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 1103512759985618956) (lf 106115557105825) (lf 106115557105825)) (node (lf 7181475939) (lf 765693306419363860) (lf 7181475939) (lf 7181475939)) (lf 3490139)) (node (node (lf 56628540153895) (lf 125356808634426) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503843527) (lf 16443179088) (lf 15503843527) (lf 15503843527)) (node (lf 61030076833839) (lf 828759099197227040) (lf 61030076833839) (lf 61030076833839)) (lf 837753102903230488)))) (node (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 5682227753418909384712) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007699) (lf 8191264183819008819232) (lf 1007699) (lf 1007699))) (node (node (lf 385055) (lf 1117004865827602439) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 1116994970223198266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 882780299661443080) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 7453277332776530870314) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 1116976278525526040) (lf 1253401) (lf 1253401)) (node (lf 846779546229620890) (lf 8265123246295321624660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820749) (lf 855760900920426508) (lf 6241820749) (lf 6241820749)) (lf 3277119)) (node (node (lf 106113677910169) (lf 7822257251347178405932) (lf 106113677910169) (lf 106113677910169)) (node (lf 8338874188302428700867) (lf 1103472079396962336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 6051252716781923729434) (lf 1892455) (lf 1892455)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 14630469643) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 126458467762266) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 666607517547266056) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040053) (lf 792723700276658212) (lf 2040053) (lf 2040053))) (node (node (lf 2214731789) (lf 1008889885857480728) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1008911876761583680) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364884) (lf 7010429357724455305228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244315) (lf 891820490707484740) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349897) (lf 15301640232) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732412989545260630046) (lf 1103463281693196296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321435) (lf 693635711844433940) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 1103492970386636836) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892553) (lf 6272640667264605274138) (lf 1892553) (lf 1892553)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 1008906381418037302) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 8412616117599299239990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 720650713075810312) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893021) (lf 8191246171619522560036) (lf 893021) (lf 893021))) (node (node (lf 1204243) (lf 7379517368183718068248) (lf 1204243) (lf 1204243)) (node (lf 12819308727) (lf 9150539933640156676168) (lf 12819308727) (lf 12819308727)) (node (lf 53332287234073) (lf 693631313797922828) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309861) (lf 8781560010671462629438) (lf 3309861) (lf 3309861))) (node (node (lf 1812111373) (lf 954873077803057192) (lf 1812111373) (lf 1812111373)) (node (lf 35738356162593) (lf 1103469879031496716) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600517712) (lf 7231862348601457147924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391829)) (node (node (lf 125905692565667) (lf 119858981978166) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 1103489672254357546) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742797) (lf 909811793030365210) (lf 7315742797) (lf 7315742797)) (lf 3391869))) (node (node (node (lf 1400971) (lf 1035933476740448320) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 9150593966940080570422) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 7231916385199915925512) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 8412616101106624823320) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 8412670172889455689804) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 828753600296828940) (lf 121510733373595) (lf 121510733373595)) (lf 3211569)) (node (node (lf 12819112095) (lf 1117015860944044072) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 1103478675661520916) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789635) (lf 891813891221798932) (lf 15369789635) (lf 15369789635)) (lf 3277151)) (node (node (lf 88859811084653856798556166) (lf 109964048269376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 1103492972131467326) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958119) (lf 891813892027105312) (lf 1958119) (lf 1958119)) (lf 1008889888743620632))))) (node (node (node (node (node (lf 286725) (lf 105562444922920) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 125357211287616) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933703852101) (lf 134703328395332) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960177) (lf 7453340377673756033056) (lf 16040960177) (lf 16040960177))) (node (node (lf 95117487743109) (lf 981894679258415176) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226795) (lf 8265042167208377647162) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 882806691161735176) (lf 53331750395977) (lf 53331750395977)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 8412634115505134338072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 8486484170782192386124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253801626) (lf 765688908372852748) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408183)) (node (node (lf 1564831) (lf 105564659515436) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 134700107169812) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 855765298966937620) (lf 1876069) (lf 1876069)) (lf 3440993))) (node (node (node (lf 873787397950750852) (lf 12214255627) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102815948431523) (lf 126457528238156) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 828739306377019400) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 7231871364596804927524) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 1008926172627337306) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 8412616123096857378880) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 8191264170624869285896) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 909820589123387434) (lf 3162383) (lf 3162383))) (node (node (lf 1261056276323049492) (lf 1008900880973791272) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105565801365676) (lf 1026937270387376212) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832853197) (lf 909804095912099852) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 123708011454617) (lf 7822320301741961707564) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 134700912476192) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911075) (lf 7231844337501482516506) (lf 16040911075) (lf 16040911075)) (lf 3391851))) (node (node (node (lf 11074183301) (lf 15301959780) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 15033253984) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 828747002958528520) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798647) (lf 101166076330020) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 8043699260418551283784) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 666609716570521612) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 108863999836230) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 954863182198259752) (lf 6107389979) (lf 6107389979)) (node (lf 12953575607) (lf 134702523547656) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 7010483405318030360596) (lf 15101321375) (lf 15101321375)) (lf 3293515)) (node (node (lf 12013854883) (lf 8486511174787770613804) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1103475378334548006) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 7453250302382673575962) (lf 2040009) (lf 2040009)) (lf 3252619))) (node (node (node (lf 900803498022609028) (lf 918836587893719098) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 8265060179407863906358) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 738665111585325064) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 999889283538616356) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 8412535036313332006936) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552530086) (lf 9150566955237920948296) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 103972048137830297449857048) (lf 7010483400919983849484) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326247) (lf 107758045757508) (lf 3326247) (lf 3326247))) (node (node (lf 1279072873453092876) (lf 1008918473160097832) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691421873) (lf 134702523580428) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101313244) (lf 8191093040436098662420) (lf 15101313244) (lf 15101313244)) (lf 3178841)) (node (node (lf 125355399856260) (lf 136351656640566) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106405347334) (lf 134701986218032) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941733) (lf 7453223284083444187168) (lf 1941733) (lf 1941733)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 136348770959400) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 112163608428616) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039078920) (lf 134703462678598) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 958547) (lf 882793493264105504) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 1026930675532202056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 9150485882748046737466) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 101164197281800) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3383707) (lf 891803991053746214) (lf 3383707) (lf 3383707))) (node (node (lf 1253523) (lf 8412670144302153367576) (lf 1253523) (lf 1253523)) (node (lf 105015911276715) (lf 1008918473831350348) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 882806691430170636) (lf 6510321755) (lf 6510321755)) (lf 3391803)) (node (node (lf 2214797329) (lf 119858310889516) (lf 2214797329) (lf 2214797329)) (node (lf 14161584323) (lf 1103469879971020826) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 7453376399873705295892) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 123159530176596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982156300426) (lf 5682263782215928414216) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 747687704002871332) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 123152416636939) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8265060184905422045248) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632900) (lf 5682263784414951669772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293455) (lf 999900284157935664) (lf 3293455) (lf 3293455))) (node (node (lf 12416393365) (lf 12482723880) (lf 12416393365) (lf 12416393365)) (node (lf 35738356244511) (lf 8486529214475047567450) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008927827197329612) (lf 6051225691885624573972) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3195205)) (node (node (lf 1008911880453079192) (lf 900814490588217388) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681079912863791333380) (lf 1103475378200330276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 720660608680460314) (lf 16040911015) (lf 16040911015)) (lf 3539307))) (node (node (node (lf 319495) (lf 868363) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 136354743648356) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 6125039683181291503624) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583256) (lf 7305793448880598712356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 116558433779736) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 918844282260521032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 6125012663782550487052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 999910180299456586) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 102261695397928) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 1103492968507588616) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 720657309608706068) (lf 1827023) (lf 1827023)) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1103489671985922086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930564976683) (lf 909828290133966874) (lf 59930564976683) (lf 59930564976683)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1116994971498381370) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 7305658325498614562824) (lf 7449731147) (lf 7449731147)) (node (lf 16040845503) (lf 765703201487142950) (lf 16040845503) (lf 16040845503))) (node (node (lf 12013756563) (lf 7379562404179991855128) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 8486529204579442917448) (lf 136902151184537) (lf 136902151184537)) (node (lf 50033349713947) (lf 720652911562194956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 8781560015069509140550) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1026937269984591912) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 134699570298892) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101296800) (lf 7453232284685629177876) (lf 15101296800) (lf 15101296800)) (lf 3391835)) (node (node (lf 56627600613411) (lf 116560715481146) (lf 56627600613411) (lf 56627600613411)) (node (lf 15503794375) (lf 134703329247300) (lf 15503794375) (lf 15503794375)) (node (lf 15906676909) (lf 7453232291282698944544) (lf 15906676909) (lf 15906676909)) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 864785695783780396) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 125357748158536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13490495625) (lf 134706147213392) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 891800693055733792) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 1008918476045942860) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8486484160886587736122) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 7305793433487435923464) (lf 1745107) (lf 1745107)) (node (lf 3260681) (lf 8781559997477323096102) (lf 3260681) (lf 3260681))) (node (node (lf 1499283) (lf 8412724187497681911832) (lf 1499283) (lf 1499283)) (node (lf 855787295844221098) (lf 9150611993433217990732) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321749) (lf 101164465717260) (lf 6510321749) (lf 6510321749)) (lf 3522875)) (node (node (lf 6510092321) (lf 11543593004) (lf 6510092321) (lf 6510092321)) (node (lf 15235342531) (lf 1103492969715548186) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 8191264177221939052564) (lf 125909316706469) (lf 125909316706469)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 13691347020) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 6493920521460625080328) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 7305703376888051138596) (lf 991349) (lf 991349))) (node (node (lf 927837191354318986) (lf 136348770959466) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3691405347) (lf 8265123235300205346880) (lf 3691405347) (lf 3691405347)) (node (lf 117112149942421) (lf 6272559594774731063308) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490073) (lf 882802289893998640) (lf 3490073) (lf 3490073))) (node (node (lf 88520954912905) (lf 14227767336) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 9150621011627589025888) (lf 34638576148511) (lf 34638576148511)) (node (lf 1576312102422429726) (lf 7231817312605183361044) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211591)) (node (node (lf 2617548835) (lf 8412634126500250615852) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1103486373316771876) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892581) (lf 828752501724708890) (lf 1892581) (lf 1892581)) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 864791193341919286) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577741) (lf 7822284278442500816950) (lf 130304007577741) (lf 130304007577741)) (node (lf 990904631520952460) (lf 7305631303900850290696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007707) (lf 7453376408669798318116) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 126454038577176) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 8412670170690432434248) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 7231817308207136849932) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326241) (lf 909831583702794302) (lf 3326241) (lf 3326241))) (node (node (lf 8043618172539877081226) (lf 105560230330408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 666609718516678668) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 6493992585651732906004) (lf 53332690018337) (lf 53332690018337)) (lf 3293521)) (node (node (lf 10773096719422698307588) (lf 109963377180726) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670172896167501956) (lf 1103503965637296166) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288167125515646877738) (lf 855768597501820954) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075))) (node (node (node (lf 614411) (lf 981890281211904064) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 8486484158687564480566) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 828755799051681800) (lf 13893198023) (lf 13893198023)) (node (lf 15973728446) (lf 792724799788285990) (lf 15973728446) (lf 15973728446))) (node (node (lf 5704425491) (lf 7527172385566955733016) (lf 5704425491) (lf 5704425491)) (node (lf 1116998273120780440) (lf 1117002666804592712) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584816600607743361050) (lf 7453223273088327909388) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326251) (lf 999910174259609674) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 1026943867054456872) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1103469879568367636) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7453277320681902964756) (lf 7181492323) (lf 7181492323)) (lf 3539291)) (node (node (lf 56628540137507) (lf 126456320278586) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035941177416278210) (lf 16443179096) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13503516619794991923246) (lf 7453277327278972731424) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 864774695634010119)))) (node (node (node (node (lf 1597579) (lf 94565113888779) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 5903588682303826657288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 8781559994178788212768) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 7527172407557188288576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794259) (lf 7453376393276635529224) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 792726998811541546) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 11543085096) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 8486484175180238897236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761941) (lf 7453367388276404027404) (lf 761941) (lf 761941)) (lf 3350935)) (node (node (lf 123705863954585) (lf 8264979109117012951084) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 134702523744288) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231)) (lf 3424615))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 14630600794) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 5903651732698609958920) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 882806693040783396) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 83569997578264) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 9150593972437638709312) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 7231790286609372577804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277083) (lf 909834889216999492) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635262088) (lf 15435874344) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691405495) (lf 1103466580228128776) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321423) (lf 693635712381304852) (lf 15101321423) (lf 15101321423)) (lf 3342663)) (node (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342661) (lf 134701180911652) (lf 112713432342661) (lf 112713432342661)) (node (lf 16711999689) (lf 828753601236353050) (lf 16711999689) (lf 16711999689)) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 1026920777309929483) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 8486403093894271664182) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097415308) (lf 828752500516749320) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1711434936395595868) (lf 909817290051633188) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1812111379) (lf 7527091320773662916632) (lf 1812111379) (lf 1812111379)) (node (lf 12416639143) (lf 8265123239698251857992) (lf 12416639143) (lf 12416639143)) (node (lf 66526963769369) (lf 693631314334793740) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 891820483728162884) (lf 3162407) (lf 3162407))) (node (node (lf 2214764557) (lf 1008916274136809512) (lf 2214764557) (lf 2214764557)) (node (lf 175926223028272) (lf 1103472078054785036) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517664) (lf 7305649324896429572116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424597)) (node (node (lf 125905692565637) (lf 123157516910646) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 1103492970789290026) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315742765) (lf 8191264180520473935898) (lf 7315742765) (lf 7315742765)) (lf 3416479))) (node (node (node (lf 1663115) (lf 105562445267008) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8486529194683838267446) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 7305703361494888349704) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 909828290939273254) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 900803495471939608) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 8486457149184428113996) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 7453232280287582666764) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 14966595743) (lf 1117018059967332392) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 134702523645972) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 909828289731313684) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 112163071557696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 134702925807678) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958095) (lf 909828290536620064) (lf 1958095) (lf 1958095)) (lf 94567328481320))))) (node (node (node (node (node (lf 548869) (lf 109960491499560) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 126456722931776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120437257) (lf 134703328460868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958065) (lf 8191210140623480274976) (lf 1958065) (lf 1958065))) (node (node (lf 112709673787525) (lf 1008916274136809479) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 8412616119798322495546) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 891813890416492552) (lf 53331750363153) (lf 53331750363153)) (node (lf 3449251) (lf 7453340380972290916390) (lf 3449251) (lf 3449251))) (node (node (lf 116558232961156) (lf 9150503878454858579992) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 981896876067078220) (lf 105016045559979) (lf 105016045559979)) (node (lf 990912328639266970) (lf 7453277316283856453644) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424567)) (node (node (lf 1826975) (lf 109962706092076) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 134700107235348) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 7453367392674450538516) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490145))) (node (node (node (lf 1089541) (lf 12214951990) (lf 1089541) (lf 1089541)) (node (lf 6862972516324592599178) (lf 13691076684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 7231754255613330292744) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 7305658340891777351716) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 1035947770391609434) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 8486403099391829803072) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 8781559980984648679432) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 8191264189316566958122) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421438472) (lf 1026915279751708712) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1564735) (lf 9150611997831264501844) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 909804096448970764) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 123708011454609) (lf 8043681230626878980140) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692805) (lf 134700912541728) (lf 46734143692805) (lf 46734143692805)) (node (lf 15504007367) (lf 7305631313796454940698) (lf 15504007367) (lf 15504007367)) (lf 3441003))) (node (node (node (lf 13221666949) (lf 15435874315) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 136354475212896) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 7010456377123196321800) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 999900283352629284) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 105563317338136) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 8265060189303468556360) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 8191020978444014092300) (lf 1728711) (lf 1728711)) (node (lf 3440925) (lf 108863999901766) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 1008906378532012072) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953575599) (lf 1103486371437723656) (lf 12953575599) (lf 12953575599)) (node (lf 1827035) (lf 7231844334202947633172) (lf 1827035) (lf 1827035)) (lf 3342667)) (node (node (lf 15235080355) (lf 1008900881645305900) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1103478676869480486) (lf 125907840311429) (lf 125907840311429)) (node (lf 136354878750920) (lf 7453277323980437848090) (lf 136354878750920) (lf 136354878750920)) (lf 3375481))) (node (node (node (lf 109960827576452) (lf 981886982677020730) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719403) (lf 8412634131997808754742) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 828755801064947750) (lf 1941693) (lf 1941693))) (node (node (lf 1269907) (lf 8486322012608304431128) (lf 1269907) (lf 1269907)) (node (lf 106115288719513) (lf 8486511190180933402696) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 7231844329804901122060) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 909835981749305414) (lf 3408169) (lf 3408169))) (node (node (lf 1279072873855746060) (lf 1026932871938015272) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 106115691421857) (lf 1103489670241091596) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709958095008) (lf 8781388850795878055956) (lf 123709958095008) (lf 123709958095008)) (lf 3227993)) (node (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106338197510) (lf 134701986283568) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 8191093047033168429088) (lf 1941709) (lf 1941709)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 116561655005256) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 134703731048522) (lf 13490512069) (lf 13490512069)) (node (lf 958515) (lf 882793493800976416) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 109960491778120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 8265096210403906191418) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 999900281473581064) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3178761) (lf 891803991590617126) (lf 3178761) (lf 3178761))) (node (node (lf 1302681) (lf 954846691000483864) (lf 1302681) (lf 1302681)) (node (lf 105015911276699) (lf 9150593979034708475980) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 891813890684928012) (lf 6241869909) (lf 6241869909)) (lf 3440955)) (node (node (lf 4362346521) (lf 123156845821996) (lf 4362346521) (lf 4362346521)) (node (lf 15235326147) (lf 1103472078994309146) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382180388) (lf 891794095985967124) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 12886040640) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 125358553464916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981896882577490058) (lf 5903624711100845686792) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 7453250307880231714852) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 123154631311456) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 9150503900445091135552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 5903624713299868942348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326223) (lf 1071957878195994672) (lf 3326223) (lf 3326223))) (node (node (lf 10805780617) (lf 12885426216) (lf 10805780617) (lf 10805780617)) (node (lf 35738356211759) (lf 1035947768177016922) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 6125012668180596998164) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 1008911880453079184) (lf 9150485875051465343020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115943860034904068) (lf 1103478676735262756) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15503777959) (lf 6125057707475405668378) (lf 15503777959) (lf 15503777959)) (lf 3244399))) (node (node (node (lf 581639) (lf 1138794) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 15435907174) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 6493974564656153624584) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307144792) (lf 7453367401470543560740) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10805715085) (lf 119856968712216) (lf 10805715085) (lf 10805715085)) (node (lf 1396180759832092722) (lf 9150503904843137646664) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 66526963769429) (lf 6272586616372495335436) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 1071967774337515594) (lf 3178785) (lf 3178785))) (node (node (lf 837756402512576650) (lf 1116994970222805032) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325103) (lf 134699301863432) (lf 12819325103) (lf 12819325103)) (node (lf 1826975) (lf 720657310145576980) (lf 1826975) (lf 1826975)) (lf 3211601)) (node (node (lf 1351717) (lf 1116987273641803820) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1103492970520854566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 101165405175834) (lf 61030076604459) (lf 61030076604459)) (lf 3473785))) (node (node (node (lf 106507) (lf 900825483422728199) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8412670160794827784246) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 7453232278088559411208) (lf 6375989319) (lf 6375989319)) (node (lf 1949918) (lf 828759099599880230) (lf 1949918) (lf 1949918))) (node (node (lf 14161240211) (lf 8412580072309605793816) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897432) (lf 1026930673317609544) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608357357961290) (lf 720652912099065868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244331) (lf 108857557385286) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1117009263874179112) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 134699570364428) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 6494019607249497178132) (lf 1859683) (lf 1859683)) (lf 3440987)) (node (node (lf 30239724216359) (lf 119859250413626) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165251) (lf 134703463465030) (lf 13893165251) (lf 13893165251)) (node (lf 15906480301) (lf 747685504979615776) (lf 15906480301) (lf 15906480301)) (lf 10200743947)))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 134705073340504) (lf 110514207752328) (lf 110514207752328)) (node (lf 974899) (lf 909815091028377632) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 112157300195339) (lf 385035) (lf 385035)) (node (lf 35737416572945) (lf 981886980462428218) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 7453367386077380771848) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 91265371340838) (lf 3293449) (lf 3293449))) (node (node (lf 1499295) (lf 1008889886529028120) (lf 1499295) (lf 1499295)) (node (lf 855787295844221082) (lf 1035940071595622476) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321741) (lf 7453340366678639755276) (lf 6510321741) (lf 6510321741)) (lf 3162431)) (node (node (lf 53330676293657) (lf 136350985551916) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 909811795379175450) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 81369766690836) (lf 15369543845) (lf 15369543845)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 14227767307) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 123159932829786) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 828743704423596040) (lf 59928820162635) (lf 59928820162635)) (node (lf 958565) (lf 7453277329477995986980) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 10200875032) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 8486484164185122619456) (lf 3691405331) (lf 3691405331)) (node (lf 121510330671253) (lf 6493920523659648335884) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522841) (lf 96762929479728) (lf 3522841) (lf 3522841))) (node (node (lf 101715631349909) (lf 14630469672) (lf 101715631349909) (lf 101715631349909)) (node (lf 96111964126363120197550110) (lf 1117015860944126048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 7305604288900155785236) (lf 15101321435) (lf 15101321435)) (lf 3227975)) (node (node (lf 2885984291) (lf 918828889097732140) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1103489671851704356) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023753) (lf 7231862351899992031258) (lf 15504023753) (lf 15504023753)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 954863185889493046) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 7822320307239519846454) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 7453205256490795139080) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1007675) (lf 891802891542118436) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 10201415704) (lf 11879587985) (lf 11879587985)) (node (lf 12416639155) (lf 8486457146985404858440) (lf 12416639155) (lf 12416639155)) (node (lf 66526426865689) (lf 7305604284502109274124) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 909831584239665214) (lf 3195173) (lf 3195173))) (node (node (lf 2214813717) (lf 1116998268757737512) (lf 2214813717) (lf 2214813717)) (node (lf 7084410014100092207262) (lf 1103463281961631756) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332689952801) (lf 828752501322055700) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 88255274378863047984037892) (lf 112162400469046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1103478677137915946) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7453376403172240179226) (lf 1941613) (lf 1941613)) (lf 3219847))) (node (node (node (lf 1155211) (lf 1008911876090232839) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8412724203990356328502) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 7453250292487068925960) (lf 14966972619) (lf 14966972619)) (node (lf 15973728446) (lf 855785095410728998) (lf 15973728446) (lf 15973728446))) (node (node (lf 5704458261) (lf 7822320290746845429784) (lf 5704458261) (lf 5704458261)) (node (lf 136352328261784) (lf 8043735291414593568844) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610379350219) (lf 738667310071709708) (lf 122610379350219) (lf 122610379350219)) (lf 3522861)) (node (node (lf 10805829787) (lf 1035951066443415592) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118384) (lf 1103472078591655956) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181459491) (lf 792714904183635988) (lf 7181459491) (lf 7181459491)) (lf 3162463)) (node (node (lf 56628540203047) (lf 12483117114) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 134705074077790) (lf 1646665) (lf 1646665)) (node (lf 1648378493627121710) (lf 855785095008075808) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 900803497686532120)))) (node (node (node (node (lf 1335443) (lf 94567328989228) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 119860458373196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 6051162634893771505672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 87966836457504) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 7822320312737077985344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728707) (lf 891787498379329544) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 909828291207708714) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 819749693805658152) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559227) (lf 8412724220483030745172) (lf 12953559227) (lf 12953559227)) (node (lf 761933) (lf 882782498684698636) (lf 761933) (lf 761933)) (lf 3375425)) (node (node (lf 123708011454623) (lf 7379562415175108132908) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734143692867) (lf 101165808181280) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219142) (lf 6272613645666841002010) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 15033524320) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 136354072559706) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 59928551710733) (lf 6051225685288554807304) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 891813892295540772) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7305577262904345001996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293467) (lf 107764488208452) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 868392) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 1103472077786349576) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843423) (lf 6051252713483388846100) (lf 1843423) (lf 1843423)) (lf 3490121)) (node (node (lf 12013838499) (lf 954857686116761644) (lf 12013838499) (lf 12013838499)) (node (lf 125908377215173) (lf 134701180977188) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040037) (lf 7453232287984164061210) (lf 2040037) (lf 2040037)) (lf 3473779))) (node (node (node (lf 79791760605869320014209030) (lf 1035927979182309430) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488486540) (lf 9150485880549023481910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 8191264186018032074788) (lf 2007277) (lf 2007277))) (node (node (lf 1220755) (lf 7822239225953552613400) (lf 1220755) (lf 1220755)) (node (lf 12819292339) (lf 8412697192288196706376) (lf 12819292339) (lf 12819292339)) (node (lf 66526426767385) (lf 6051252709085342334988) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 891820484265033796) (lf 3211559) (lf 3211559))) (node (node (lf 6241394709) (lf 1026930672914726952) (lf 6241394709) (lf 6241394709)) (node (lf 175926223028256) (lf 1103473177566429196) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600452128) (lf 7453223277486374420500) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473749)) (node (node (lf 94569074278532) (lf 125356540198966) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027628456416746422278) (lf 134701583564842) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693645) (lf 6125057710773940551712) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 1155085) (lf 1116998270033264704) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 7527172404258653405242) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 7453277314084833198088) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 101166210482214) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 9150485864056349065240) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 954875278302806092) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 747674509326467084) (lf 122610245001371) (lf 122610245001371)) (lf 3260721)) (node (node (lf 1302683) (lf 136347495776296) (lf 1302683) (lf 1302683)) (node (lf 869298094524989600) (lf 1103486372243030036) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 101165002522644) (lf 15504007363) (lf 15504007363)) (lf 3342687)) (node (node (lf 100067236438178) (lf 116561118134336) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933703852103) (lf 1103503967247908926) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958063) (lf 101165807829024) (lf 1958063) (lf 1958063)) (lf 327687))))) (node (node (node (node (node (lf 286731) (lf 126453166161960) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 12885770304) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1103512763743715396) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941681) (lf 7305793446681575456800) (lf 1941681) (lf 1941681))) (node (node (lf 112711552868493) (lf 1008916274136809483) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 8486403096093294919738) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 909828288926007304) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3514795) (lf 882796791798988838) (lf 3514795) (lf 3514795))) (node (node (lf 116558434312324) (lf 8043735262827291246616) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559963) (lf 9150566957436944203852) (lf 105016045559963) (lf 105016045559963)) (node (lf 999919527894007962) (lf 792710506137124876) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522871)) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1103503964429336596) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426148) (lf 882786896194338836) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3514795))) (node (node (node (lf 872488965) (lf 12482723851) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 136353133035596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 7453115184498247565320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 7453232293481722200100) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 119856096428122) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 9150485886046581620800) (lf 12953460909) (lf 12953460909)) (node (lf 51133264076821) (lf 74772696924168) (lf 51133264076821) (lf 51133264076821)) (node (lf 3244303) (lf 909828291610361904) (lf 3244303) (lf 3244303))) (node (node (lf 10805780629) (lf 1116987273641295912) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244535) (lf 8486511200076538052698) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 8781559983183671934988) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 864779649745617040) (lf 8265042159511796252716) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042086981) (lf 1103503965234642976) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 7453205266386399789082) (lf 15504007335) (lf 15504007335)) (lf 3457387))) (node (node (node (lf 13221798021) (lf 15436177510) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 126459138850916) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 7453178234893030866952) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 1071957877390688292) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436088337) (lf 109961363914776) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 8412634141893413404744) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827015) (lf 8781316788803793485836) (lf 1827015) (lf 1827015)) (node (lf 3473693) (lf 111063023091786) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897410068490) (lf 1116992771199516712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575583) (lf 1103489669972656136) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 7305631310497920057364) (lf 14967070927) (lf 14967070927)) (lf 3440973)) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 134702523793446) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 855785094605422618) (lf 61030211084363) (lf 61030211084363)) (lf 3408249))) (node (node (node (lf 109961364447364) (lf 1008908580441292858) (lf 109961364447364) (lf 109961364447364)) (node (lf 3288719399) (lf 9150503894947532996662) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 828753600028393480) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 7231889380094826070054) (lf 1810621) (lf 1810621))) (node (node (lf 1466515) (lf 8043618169236979400728) (lf 1466515) (lf 1466515)) (node (lf 136902151184567) (lf 1008916274808094792) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398212635) (lf 7305631306099873546252) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522857) (lf 909835982286176326) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 1117004865827602472) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1103490769752735756) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095008) (lf 6494001592850987663380) (lf 123709958095008) (lf 123709958095008)) (lf 3277145)) (node (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512067) (lf 1103503966308384816) (lf 13490512067) (lf 13490512067)) (node (lf 1941677) (lf 6494001599448057430048) (lf 1941677) (lf 1941677)) (lf 102263909990407)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508196) (lf 119860189937736) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 110514274869385) (lf 16442392656) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 7453376406470775062560) (lf 1007735) (lf 1007735))) (node (node (lf 918828891648401546) (lf 1117002668079775816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189365801) (lf 8486457139288823463994) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 909818389563260966) (lf 3211529) (lf 3211529))) (node (node (lf 1499289) (lf 9150539907251877609496) (lf 1499289) (lf 1499289)) (node (lf 105015911211163) (lf 8486529206778466173004) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 909828289194442764) (lf 6241869901) (lf 6241869901)) (lf 3473723)) (node (node (lf 6509830169) (lf 125355869110316) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 134702523695130) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 909808493958610964) (lf 15369789637) (lf 15369789637)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 13422911560) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 6051198663690790535176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 134155586912434) (lf 765702102512386084) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1695903) (lf 1117015862219309152) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 6051198665889813790732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195157) (lf 7453340386469849055280) (lf 3195157) (lf 3195157))) (node (node (lf 12416458905) (lf 13422362664) (lf 12416458905) (lf 12416458905)) (node (lf 35738356211743) (lf 8486529217773582450784) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 828747003763834900) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342661)) (node (node (lf 1008911880453030032) (lf 7822338316140471222316) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 112713432342723) (lf 134702523777060) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 6272631660065350516762) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 1122313) (lf 16643981323) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 828750301493461000) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712106168) (lf 882795692287361060) (lf 16712106168) (lf 16712106168))) (node (node (lf 11879456909) (lf 123155503644696) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759832092710) (lf 8043735289215570313288) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 53332287332377) (lf 828747003226963980) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 12348751952) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 1008911876090232872) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12819325087) (lf 134699301928968) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 6125057704176870785044) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 55528357437477) (lf 102266795671606) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 134701315129382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133265261609034) (lf 101165405241370) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506553))) (node (node (node (lf 221195) (lf 900825487919087680) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 8486457137089800208438) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 747672310303211528) (lf 7449731143) (lf 7449731143)) (node (lf 1949886) (lf 7305703377987562766374) (lf 1949886) (lf 1949886))) (node (node (lf 1220629) (lf 864774698452910104) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 9150611991234194735176) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 828752500785184780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260715) (lf 111056580640842) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 119853881704488) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171361) (lf 1103503963892465676) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913040483) (lf 7453250299084138692628) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 56628003282983) (lf 123157785346106) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503777987) (lf 134703731900490) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 7453250305681208459296) (lf 1957999) (lf 1957999)) (lf 10201686040)))) (node (node (node (node (lf 1204363) (lf 918828891312324652) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 13422641224) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 1007715) (lf 909815091565248544) (lf 1007715) (lf 1007715))) (node (node (lf 385031) (lf 112159515033676) (lf 385031) (lf 385031)) (node (lf 91880723694654925561987088) (lf 1026922976736215098) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 882780299124572168) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 828759099868315690) (lf 3326217) (lf 3326217))) (node (node (lf 100066162573458) (lf 9150593950447406153752) (lf 100066162573458) (lf 100066162573458)) (node (lf 855787295844155546) (lf 1117004865827848268) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794717) (lf 855760900383555596) (lf 794717) (lf 794717)) (lf 3211583)) (node (node (lf 87046201075363972919787536) (lf 7527091331768779194412) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 738678307671015456) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 999880487445659668) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 14228217940) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 125358956118106) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 7453151213295266594824) (lf 44535388921869) (lf 44535388921869)) (node (lf 958549) (lf 792723699739787300) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 864774695634141208) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 8412724209487914467392) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364932) (lf 828743704692031500) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195163) (lf 909831590682116158) (lf 3195163) (lf 3195163))) (node (node (lf 101715094446217) (lf 15033172008) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732417495893935505438) (lf 1117018059967381604) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 7453178241490100633620) (lf 123710025195727) (lf 123710025195727)) (lf 3260743)) (node (node (lf 2886000675) (lf 9150503889449974857772) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1103490771363348516) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040039) (lf 7453223280784909303834) (lf 2040039) (lf 2040039)) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 981884783653765174) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 8265042165009354391606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464460) (lf 720650712538939400) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007725) (lf 891802892078989348) (lf 1007725) (lf 1007725))) (node (node (lf 792721505079361672) (lf 136349643374616) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091751) (lf 954873079279550536) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 7453178237092054122508) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 8191264200311683235902) (lf 3227941) (lf 3227941))) (node (node (lf 2214813709) (lf 918844280247222312) (lf 2214813709) (lf 2214813709)) (node (lf 1581121) (lf 1103466580496564236) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 7010501419716539875348) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 134702523826218) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742821) (lf 909811792493494298) (lf 7315742821) (lf 7315742821)) (lf 3375485))) (node (node (node (lf 1269899) (lf 1008911878976176192) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 8486511180285328752694) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 828759097586614280) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 882806693175001126) (lf 3162371) (lf 3162371))) (node (node (lf 10182981044251920580612) (lf 8265042148516679974936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 8265096220299510841420) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 738667310608580620) (lf 122610379350171) (lf 122610379350171)) (lf 3178801)) (node (node (lf 1319071) (lf 123152416636968) (lf 1319071) (lf 1319071)) (node (lf 869299194305118368) (lf 1103473178103300116) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 855785094202769428) (lf 15504023779) (lf 15504023779)) (lf 3244383)) (node (node (lf 88858040197222780681601030) (lf 136351925076026) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 134706147819630) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 882806692772347936) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 954846689523597323)))) (node (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 123158993305676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 6124949611188743929864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 6272640672762163413028) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 116555346771979) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 8043681241621995257920) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 891787498916200456) (lf 1728659) (lf 1728659)) (node (lf 3293453) (lf 7453340383171314171946) (lf 3293453) (lf 3293453))) (node (node (lf 48929945329673) (lf 837764092583575592) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 1008922871877861460) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 7453376395475658784780) (lf 15101305051) (lf 15101305051)) (lf 3408193)) (node (node (lf 106113677861009) (lf 7527136367765052981292) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 1103489671583268896) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 828750302701420570) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539303))) (node (node (node (lf 11074117765) (lf 15301640199) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 6125012661583527231496) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 909828290805055524) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 7527046284777389129752) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1116998268758081600) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653250196) (lf 7453151215494289850380) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3326235) (lf 107764488273988) (lf 3326235) (lf 3326235))) (node (node (lf 3959676955) (lf 16643981352) (lf 3959676955) (lf 3959676955)) (node (lf 12953575611) (lf 1103473177297993736) (lf 12953575611) (lf 12953575611)) (node (lf 15101321375) (lf 6125039689778361270292) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 1103503965503078436) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876169) (lf 747682206444732442) (lf 1876169) (lf 1876169)) (lf 3506547))) (node (node (node (lf 110511187435657) (lf 100064887128118) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 7822338321638029361206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 7453223270889304653832) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 8781559996377811468324) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 8043600154838469885976) (lf 10403094675) (lf 10403094675)) (node (lf 12282388647) (lf 8486484168583169130568) (lf 12282388647) (lf 12282388647)) (node (lf 12691792317210304249880) (lf 6125039685380314759180) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 909834882237677636) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873855795220) (lf 1117002666804314152) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 1441187619047604256) (lf 1103475376589717516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944727638820388896) (lf 738671708118220820) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490133)) (node (node (lf 125355869642914) (lf 126456051843126) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 134702523875376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 6493992592248802672672) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 5167751181) (lf 918844284475113544) (lf 5167751181) (lf 5167751181)) (node (lf 16040468655) (lf 7822320309438543102010) (lf 16040468655) (lf 16040468655)) (node (lf 44535523156041) (lf 792708306576998408) (lf 44535523156041) (lf 44535523156041)) (node (lf 3252619) (lf 101166210547750) (lf 3252619) (lf 3252619))) (node (node (lf 954846693886673028) (lf 7822338305145354944536) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 9150539935839179931724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253867210) (lf 7453250294686092181516) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873)) (node (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1103489670777962516) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 101165002588180) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 126455515504802) (lf 119859653066816) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120453641) (lf 1103490773510832196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911055) (lf 101165807894560) (lf 16040911055) (lf 16040911055)) (lf 327691))))))
set_option maxRecDepth 524288 in
private def p34846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ce0dc9071851241be2d581fe9fd300d47f4506d82ee02ca835c0391fd141a62d681fe8d53027435487af0ef214ba7eecfdd043d3c3603c8f0c89d700e403244e789d6139c3db50678192118c04e5065806a3c9a831c6a901393f660988fd8a0c300e4793505f845e1a0a82ec41100c91b863708080a0b704c40345059822e00447f44735806a3f62353c09d0d4e1f0c39a902ca05f3eac34646a3813a40bc3514681809201cc3409030a0af08bc14b5055870a107a829c26d1f2d1d063ea8740a0a301e413c80b2885701ec215504981aa4122827c049013a1a8c3e9868d00b6000c7cc504d855202ca825c0d5035141261b981a6a08f027435186a70fa61f0c346873500b200141ee442f80f610ba398c7310fa61d2c246504584f602ca821c405090d410602e86cf8d9e065a81fc119022d40f60138080a07704bc0d346ab813a1aac81cc77b0f6217da81bc1190586045a81acfd10dd940c622f8049070a40c2819c04920630ffc1ef502ba0560272817c7d30e961222816c04907fe0f8a815c6a71fa2016a356c6ad0139107e2e6841e9e33155478c50299fa21d3a813c6a3013940962d981dea04708bc14c4f999f3207e23dcc7db0f7218827c8c22f1f21408602482090056015a80fcfd10df54076060901b86b20a7280cc55509191c663d787188d9b02743668196a02f08bc1565015870211847d3c00d013a3e9c33d46f18ef61bc27d6c0791f59404e0218f4a8e5b1f0c3964f3380863cca808c1bb04b9403e06e8fe08e771c6c39d46e18dc20272806c03f048e06ec0ee500b8d4a027278cc09d091a3c6435150099fea0d82803c2a704b940167e8869c84330be410c500380e20862800c29306c11c2e3ed870a9fff1ebc3774ffd825201827fdc7550e361a827fcc0cf049a0ab27fbc075019e09347d14ff58f921c827f9c6491fe3196c3e387db0fb13fbe0508fc09fdb09ec7c7476b9eae156a384c7db0ed51a2e34587088f931f2c3e44f458d5602723acc7db0eb11ba63748f45052d3fae0668fbc9fd3034409680609fcf11b47874fe581961a0a7c8c0a1014e3e427f1c0111fc3060c16c81169fa704e47e94fdf84363f7604e8fa70dd53f6e3e986e89fb3032c0304fd7836e166c0fd4fd58f861b7a7e9c36901a2069a367c6cf1fa31f0c3484f958096082c7ca4fcf8fca1c227e6c6eb1f860a6279ec0371e793e5601480568d371f5434d4f0f9f2a0a623dbc6210cb63c3c3db4fbf8faa1baa7ddc04b1f891b8635187d30d311b6e11c82988d0701d47dd46818e76027434186ac8cf31b6c37086790d021a3439c8fbe9f971a9c04e4fbf9f7e016a7e4c7c30e693f1e370877b0e713f160db81f89f871f5437c4fc1806e018237fc6810dfd3efe00283de9f7b01d47c84fbb806a022a7dcc11900c13ede02b8f93813a3e4c3464fb58f5e1aea7d9c13100c13e7e7cf86da9f631f4c36d46b78faa1ada7d7c07905063eb60dd822c9f571f4c398467f813a1a9c33f873507b93ea604e86b71f4f1f5435246cd9f261b327d2c0a105593e8e01f808a9f43037408b4f9f8fa61a32357c7d50d5d079e03c81e69e6b01ec79a4f9d8d021b827cdc03500c11e8e3ed87a29f331b8404e86810d55079e141822883bf077c00981e682a701dc0a94f97836e07da0a9c0e502a53e5604e86f71f271f4c3514f91807a022a7c7c1b903f93e3600a802103b91f5e3eb865a9f1701dc0a947078bf219ba344c63d077214a425b464f8d121c1a0e2c63d0c9d070e0e181c50c5d3de628b8f789f1318fc3234f878286057a342c7c90d0a1c841ad4f7f8cb615747bf87d89f0b18e4173864e8e3b3cdc011468b8d161c741ae4f8386ba0b347c0c71d0e031f943804f7f8fb61e027bec19306b93dee31986410c913de60c7855a9eef179433447698d8a1d6e3e5875a8d671da43f286c08d0f1a1c3594f75808607827b9c7571ee31f943b44f6f81aa0ab27b6c6850e0a0b323ddc4ef0c421db43e587ba9ed70c5418b82bd044d3da67b1862e9ecf0aac15180b29ecb18043344f63803a007c2c04f6183920a141134f5f850608927aec281044d3d6e29485e9078211427acc5591eaf1f243e587829eab06f40dd83189ea70c5418c807903760a0c1134245837609141124f5181a601827a7c0e101f93c5e1c78f169e9b01ec239838f085d3d2e0938f4981ba03f27a3c0fd003a078a7a2c7d30ded3d0e18f83188e2b1f4c38a4f41864219a279fc0a5015e06a279ec0d10266018a2d2c3f30b4a18ba055c0ab00453cee31a858d1e73196c3c787cb0fb93cde0de81bf0c5d3cd623a842e9e6704d407e4f3181a205dc09681a69e5f11f40594f2d8a4e115a795c45f09153ca60688177025a06a2793c0d1027201823bac7d30ee93c9609380dd01fd06be293845a835706bc05081aa9e4718e43274f21815a06b278fc0d300c93c7620980649e37121c3988f198fa61d2a78bc07b08e6109a78ac17b035215843344f138cb60d6c3ec87db0e3d3c46287865308321764276865b0ed23c3e3f287d69e1b0a141144f0b8c6619242c38f098f8e1e363ed878c9e0f1894782c5ed1e07149c3344f018ca6143c20c84f29dff142c2774efd81da053a77dc63309ae1932325c6330c82192a77cc4970932008a77bc65505620c9c17e4ef583820a04102420f83e2083a323c6330c8d) (ReplayFast.packedGroup 6 0x1dec36c47798f5e1de23b3c7af0ecd1b463d786d08cf71f5433d472b8faa1caa36ac7d50da9196e3f1865a8fbb1f8432d47d98fb2196a3e0c7df0cb51efe3ee865a8c431f0431047bd8f7e188233ec7bd0c41003633e800c8cf719ec00646778cee00327b0c2f902de09bc19a4f5f85060cfc1164f5d8096414a7a7c1791fa53c7e03c8f609dfb01e47ae4e9f80f23d7a5fcc0431e9d091603c82448dfb011c78e442780f6109a048c075012110a603d8428885b01ec216422d80f208b2112c0790449089e03c8226845301e4114422b80f208aa25cc63d0971023603a808c811701d4045408f80ea023a2cbc63b0b2d12fe31e84be897718f425d44b78c7a12da25ec63d09791bae03b8efc829f01dc0a7414d80ee05320a8c07702a11ba6095900e8d2300e478f46839d261194747409d813a3a146e886831c06424475786831c0637440b48e9f00de05546c0869102563ada352c6e904351a4606e8117030a3b5c7c881b704ce012c10d86eb0faa1a948338ed28d0737448668d810d06056468a46838d0604bc75b468382ee2fe4860409d8d061bf404e8dc51a0a42bc75390b501e305dc0978116813b09a404e80f11b7a311c66b8dc31b4e082c0368233036e086c782909881e303c4348908b19fd1a46037826905f206dc863901d2146087c37686eb0f861f5434886f91b16082c7cb820b01823f1484982330531424e67481211a493f160258057004a03f27cbcd49197e08cc84c4d8b98aa1b7e0ab8c2681e3424c6f5409d813a370c67f90cd02b235ba04ed0cd02ee09a4038809d1a6e36f46238cd70052012c0db80c1041608cc10d86ed0dd61f0c3ea86910dbe1be485e8f97052e0464078832f022e007c85d409d80e243340bb826905f2433c0db821f0dda1f0c04e8117023204bc85f409d84d201c417c81b7043e1bac3ea86a50dda1f0c36f86910cfa012c0b7801f01b24344060820b013a3f1422e85991b160564014800d00b60f6c1fa83f31a3d362e2cc845d197e009c006805b07b60fd41f98d8aa1a330dc0ac8c26a19f33ec0ac8d6aa19b05dc0938fa08dfb1bf46e28e991d4e43146f981551ae604ac0aa8fff1ae543160bb812f022e039c5c9c31b21291bf63418b931b8639a463a816f041643146f781551ade1bf4865c12b1d3941062ab840920811bf606e81170dfa3a960908ea28dfb0614752835901821bf40cb85531d451bf606082690da21ebc37e901aa18b4314864c12f1d3943160bb8bdb2183045c00890b897271a0c5c990c1218a40746238da71f2a34dc861c12b1b9540760db807104d20be4863821f0dd61f5437c90c3025637ec643907b2039430e13490c2a18b36f46f581551ad604ac73d50c1a18243146238da71f2a34dc7ffc0dd1ffd3e5610580c104d2046c7ca86910f861bec80d50c5836e012c038826902de0be410f86eb0faa1a9437c90c7218a037408b81852192030410590cb06b238648338e14a19709a414e50c9830a05bc1348ca320ce3282863c26900e206dc17c821f0dd61f5435286ed0f861b7c348867d02de012c06d815518aa03041058029013a3f14006805b08ba16641bf83d707ea0fcc70750c584d201c40db82f9043e1bac3ea86f9218730dc6a480c10416406a860c2691b7a37ac0b782f906b205546b580dd022e028486087d50dd63e8a860c717066d2f360908e90972701c41348683179a06dc5c98119025e049c85f87c30dda087c17c8dcaa17f1a446438d7b217b03047ca4b9382ee045c00880e7063642540bb8b93217142ee0db804b00e21bb437587c30faa19f434886df0d4a003402d8fc5013a0f5c1fa859908ba0fcc6ea50b9819a01d4046808b034e42942f690b78642096284ac2f913e92f363418c6d1b7a2f3482bc12f1cf52f360bb80cd022e2f340bb9094979b00445e69057041a42da82bc01101822f340669057036a42de71390a5819a01d4046808b035217b412a8f02a0af004417c807104d201d410f86eb0faa022c37c90568d071a0c6e290a51a0a42bc85990b582ae37ca859c177025a045a857c0dd02b235ca852cfc31d4d1a0e34190a51b8641646f790af2163055c67f50af9f863a72856c5ed04b14296025826900e206dc82c909f214a335c6d380bb046605ac10d86eb0faa1a9437c809d2132081c6e58db7026200e403384111bae11846ea50a5a14a42ae68790a982ae37ea853c2331a1d42968518131022e3fbc85050a381ba4286850815702aa32fa850cce902b2352284cc2692131427e84f8fc31b95427e0658fc31ffa42766fd909b82aa35ea84cc0c506b20a5a82cc177025a416284bc21b0dd61f5437c8297212b0d5c0d34fd9846608c467946839b7a1a0c6f58fd92127055c67d4fd99cf63f0e01a8fd89e0b3f0c375468382ee04b408b8017002203746b5868302b233ea341c0d1179a3cc47948683011a0c84782509182ae345282fc0cb20bd423e7938eb6a11b081c14c508b82ae37ba844c2ed1bf5421e6de908599f6055c0ac8deb1ad6420e068803702660182840c5ed08a13ee601a80cb1f7141fe010801f03ca3d6c08246bb80de1aea7d1c07100ea087c10e81b5045e3e8c7134fff807a03f235dc147043e3ffc35d507d8cce0dd283dcea70416321a3a2c71b0e893d4601c8f509ffb00dc7fe5079803e0f4283bc17b0ac541d60bb82db022d)) (q (ReplayFast.packedGroup 6 0x41d485e507fa0be00fc09a80cd036e099483390758d1a3f6c835d0330435419e06090bd00ba36442048d8ea0bf415482bc12f1c7d1f8e0bc87e320ae00fc5f790a4a0af1f8c71f9055818209941188f98a07b05e481e505380720182821c4611c1d3bfe77f86eca08303340bc8119207b0da40d346a586aa0a2c336425b84b603243528e14a06708bc04546a58d4a03246504f4786d20bb2352c09d01923d3c763425b972606dc1328071013a3d1c12d8ce918aa08cc10d86a50dda0d5c7ea81f70586428481990889fb3060c7d0425b836e099412d8c270466086c3768fd503ee0b0c86690d084b7096c096906101a205e40db8071034e0d5c85386a484b706dc7ec900e84af096c3328256a06704dc6fd4f47972606dc7a38c5520be403a813c1b704ca08c47574f4797263fa47a3501d870e10341e7501b8e96121a12ac03f019a09540454f47819a406411782311e8e317a80cc1b7201f09947574fd7851602ca7e9cf7109d92fe63e58bf901fa16447e6c0e30c5d3f1e17b835706a92e4e5c98deb013a39ec0aa86e91ad53f161c383ce9f4700f408380fd012200747ad81e49f3306d40158f97843640d402b4f9185b20bb25c9c09d172639ec37490ce9d5f3f3410d4e998cb61c941ae4e9180b23a442048e8e87170e341c5862e9c5b05c439f4b939cf602745a5c12f0fc70da40668179034d1bde29e866c8db7419473d45c18dae1bb204ec09d0fc62d2c2e08dc51d32341485a8eaf036e05646b9826f05f20b0c10f86ed1faa07dc8418c7d0412404c71a45c196961b6c2e086f68df31f743c285588def33fc6f781571b85170636d87e304ce2d2c0db86f71f7e1be42e08dd11b4e335c1ac80b904660a6a2e0c7e3013a0b0c0db826716961bdc3768fd503ee082c10386ef0e321b6c6c585c11bf62e4c75b45c19c5a1704799c1571c0517067b0835706b242846f18137006e1f2c17a85c100cd38b66748d1517270d647b046f784362e4c1198cd68db71f8c7c886db040e082c7168e9d20c231d236dc09d0fc63e446e18b4b19fe3a747cb8f3301763ec437b82670db53e5e13382c303ee06cc799ce2d02b23ccc6b74f918fc6099c5a5809d058606dc7c88cd70466086c3768fd503ee081c1058db71b9641846234f91836e099c5c986ed0dde3f5438c81f7040e082c7c88c9120d639227c8c20b040e3d841ab8f3118be41ec8688f3381ba3cca77fcfd51eb92e4e10f821b05f208cc68a4b4b813a2d2c5c94ea381ba2f6e09580fc97273a647578dc51d4e0b545c94b4b9dfe1f8c04e8b4b1b8631d45ed8def02aa35bc8658ea50586082c1338f9103ee06cc7514f9181823e7434a90211d473e447164bdba19205dc5ed82c31d4606cc7168f95807e4292751cbdb02ee3e5c6b7820b04ce07dc7ce86951f2a047c7514f97807a42e27cac0c104162f6c02b802521712d2e3f182671dfe027416181b716963e546488dd11c06082c0aa8f5d1b021b747df821b046239240878f909f2b06dc13382c31f2a082c62a8c4706b20be47b08717843e3efc38b4f95836e099c1618f5d0dba3efc10f821b05f208c46238da71b6e3e5469b90c31f23037401f80fc969706dc13382c3169632441058f5d0dba3e747df8695043608bc7f58d81217a047c76a4b4b858605dc7c882070416317c83d8b4b007e04bc85c4f91819a06dc1338f5d0dba3efc10f821b05f208bc1188db71e8f00fc0454eff9fd2427a738cfc707bd1f8e04e82c31b7a3a147348e7105f209bc3f18cfb219e08cc05d821d0dde3efc38c86f91ec20d646f58e7b210e31b406e8f331c4e083414c47e39b7a3a140b78e6904de0be4738809d058601d477f8deb06b20cd40aa87171ad63efc01e80dd043e08740d881b5045e008c71387e301213bfe82b8dbd02ee05bc17c80cd04de069c7d183570dde1c6419a47e580924102352c2650d491f8e00a907e8dc301b437047e180963e62340c4670d0119e60268678843301c410c47df8186410a3edc46320311f66134901a883f01cc20f47d580e641523e9c04d1fad1f2e0218f468f87034c7cd47b588c240ca3d9c06d2079016e024805a80af012402b40598092016202ec04900b9174e32885d28ba319442e845cf8ca2173a278c65309e113b632984ec8b1318d42c4458b8c6a162a0fbc04b03ed02060368080843701c410d414780de051a1f0c04d07c10f7e02683de883b01cc20e43dd809a0f721f2c04d07c90f8e02683e283f7012c0fd41f9809607e220dc073083512c631b84b0895f18dc25744ad8c6e12b210fc071043d1926319864885fb195417e44f38ca613ca277c65309dd1ec63298efe8607195418143018caa0c0217fc65505fd1936319864c895718dc255421d80e208722c6c6350b19161631a85848b0f18d42c347af825e41d23cdc7cb0f351c163e587048d631f2c358478f8f961e3a3c3c7db0fb11b0e3ed86c2801b1f0c00647658f861d9236bc7c30dad1cfe3e990268cef1f4c33b47278fa61cfa392c7270e491c4e39387128deb1c9c37a46e78e4e1b9a365c7270d951ad639386b48f0b1e1c3c247718f0e1dc23afc7870ebd1d263c387488e7b1e1c39e46c98f0e1b223d3c7b50f4d1e763da879c8f231ed43c847a18fca1e823cbc7e50f2d1c6e38d87b28efb1c6c3be47558e361d52397c71b0e5d1dee3bd87b08db3) (ReplayFast.packedGroup 6 0x87c7df900b194b117483647f1843a09b40db8071009602747f48d1505f205bc10f8fbf201611740bb812d1e6202cc3f88371062d23a610e809d194a35ac6488c2718aa0be467d815504a230dc18b88e90256321a6b5c27f04da06dc0258e691ad6348a734c2a11fc937160b781691c0536f670a81551ffa363a692cffd214133ee7f2808b18aa00f46924ca5813a09b40db804b1b7a02b40d6809d04fe01c46e28d6b1cd2324467d8ca49cd3153c13f8fe5006a08bc1298065011a086c1fa84310a4e1bcc2288755081e121c23284611dd537167988ca09b7b0a7c1b98d0f1fca321a6b5c0711a2a349c67dc2f902de11947ee421d813a36f46e28cfb043a055c0ac8deb1ad603541b58179034e04d473d421d9b7a39a40ae8c6d1b8a33ec05b8027013a0874748468389ca051a10ec1571bd603540ac8d6b1d0a05bc17c826f016e0124037868d1fb61c5439f821d045e1a0c1568e2786ae3d8416190cc8d0709fc3414dc5813a033c0ae8c6d009236f40378e691fee389c0da8dc51bd605a405f81551ad600f4045822f0c0a3a4c747827108ca3f7a6e2c15d18da027473d8e691b7a3a3c0618dc516963a126e2cff71c4e06d413782f9043e1bb47e88ff71c4e00ac7484d05830e0d5236dc5290cd105766de9085013a36f436d8deb02ba39ea2e0c187046907560da821b0b8207525fcc4930d112e562ab848697270e041ee415d8f8604dc0aa8d6a813b057404e8ea6972316641f9409d82ba027474e46fd85ba18ba11ac28b1e5d02760ae8dcb013a055c5fc409d82ba372c0ae8d0f17f22e4c0ae809d0dfa321c11a87e582423b2211ac1692136082c0628267030608d405187e4846b082c11a47e59d8e1f9476446fd8dfa2e5401a80cb02ba2e44019806508263aea37ecb95006a032c5fc8169018a2e4c0db807104ce012c0ae90911722081c06d80651c7e1bf42088ec71d7640547604b95819604a47cd4b919af6057604e815d1722371468281591729385e2c8862e9723057404e8b911c2e335c0ad906a9c2f055c0aa8df38dd232fa6c8c52909712e465c9815d013a2e446e18cd71b4e06dc11980bb1e9e311c105900e972302745fc8def06d20b6409782ec82bb02740ae8dc516962e446f94d738042078a5cac6e91ae52e46374909684b73cdc0f1415d813a057412d86e91add096e6e18b4b02aa37ba11ac03d203105765c98fc3013a3abc066815d0416311c62a81550dd230da0aeceaf019a2e4c7e1809d04b636445c88b95188e41ac0db8265064a046c85e868d1f623f6c0fb821b043e08d415882ff1f9e05743eb4d919d5e033412d8b93013a385c81986e9023205540b480b50142028c13290351b221f963f2840906ae01747ca868ca0671ba481950558e3617d281ec021079940ce45d811b204f04846c84fe38e7e1ab4346873b2145096e12d8da69d5f2e4c0db804b04ca3f0c04e8eaf040e082c62f8c47194200fc5fc816901924222757cfe3172606dc7e19033018a40f462390271a6e00f4757503d9fc640cc08c8b931c2e406401e803f213d40d60aa8d8ea06704645c98fc304b6311c6d39055026a36dc81a803f20653f8e5c981b7009609940388fc300ea02747f182070416317c6238ca1007e2fe40b480c920f53f8e5c98fc3013a40f47f18c47204e41ae3748d36a04f06dc132811b217a41543468db71fb600fc8354fe39726027470b8fe3204d428e02d800507b9427e82a81551ab940f604e825b207a369a5c9cb931b79425e0aa8d72a12705546b746218e261882848cbf921222e4a80cd033018a4062848c1b7006a40cc062900e9c2f2fe404e86e91c2d422e15f80fca11301d4038907b9fae3d14378906a9faf1174231846519463f5c6525067826e018270bce17026234927ebc1871fad385e39a8d2582aa30da5fccb93013a096c103820b1a4a385c5d08c551bc637ec01c90a1026e2fe270bc20b1c2e420c374907a9c2f385c7d1cd0f1f2f05646bd4e179e9e4342692c20b1a4a31547e18dfa9a4b2d2c7f4907a8fc704d40d3425b972606dc12d80c10fc634947d18ce89a4b1f8c12d8b93013a385c05180c1036e3e5c6928fa31a1d349637481b720ce32fc08f8d24a0cf03047d1c233201d3e5e06081b704ca3e8c7cb504180ae009c6874fa382f2030413283691f2a1a3402b805d004e348c2048d249f2b06dc7d88fdb03ee087c16182f706a9385e3f1825b01822e4c0db8265013a385c7ca8119026a3e5e6878233004e3e5a7cac1b702f23e543748d0e9c2f1f8c12d8b931f4604640978e16a06b06dc132821b0dda3f448334fa3813a05e43f1825b172606dc7ca8fa305b2343a7d1cb93036e096c04e81791f2a1f8c7a38d0e9f2b030413280710466425a70bc1b704ca343c6bd8233217a40d410d47e384b603045c987e31f2a046470b8d49203208bc1188fa31bc50bee17d87b6a04f03040db8eaf84ca022c1178eae9c2f047c70b4f958fc602747ca86e91bf53e563f1825b01822e4c0db804b04ca01c404e8d49217a1a347ed821f027e1cfc70a846508c6386c3358e188fc7096c5c9809d0fc6410408c817901822fbc8138f951c7d421e79b81e4a0ff3f4402d507588f6417e1c383f28fc703040db82650fc641fc82f8feb045e086c3768fd100ba3b242048ec6a0bf1f8c83f905f007e03340db82651af6))) (q (q (ReplayFast.packedGroup 6 0x87412780b51a2a03bc67d8d6f190e36de05a8ffc9adf362c68fcc55018e328267dccfb0cee321a68ac21d049e02d404e8d15214230dc474909c9a2b39a433b8d0f1fd2321a61bcc3702aa31523f8c5fb0cd91f8e13e80d506d60ab2376c49109d90f660bc87e2849f093c74e824f013a370c1ec8cff02b2055c6b78def025603541b9869f82ee069a1ecc3d91b8511fe0d990211f3e07da1ecc0cf0cee37bc0aa8d6f007a3a8a128c15902ae35bc8418dee849f087404e81b704da1fc4128824f07b2335c0138dcb1a3e01643468fdb0dd90f66127827d07b208246db8dcb06ce3fe21ecc24f1b9609f413683671ff236dc81083d90d1a059c7ca43d984fa09b4038804b20421a3439f8f951e62061c6ed424f84fa0f640b3816902e211fc104869f17de38fc6fd8ecb01aa0dac156824b049e19a42b081ac8d3f0f640b48171013609b40db8d251c32403c17b866b043e386c82a86f288ff0f640b8816904da1a7c23f8ce91c32009c02b868d1f623eec3358e1b0b36131c707447f8d3e11fc1ec816704fa09b41b58dbc8d3f11fc1ec8d1502d2059c13e826d20421a347ca836b1bf511fe1ec816902ce09f413683671f2a1a348108057004e00a46f9836704fa3fe45a58de287b309b40db804b07b211fc687869f01aa42a2693c40d07e51a7e13e80710d3e3d14378821b045e0ab41b590a88d3f181476384651d9911fe23f8e531a4e055c34f4e5380e23d1437886ed843e0bdc807469f81aa385423286051c3511fe1b3827d00e20ab4117821b0dda3efc3788fd120161a7c69380270f66016423f81591ca6055c70a4e5386ce05e40d381351b1d349e3028d2308ca349a6e8c4630e7d36f67ca868d20810f666de826d07b21a340db8fdb043608bc6e88dfb2136033c7de4e4d830602ca6e8c3d90d1a09b40db8fdb043608bc067827d06ce0ab21ecc27d20420f641b38d149b7b09f4136836b02f236f43468f9504120f626dec36b04fa40841ec4d159fee38fa1ecc0cf04da06dc038804b1ff20ab411786050436396c80a8e5e84a31fc410e826d036e02741288dd11a2a0f640b58da701aa36f43468fdb043608bc6e58373055a09fc3374dbd99ae009c68f805887b31fc4128809d043a34546e88dbd07b1347e6eb84091bb10f661ec8dcb041236dc68f8e499b4e3b0466b4dbd9b96349606a867687b3335c013826d036e0f6402b821f04361a3411b8fb11b6e3d741938dcb1a4a369c0ad8d1f1a6d34961b9812f116d34566e88dbd1a4a392434690211a29392613681b71f623f6c7ae8333043d36f6136807100963fdc6db90210d1a1cfc6de8dd69bab0db43344dbd88c2118c6ea84c71bb534961048d159fee36da679c53d0ce109463f8821d013a094406780d51ca6371413681b705f2087c1ec820919e522ee204805907b71a5c3aa848c84a31fc410e83db0412027412888bb1c92345479981592026360245dc09d043a1fc41ed820904a222ec679d0a119e642ac68fc0431d4533ce67981571bc522ee10e826d036e0be410f86ef0e3202743f883db041209446de8fa30cef05dc33b42519176094268dc185022d09467fb8e3f1bc62ee40aa8d5d01ba00f4095808b011a03fc12982510db522ee0bb8ff71c7e19de1b9903a87b71fc410e826d036e02741ed816f117634540138676917705bc6e2826d036e34947f58d81005219de02b868d1fb604fc10f43db843a1fc413681b707b60f6410f82f91a2a009c02b868d1f623d7416181591b02433479943d984da01c402586ed1f7e3f447ea900b00ae01747dd845d005a009c1fa83d90b32346c82f8d1e87b7027410e87f11c9a3adc726826d1a4a0f6c70181551b0204ac45d43db80ea09b40db8071009605dc7f58d8101b600a402b868d1f621cfc33b8fbb08ba0f6c0598ed104fe3b6426384711dad394e7998d149c9b09b40db807100960be410f86ed1f7e3fdc7e88fd52016408402b805d1f76117401683f507b21664726905f1ca53496117824d1f3239223f8c21d013a1fc46928c4701a63e5c6e54f3188c6375a775c15b19ad362e0698f309a4b349406980cf01aa362a692cd251dd6321a80acfbf08ca402a775c18306ce1ba461b815520763152764cec9201534967758d249f2f04c47f0801100c13bae7758f9721513e6e8218e149f2f01f47cd4eeb9e9e420c7cb4e9382b2069c0998d7a9a4b3bac7498d24a01f060c13e836705b20d52749c18304fa09b40db804b11d237ec0b48e929f374284798c03720cd3bae7f48f4f1a1d3b261568fbf045e086a749c07100ea3f94059822f08ba3f7a3f8c09d0fe2034c06780d51b16311a3f8c09d0fe2311c7498da71d5e335c0ad8ffd1a6d3b060ad8d369d5f23a46e54e939e623a3e1b98dca8fe3087404e87f11cd23a3a748c50b0f7d3a3e03e815721423ff462a4e8584fe0ab2734c07d04da06dc0ac8cfb1922434417c821f0dde1c646dece2702ee35ae09381a699f733ec6c08037211d33ee13681b705f2087c37787191e620dcc7138d7a91d304c43e147f1843a09b40db8071009623a43f88dc519f6324461382f900ea087c7df900b08ba02cc0c28ca308c6328267dcd251b8a09b40db807100963f94117821b1f7e402c03a845d016606146de8ffd08c6364c0aa8e188fe323a410e826d036e01c402587f11922309c17c816f00ea) (ReplayFast.packedGroup 6 0x564689496b850207040ff496184f6417a4acc96b12c20e844ac50678bb6085c3eb8fcf05f941960e381c90c5d417e0dc81fe9a4f0e1c69350558b360f8a826c429085e148c707504380e611a439f41d3841206cc0e950418aa214c281dc17f061e053281ac0d5206705e4059502781aa05ec0594ebf9d7e1014767501984f208fc80ac1bb0449404e06890529e133c24324458b8ae2162a7f8c437086632ea76fc3a108323b7a7eecc3707b93f5e1768f229f7311ec33642cf819a3302164c2c90c2a0b3a7d1c4e908353e6e02181029f3309f41564f958f0a1f722fac5cd0be93e4603c828301653d86075830d1eaf15147c54f518e3e0d727a7c0471e6716540f14f31808e008a78ec2a5064217b4782c08704b93bfe13282971e0a400a779c0b1014a07fc00980649da311cc7684ef1861e3a7a777c33b056e0c4a775c56f0b0d3ba63cb878a9dcf14943344ee58a4a12da083c0df02990406083801102013b6632d871306013b5e24a86889dab125425b4ed385d63c8a768c38f07e53b363c787a487a7178c33443c9879200541e94ecb8ebe1f72764c521092a12e2760c5d71b853ade3ac878d0b0a186c2554eaf892a12f2752c3c109793a8e1de8ea1892612ea74ec7c10f4e174a749c49309713a3e1e085969cd31b243ee4e5f9eae191a72dc75f0f9e191a729c75b0959389e3e386469c371e043c187590f9212b430986469c3315ec2bc80229c2b125427f4e0f89361402701c2a1209937ce18f86689b0314346c04def8bfa02ca6f5cff506b9378e3d387c09bb30c941ae4dd78a8a19c26e2c1bb044d370e03980711b1536de7f886469b4f145c037806d1b27064c0b04d8b8ae2174a6c0c49109e5001e02587391f923e747e5800703f135ee03a80cd0165352600881dc9a47199433384509a2b148c282467d8b3e1e7433e4cfb80820232674c2f90671335e215842f071206ba651c04303c532461ef902f00b50cd61348359066931d631d81e2988f00b41fd83df186f40bc02c4bcd806a02325a5c0e5216523a624d84fe8fcb05f4072814c8f8717b422c44fb89f61baa377c0d30cef00ec78e42518256045a127c49b0a3e14d427f421d8276045a0c5c0df02bb05d40a640ed817a00c421f8080813b05340a980ed09fd014e04e821d00a6057463a818b1d4a37ba0c5cd251d3905766e1815d1bde04643e190b082bb370c74e906504a233fa029c21d02ba093c0c58053017e030c05b8e151a463b1c6eb826d16963454769418b849e087408c809d0cee062c6238da701721f0c66b418b8cee093c10e809d0dde062c643824f016a23a410e418b9b16062c62a46ef979a30da33bc6ef0cee33ea377c6771b9619dc10e8db7190d19de04e824f016a19da301c6030cd1093e10e824f19221bbc6d381211bb11c5e015805a8ddf324404e821d02ba093c37787170dd21f946fd46ef8e2e3714377818519d206dc02582531a9204846514d6f9ade118c2368ee49adf3bc42308ee899473bbc2318ef28ddf37140db804b0232037408b82c3194633a413681b700960be4129821f0dde1c647b0818d1a91328e6e284c71946094c674ce0302423b52651cf9b02423bbc2308ee68e2f012c0db826d1ade35ec08c8f911b8a328c1298ce9030a1c5c08d8d499c2a118c70c4ce988ba352408d81591c2a33a42328075019e386c13f80b29a93409c6a44d6f9af60d9c6b74d7b9af6046c6fd4d6f86ae371465182f9043e1bbc38c83368e2f1c5c6c74ca39b02046c7014c91843a046404e8c911d1e328a648c09d1922087269bc5810c5d328e0bb8c9a9923035408c817719220dac0d34c91994605dc06a81191d6e32440d34ca386e6035408c869e993703540d34c9186e20c5c84a471788c6364a36fc0ad034d093e0ae809d0e2e093c62a8c47190e328464d8c911946033c36f4ca382d21b7c1b3827d04da06dc025807100ea3f5c7644c9b82d206dc025825308c6118465184c71935093e04e824f043923a608c8fc0849f23a408c824e91d335bc6d38d371b9623a47754d6f9f7242825e6c1190f86428238bc09d01aa057413681b70096087408c8bcd2106311c6508d6f034e0dac64882f90e2e389a5e6c09d02ba08745e68c87013a08740ae8bcd1b96027410e815d179a36de7dc8fa2979b04645e68db7188d2f361b98bcd01aa06dc02581191b6e069c6b7c16702f205ec6488d6f194536de06a90651ea20dcc0d381ab015a05ec15685e704be31b63338562979b32846eb8d8f1d8e41940ac8d2282bb08740ae8c6d1b6e2f346f54ddb85aa0e461c983910c5d36de6db8e7a9b7b1cec1ee4db79a4a02726b7c46304a701c413782f91fb9093e0698fc0843b093c10e825318ea030c7504253843a02741298d6f1b163a726b7cdef2126370a129c21d049e094c67f80bd1d41094e10e90651d390876127821d018602fc70a824f043a094c04e4d1f86e219a268ac1b705f2431410f82c31dfd094e05a80c30cee3b1a10ec24f013a08746238eaf19ae02f46eb421d849e0274129821c87b3124c25b425384a636dc64380b506ce0f6468f425384a6434468a8d6f1a1e02e46fd4d6f9a2a05e41b580b51d26343a68acf4f2141094e1298c371696321a129c0b504a623a46fd80c71d8d094e0bc836b006a06b47f2808d0a4e094c78e845099f7420c643421d813a)) (q (ReplayFast.packedGroup 6 0x41e211ec5df039e0a4c11e4dc7808202426dcce651cf6173474147b78c8615cc3db4d9d864a1c1a6a1c3250cdd34c600c81fc9a5f3e542ad4ce38a4e338a3dec7bd1a331d7c25548258bc22092689c7870f8e1932684cd411a5e055c65b4ced864a33ca671c5e5106d22c632088ad8c663fca40ec5d9103921f628e8511112121ee03a800f00f200640f1825e90f301d403c825d04ae17ac40c4811864201d403c82a7102121de2928e9290e71dec7a248619a7a055c657485d8c8218fc42e485f8a3e06a2400c801039e210a41bc07b00ea115a412c5db112d1c4624884ac866701ec03b852106651c363f780f5106d168e20c85d2866712542824141814e005c08b81410b460ccc1758850866720a40a0833310b23c8c43088a9056214440a182ff0e221dc438686130c8613bc45888038a5a1f9e2fc866c8e1b20a419981411e46218415888591eda22a22d1c3330282005c053811701520d542d18f2310a1168e097812b0e190cce0a08829002e029c08b80a9013e006419288590666050c3f38cf3035a217c31c866f0ce23c8c261812b03fa0b0431785a310e62094193880303e221e2439c07500ee366c696815b1995217e430832710f91f9e41480a7002e045c0a088590666050c1928ed30fce19ba42bc32100ea003c03c80191e82204e63a825e8fcf17bc43082b1015201d403c80190e0e081445888b30ae61f9c405881f064220462f3825c9017176c10b83030ba21c3e3d3870e8fcf01e403b82a710161f9c0f88db88fcf207c10b88b2866722a442b83271e460bac439432d8f821e442c24141814e005c0a0832d064a045c19988770cce41f40978378866722b441480a702820cb419285090c66195404f885919e619bc3838333035a420c2f7814310220c9c43d88790fce204a429c7a70ba1204603c80771022214c42f8193042e3672456c0750282198c333807904ba0cb443bc3250c0a19ba438c25f1033003c00c81e28fcf15cc2ed82170663378c2e8432d865a050428486670c6620a432a8017014e045c42c8331025643341be82a70fce050c849885f1022423c43b47e78caa215c45388190562419a198c82902821f9c19888590a1218cc32a87870cb61c0c38982ff028621c442b4877842e3b6242cc07b00ee20ee24d85450a0d203e32a87868fcf0504333866300ea01e43f3825d101e176c42647e7828220a419687e710ee403c1b582b100f601d4438909710761c0c0a190a10e16380417e85cb10b2148445348778cce198c03a8079211e401c40847e7802e029c08b87e70cce04ac86683768fcf005c38680f100ea01dc3f348718c820b323f4c65520cd0cb641280a701520d544148017022e027c03d807521260ccc12781ad0e1a04ac19680771b8d1c3603a807719c61c32199d08910e10cc615888248283029c00b88ad1052045c0a08e930666215c158887106620c943f488771077190484a4331814e005c45688571d26045c6768cf3114621dc68483311075342603a807905f2340c0ac8d7099db01d46848ce3034621dc6c181591a31338e6768d4302b2338a684c07500ee374c6988cd110ee056c0d18da090e320a442b8641056202a4053807506aa21cc1938f83059a33b417f88558e161c0a199c0a702823a4c41480a906660d5442a8cf3014e027c0d68e5a90ab21544388cf3210921c60a1807500ee34c4668815b1f0633cc4384855802e050c41d80f11be90cce0538017022e0ccc3f4c1a30ad51c366848da08667005c0a08e93105201d403b8d1301e20ccc42a906a866720f432082b102861c34198c077002e42cc07880a71d26045c08c807b00ea01ac1928331066637d426684d70fd219c42638c431b96333c6978dc9005202dc02c84671f25344e0a08e931052344c72dc855028620ea689c83d028619047498d13106d20ee03a8077107634ea689c4cd1cb6344a84bc07500ee367c667815b1a5d425616686470c9e1f42849c64105623db60a1870d85fe3db43864d138a1601d403b8491099a12b441dcdab02b6336a0a0c0a7002e22b44148117025643340a08325212220ec8498493096e344c41286330caa0ac441e85110286135c17f882f0e260ee41de865b106617744215093802e003c08250918a7a15920a0c8ad10760504412508f8bb6217a0a0c0a7002e20a408b812b0286423c8668140a11f029c00b81170256423c0078321020a124c25b807700f2370403a8ccf001e0064407807f046e20cc6d983c103c9423e8668017014e045c0958377104a05064568141105942268668017014e045c0958857028221ca456c07b00ee228624d8504913b009c02c90050f6521de44e84cd1145216645084cd1159215642a84cd10b121c643884cd10ed421684184cd10e20c9c42a508390ee0c9c42c4f838c820ac41938f8299b3056c0aa8cd8a0f70c84153837c9ca7394c3df4ecb9d9612aa700c53d0ad137e6333837c9a2701d403b8dcf1a26055c6ff4df580ea01dc8354d778f1a1e1c30b85869a1334c40ad8cd099db05540ab8cb890cf056467647e79b8e34240ac8d76828301d483d832d064e0504432432d9a12055c6fa4141a0f605043f3807b00ea01ac1968cf310ce064c6708dfb02b213a46a08e010252131c6278dff1bf202dc26b838508ce19fa83dc0771b3e371c0c9832719e6219a835cd7f1b9e) (q (ReplayFast.packedGroup 6 0x3aa46f885551d553a762b98e9c82931fc40a451838c5213228c0c023057e45fe24f862ea2fb0c2c338414982923d348bdc42f22f30e54264517781921a8a7fac19306c23fd43244ebf9d7e322a3bfcf710efd45d600a81e2a2e711dc304517187d644ca8b7c6390cd1052629181491c1d45b60dd8596a2d737ac325516983b6165a8b3c6330c6e28ca8b2c175034d458e0ba80b2a2c30a9c304515f808e098274ec6511d3923b60c788eca2bb078c1304d978c6a365a0afc19302bd456e0e082810459456605180a1045a00740a6414982921f92212c175035905268ac85230846109403d831f0296088c0a4802308b6011c1548260a2b3108c03d80870fca0526110814901652e965d285510aae2e9a6cbc6510bae45626cacd4d1b2a15546cb51598ae23a728abcba5181d45562eb8a02a2a7195432889f4974b2e942aa8c14a2a30bbc5f9514f8996133450c514d899a133c46b4df58a3637d285dc0c321751d0e2358742a13f136c84f421d830a0872129c16f04a503de01980f6a26f178c89b512d818644b2409c65d1025431e06190c6a083118c8204f61830e3d82674c26f19d11a060618680a27718ac89d458b8bae162a11ac0750469217e0ba885ea1ef00bc87b50f9809643e233dc04b0cf542ae0b890aa9edb175c7b650078c7a401a0e9c02b03a541562379054a06b09f481a421984de08623edc0c70fb51f6606287d8883f11ac20f47d588ce1f523e9c2710fa544a60239128a23b117c88e514b830243fa888c0cf22213e5e0698f96a293034c82e47b3816e1eca889c5a7222509161418244903b178440e50a3806a428a27dc18109f5451e2b985d283f3166c0fc5145814602941138021085138d623e8c7d850a02ca62fcc7d18be082c71a4c7d840e082463e4ed5856e0b8a6e1c5350ac51ea633185d500de01cc03685e50bc6212c41888411b861ea43a48771228a110c1cd83a7106a3b5441c84f3091e12da76ac6630baa212c2f188411b861ea43a4807300da1794418914508860e9c41a839b1da945162f2851d1061450e1a1866ea283073c2ef8eeaa27f09ec10140f7895203da823c01d0022078a7eed047000200247ee513d803a0c6c0e1849b029d44ee18a831b063e3c7a89cc3cf19ce0f3289bc6630bca3a4c1e451358372080284cc00907b90f861c083e0992308c484c41f9992207e20fdc1b703f544ce24d8545099144c62a28e0e99b7010c082458b874e162a433ccdb10ce36aa483c511120d44be06a85689ea70c6411f8f5292af0e9c1d18956846b032c11a512d8812155c246512b836609cc0fb4bcd81962f3207fc03701ba04a407f5129847e449e2ca81bb03c1449624a8500a24706040834f878a223e1a890c62f0716447e2bf8022a23b0e0c219841aa23716a485c4efd83823bf27abd065045938ce0bf830f05060b6407283551f16126c7ab84c89c4b38941058e329ad705dc0668d6aa23303947f0485f90be053a88bc01501f9094606e82d504a144560dc8204a227188c31481c304f607fa888c243221f0104045510d880610fc01880bd08c20e0486087331f921cac3a783a9099e121a885cfc907b9442601d841300c5441e7a081a6a20b17742c250798c7e15bc83c8648a17b166c85e51038a5212f2880c50d092212aa33cc1b30cf11a16342864ca1ff13f40a74245860a091287ec1dd0b2d336e0ad815519b538ce1048e328cf701c40db867aa1f714a425f50f980da099c05d86aca1ef08e40404d7d836607da6bcc2171ded30d661a8d7907fe35f287ac1930abd3b3e1ff8ecea1e7102476150f1836e1f827ddc26d1f7511fe104847e8cf3081c33c50ef89263b92650cca1087630a2388c50d0e2143b61048e409a8f14a41ec4d359a6a351c0ab8cbca1d70ffc6ca50e98ae2175c2c350e78cd20db417a4ea58ade16126d2ce6104123a52673c5291d2533561fd8ebc987730ec6d2815919cd30ee0ad815519a90f4e31d83d2985b124c2948ea49857145c2ad4c1b870a106a60ccc19185a305c0ab8c2a9833306460d8159187530660ad81551831439675c8c849923002c0018c90a1c710c41e84eb987fe101475c50e18d1a3eac1ee50df8bd63d02737c5eb0cd1311e1c08c469c4b38941068e6ea1bb081c1048c80a1b7407c14c50d98e560ea286bc23f0559435619f90d3863a0de2868c055189d433e10582091c61432e3f090c980160f92409c6611025431e349873707fe0f74862c00500b10cd60b583348cf3099c3f041f98cf207e27c0cf8106b9430e18f8314a1830e041fc83dca17f06cc85ec27503f142ee243907fa0fe1d3a055c0ab07e542e623d83f2a16b16b482f50b3888e42c61c484269eaf0cfc7ab50af838607f23a1c41d0be61dec3a150ab89d2051a854c0cd0115429e24e83970c5d429600980fc83f709b40fd50a381960192379c21b0de61c6c2f9487390e617ca84fc195213b37ac326509ba12a18ba84bc1a50acd425623b83970851424e29e8562a11f1f043d385ce8edf1e9c3b7508999ae3cb2777c31d1ddd421646880f51459420e0ff8019016541e63e3878d0b091eee28886530562050c3dd46b38d6605826fac07f1be941ae300866ea0cf0c743345007892618ba700c5dd1c013e5601b80669edb0e8c76cc5710b09396e1a186709c030e842c24df582ca1da42574de38022) (ReplayFast.packedGroup 6 0x4a660778e929dfb0adc77e8ed4a52f01ec05952958bca45ba949c5710ba14a461748f22a41f1944907528f8dea1e52946c1cf11694a2e26583a322011cf61d1873c90a71f042b88852a42307c42cf476d8cde11f4338473d8eda49ca205c7930e7a102a4dac4cb242126ce4d989b4a51318d48dc458d874e44048cc858c9dc3194431b8f390b1534761cf8ee31dc210dc68e5287807a040a942c4d915b14a0e2698a10a50317bc296866ca4ff11d4215527d893a18ba93dc4170736114293ccf7109dd1db63b6875b22012c1632986511609493e19f924ea4ef11d421452758c82277a928c1bb24a1496e29686709eb33d643234afd95fa17842ec89bc95fb2bf42ed89aea3db47b492d8992a4e712443d8527186763b52780c4911e0149be009802107953b2e3098eca938b2b0428a8ad0936327142ec85db1361271658585e113892ba657488fca4db133426884d511ed49ae320863f14dd2ba626784d315d149a653c84cb14b949969328aaea4cf0a4c1ad514fa29e286452284cb1465453e933914f09ae2832933ca1109a228aa932c4d71539243e53584d114ad23f648b88fd0996243a931d25306254986215925f88ea11dc336525d8ca6194451d525b8bc2289292cc5150a16287292bc315062e01e4929525580ee01e418b5253857a0afc01141cb8af6072a927c31700f2493a8d1d1a30855494613c8226a49f0cfc7b58317249b0a14337524b86263c7c31752498fae3dc47805247871210a2922c63b057a15ec31745778af615dc05552439e6e0772920c2b706960c52902c2b706960c4a8f2c653240947263c3871f06c146be24984c8a2f3179c6f9415f8a2e057a184c14906123d348d79179085946be31e85e50a5247242178395235d0c260a4849506123c1426451c9a0ce37cc8f243098292125429085010c7a179433483090d12472491283c3092a18f403d9121092a3b442644b299652143c2858b0c96532ca428a8b068aff15fc317523f8a2e1444594523d943e143c51a523b80aa049277ecefd062548e618c83150506089a91bc6331a2548d628b8511146948ce31e85e50a52419a6dbc6331b6d48c62928562a45f0adc803522d8a42125425b8ec9071248ae02283cca45301fc6c952278a2e2aea912c4950a4212da911c1cf126d488628e851716192c2628b8b089557145c28e8aaa96131474584521f8a2e147450f521d8a4212540238043097943f62f190fca4372c6c2878afaa43318e415b862ea2db45b411351618bce458258cc5110a2e2c6290bc63f1fe5485615b831a9e13175c7848ed8a427177c3c35211874645ee76c8d199a321e4a0a4c1491e9a1fc48bd520f9e723b628b6c57b22d9483626583a30955482e3c78720a413011c1e75207831215a2902c4911d95480e0e78f0a9acb353c6b2859b1ab5476600e8226a39f149c2b141498292197433185e50ce21fc43368429212a0e54280830d0c5d1d1e8e78792829347643a385230cda17bc3f38149082e26245188a2f0bb615cc2e787a50f1e48149018a2ca40b1f9c5179141126547663a3852323b2480e31d8669060f44c41838670a3b31d1c0a4852323821f9c8ec8a4913c22934901867122de0c1c89852038ade190c4c985df14a23c2c0e7893ca3b3146c31b87e7082e19b42f79201211e4762900c5d70bb6263a8ffc63f13bd47f62668a40a3f7073c49951f98b7a29428fbc49b0991462631b91888dbf035436f82ac9d9718dc76551898a26462235ac7610d6a04928fac10f11a947ce7b38608a3cf064c0c688cea377063480047478292471c8f38747082e286c5188a2d0a3a18d48dd51e98c8618d47f951e7a1fa47ca3a3c1490fce105c8f4851b144a264c4da8a49149a0e9c03f856f0886479c3a351e9882e26cc28d86370fce47d48f491d98ca2291c2b987c10f4e47628faca21237746ec3364b118a362c428f9d1e5085147c62f78608a3df194445649b38bae26ca87ec021002a43f28f2c0b1014a47928f6c5db0bb2261a8f5c07f088547a61d385710ca218dc3df91e78f1e4412588c51d1435272618e82b706760c524dac9c90bbe17744da49c99392178458849b38bb617644d951e5855a45ca87ec397071243f28f1c5970b7e0f2a8f0c56314552bde28d85170a3a2bda8efc03f01192aa628e8aa8a3bb147457e51db83263a628ecc5cf0bde19b28ebc5bf13a5475608788c8a3a717642eb8b08a3a317642eb8b12a39f1d7c2584149829247367829132a39718fc32451c98946052c28051c7867e19c28e2c3a72387177483c51c1869619c274ec5d91d3946fe31284c89e0b0e3c23984288293052403d831f0ce20d3c3f88f04a37b175c3c351bb8bde423a8dcc6510ae2175c8dbcf390b0d3c167018f05051618228dac1cd0b0d423e32885710bae423a782ce031e0a02ca8d9c5770c5d46c60c9818d1225469629491a49cbf397c2ad51af871212da8d6c32122dd46ae3d2878f1db146a631986351495469e0c58564a34b0f0425b51a3815e045a8d0c01f002a040a8cfc49d0045362e2eb8d8aa0134024323519d85ea2eba8cdc34b0ce946663af8792a32b11dc1429194a32f17bc6a15195845a00842175193899a134457351918216008a8c7c15506b946360be918b81ca053a8c4c4cd1b6d461e3e4864ca30b11dc755d0a7085d3aa609e90c29be3))))) (q (q (q (ReplayFast.packedGroup 6 0x448e19f83749d6f448c27f4e279d6e389a630cc610802395281ec01320794d9e9b38e92a6fb1014759517fa2fe008a91ec47d24794dee2a68670a5b3126c96c530f83e24c3a9bcc99113e6085c5265377809203041329062852f4d341068296833306641a1866f06f6067c6f753758c7a148433453738a3e053a9b8c6630cce09725edc4931d262f6c25b4fd38a1a12442b883a7220a10647e9536d90ee14949b3c045096d333e9b69367199d4dbe06f80e30a014db60ad8cce9997056c0aa8cca83f311bc0fc536b816e016a9b4c16b018e1ab2985c2850459368e32181f1261535161a3867099cb18dc28d8786971733945c5815b16ad33960ac815516b1334e669815902aa3392669ccd302b6368a696cd2d196134fe6618d3b02ae3532699cd3302ae3512696cd2d02ae34fa667cce102aa333a9b3c1591b3d4d964ee81cf12fd4d8e2e6888c9a6334c4059534d80564d329b0c02b00b14d7e0e181fea6bb007407e535b80360f325edc0dd008a2f6a9acd06504494d5e23a84fd21614d5623a90b0a6a707048374297a03e0a5a9a8c2690d994d3e2d3862ea69b083402b534b804e01629a2c01126894d2615882fe83cb011c01183b703c94d1e17082db06f53486232846f1a413bfe0da82311dfd4d1600f83cca597008400f92ca8e5f1cbc350534383820a040fe4fef81ba3fbc08b4f49806e3d229a0c0370205002600383df0012002c3f0533fa22625842cb4b9587fa2e5299ec38924ed156623884650ab142de2f390b6a677147c29c8500a6730a2410153378a6e158a99ac4d50a3636da999c5212261436e06090db00b54cc622f848883cb011c0f2532f8a2e34ba35ac6b509610d0623a8426833306641a0837aa56b17bc8b045878ae21e443d392b50b0d4cb619082a706f1364e15885171b260c9c3608fcf05fd344e319851d1a25340e0238d0290a718d4429532b8bce419a994c1cd04c147468e88b370bba2c5a815c04920554c9e0e18200a64b16b4693532388da4302990c467070a0f7298fc0e522954c760bb812f03514c6e1c083f9263312a41d451258a42449298bc34305e14c562f38f40a4b70c9492d53138182016a988c1f50b3d4c3e15882ca8ed7135c3b58f88a61b144c2668e5e9dd33ba42d0530b85620c9c16553098bae1e343d18eeb256b478c0e6821504b1431e23090c699d305bc6744d6f8a5a35ba949c5d72569478e2eb92929633146c58c4ed98bae3b62747c5e91d1d08d60c38234a1ef02ec87b513d8a3e478a3dbc6510f6d139e32984e688ab0af489e445388aa198c22953078b3639c485e5305880a00b402c52138c6a484a6bbc6351aed0a7e152829f01654c0e28787bea603149484952ff8cda0a2c338524d8cde0a14926831701d6053a6f5cdeb0c9137be2fd8dee8847108c27f52598a821fc23b4c511092203d425687691f0d48f613f9026868f0d1c1a280b2a32706941bc4c2b832630aa58fd19315ae135c58f51e58076019a22cc07500f611628bfc9bf22fd29c692c923c8ff314348f247f58ff2135c26d87f48ff31fe426e8888938b271428985191589243e4878a709a0f15ec68352fd9456440451a52e784be0984150822c8477085c11d51e38a6a383a74dc92f09ae24da717c07700f20c62683c5e323c5340e03d92e699ef33dc74d8d07046e38e267bccf7046208e46814cf799ee08cc71752fb8a26157a054c09f01520ab297cc2e3021e0bd2114c27904514bde24d862ea5eb43f421452ef81624bba979c21705f94bc614982129f4b02b47d252ef814a0ab2976d0fd085d4bae4e482f0a5d305f407281169a9300746a452e78712008a969d2d31506134454652d3899a4b4a8f1c0130042478a972c2a704c135be2348d6ea5c70a9c12c837925c30a0c11652dfa5a2265296ec5cd04354b661ca8426a33f03a48cf490f921e135c96c52db88f20fca96cca5514ae133452e495f92be25e42418966a5af00a402c52d585ea433e08782ee8e8717343a14c7798ee316c8678e20a5a7135c53f52d193ee085c52841d5805608240ea52cf934e13344d149bf85724b3a4d6c9ad138e132c4df52cd815e0fca63bd2cd18ed4b3e15d8022a50b0a240ff4b21964223d426d8ad09643135426688f695d31454241855e91fb2ba447e928516414b36106820718cd49a624f82bb0c5d499631682e294e349a45384ab1a4ca2a9c55884cb1575499693284d1099a2a8263bce6d219e31da965c2c107153f760268fdca59301140814fcd81c23f32963c49d07314b160bd8d7aa587039c3174b3392f207c459952c1894210a266bc4d311a910867968cd708423cd295fc8cb09ba283247dd2bf09a2135447d52bf95ae137448652bd8746483a95dc4910a1a49e295ccd1b09914ade2b88e00a56b15c42e752b386961c1a958c34b19e541e61cd9078a55b0e9c95652af8a7a1f9a947c33f19e547ee8fd8988a4f349e43eb423da2824a3c11e52ad87462b32952c3a725494aae1a692a98bfa19ba953c5410ce54a961d18ac2a49b0d3492683128edf173c3b784f0a49319442879248a23f18bc2bec57d223d4a8e1d984bc8da71d5436952038ae2175c90152a193f62fe44fc529f808e421a94ec5e508b527362ef85d7139946ae0648488a33346ac94949bd8bbe175c4de458ba332162a94dc3a707462b127e9cfd30f15) (ReplayFast.packedGroup 6 0x4fb42158089020a452c5ba815517194fb627e93ed17194f9e31c93e6a7db18f40aa8b7527d300f408253e5845e0a9c15093e1005a0e6c084865f0c7a179c22d93e516d62d6c202823f27c6204c02c86970eaa1f6c5b793e908fa4fac5b4842709fa2d5c0aa8cdb16a94fae2199330a7d32dc42329277091210cc5b453e5821218ec31c82a7045e4f941fa840507f617143028bbb182630242cc823f17ba09c43a1cf050e8630329f2c02d0c724f945dd80ed0d3a3f4402c93e7823246729f2c02d0c7a4f8c02c868f02b61a6c66d80ed17054f8e31e811902363e6c9ec53e1805a18e45cc8ba31ff210145ac80ed0d3a3f4402c93df82320bd45cd4743870610ec3a153dd8c76198415485e71c06414403a88708213037408453db8a9e22ec5f84109854e18e408482f527b62fca084d3db054e04248a8c63922a14f6e15383e102164f6631c82f516f522ee06188baa7af0f845bd4b438c720bbc5a153d59ff612225d0c43702b62e829e9c63b0cc218f412f881324114f4631c82f51685204e010801510253f160208fc4a79f197c31d863d0792011c22b8389079d4f3622d8b6517fe3c143d9843718014f2e31e81190202069c17a8b9b02362dea2fac2710be9253e7a1817f062522e60cd8568916f22dc0c7818d129d22de45c8193116d4f26075814ca78f12a41fc88f4a78b17744d053c381a64f0601d8064a6ab034c03444f5888a13d49aa52498bb249229dfc1931f0d11662f484589a7f124407a84ac999b085c03d807500f201dc03f8cff199a10640a1886890cf219c69f48938a1e142c43f8ce31111116629483c108b12196329865510c922469df88930a1622429dfc50f0a2a228a8e4c63323914ef61de83d8a77708dc1198d52a3b70c74717508f868633ca6e5c635211d36660a18dca9a7b145c8ed486190c234aa66eccdd1b32056469e53b99f924c8269ac2b71c5d337e0ac8cde987730ec69a53b780f201dc1a59214a76b1cec9b453b180f201dc9d853b380f201dc18f8316a7630c7418b53af8936141a9d5c021003e0b029cfc5e722dd495e32885d90a3a1e1a546c5170a362a32557c517155d2ace28b85111565052e18f814b0446498a0a5c0230296495a8b4c5eb078e45a29cec25f271f033c046538d862218ba8fdc5450cd9478628b878697c70e9c76c470d8e1a28ca59dc3ff176d1c361d38a268a77131c1f48d44894f030c0608be287c3129c29d812f025a1c3429d84a7025e04b45a1802902322fc406180590d1a1a4c7d5876716760e6c25484df0aa22fd41f0918b898e10521f0c63b0c721714263859907c22fb259dc4a70a7604bc0968b43023200a45f880c300b21a5c3aa868d1f564eac5f58b3b27324e3a59dcbf10c4a2fb42648461273a4c842448bef086249da3cfd3b114591c365a1840917e1129e32f856b0a76043c3cf84a70e1a462c29d80ef167618e409d82ef0f3e129c386862509924cb46b9c66b22c11c3631d86390e1a13345c5ca4b127e073c4ca470d8c7618c649b8a3f039e2632253c79f095214ec59d81190c7618e431e810f094e077c59e8b99176a00a405f870d229e0fd42068059176e2eec34686970aae11847d58755148a28fc1f191c31729129e386853b01de2cec9c4863902760bbc3cf863d0c4a453c8c584a70992151451a918d17164cb431284c90c7618f42a5833f068e27bc0438083028610541e88d731719129e25384cd273e18e431891b914a1462e29d80ef167618e431e914f2316276c52286410c7628fc1ea938902760bbc3308937021a0fa41f5829f14820de40f8856f064a168432782c8a317131c608479f8a761e7c31e810f13ad1e7e29d80ef167604ec386879f23c218e431e862505860bbc9c48a33021a132432086490f8a1c048fd866106f218f431d8a2d1266152c337829f2762462a8fdc63d0c7228cc3208325059a0ac419f89eaa31718ec23e829f03be2eec2ab8b988f3f1c3431e84c7182228aa327c64f0f3d2cee29d8b3b0952462c209813117d5462e32f856b271d2cee29d8b3b0e1a478429d855702622fc259dc13117351c3632f856a8a77197c9d7938d09aa136c29d856b23c114ee9d7938d09aa136c386863b0cc218f432e8b3b0e6a404c068918b23c242140bb853b034e02c48fd829f04c147ee31e91faa763073c4c451e18c7a28aa8c5c0d100d24ec49d94b3ba75e047c5a1938d09aa136c32f863d23c205dc31c82f50c7a28ac29a8a2923164bac59d814313d54ece030901300762ed29d8c73520262d6c2088bbb221a2eda9c6c0f527194ebe31c863d119645349d588cea75b197c2b1502fa05e4c829d5c65f212514ee32f853b01654ea6203840918054e9e043826098232e946088ba2a74b3eac39453a388c23c6e78d93209823154c2ab8c10a743111c1e8539f8c7618e4525539da6420dfc1c483dd08c230329cdc56f06594e662068beaa72f030c982538b80364e2a9cac30909fd483e2eb920ea72737bc37b4deb8c8237aa9c8c54b0fe14e3e31c863d229d268e2c389a29f8b18ec31e8fc48a7714ec2b1538d8c7218f4519470d8c7a1c329c4c6270cc24e229c5c65f0c7618f432e800f00f6115c1e853899c5e05029c3c3c9168d4e160d0856aa63700cc98d476f8bb21064287876ea423190c908538382f6471a9c0c31109f6492a9bfc287215d)) (q (ReplayFast.packedGroup 6 0xfdc1fd8ca68d33194434c48fd91fa2c86590926d09ba135c4844b5d8aae15446f24b1d89aa136c58e4b3b999e342254ad22312e5253e26081c28b5f16bc99c489d8ade1682409c31f129d1d0e23188ba8dbb133450046d5917a03d44c446998ca6195454a44259fe2361a150c2a11b1e10ec66042a1887e10cc65f424d818641fc9f5421ba7ae2fca084c21b054e04249e8810f1685086e15482a71ffa086c0988b7b054e0aa47fe821b0262109210dc63905ea1a620a4c4610aae0ff42464109854e18e496a82a9054e042434f81190212052403a824d00560aa415082a720da05dc5f9845d27b606b2084c149021218f4153821b250e1a669ec842587c22fca10dcb9b017e09340a4824317ae06d402481190c0a2fc45fb846504361a349b0930507ea0ffc2128bea843709c4038822f1fb61cfc10d816702da17349ee8bf508ea2fba212cfc517d90526153814916c610945aa83e116d910960958b8c82931a640618425049a00ac36a80590d1e1a6c084822f113a03b421884370e860a9c15486d5084a08bc36e86990186093401580590d1e1a6c076889d0212204c09586d5084a08bc34c80c3113a10dc218824d00560164347869b01da042432f863d0c4a2dfc0a48b80902710c432f863d0c4a056c6928ba102922e7a3a1c65f0c7a18945f58bef02930e240a446dd8c7218f417a810127b2056c0ac8b9b22ca2e3a36ac2a9054e04645c6863902320bd431e93cb02024f640ad817717351a6631c82a70d32046417a8bf08d331094084863d045e1b540828015008a2dac05b889d08621a6236acb8316d6056c5d18d2517e11096126863b0c7208bc1fa86050b8a16642128c130daa2f3c2d68c090802303a36ac209217e1b7436a81d2884b18e431d83f50b8a181412682a7018610241ff84250e86204c08c82f517e5204e31c863b0b8a40845e885ad18151d0e204840507ea18ec31e822f0d1e1a6c3d9843107923012212c599171a2dc45b381190b5a2d7410490211f3e42fa126c63b0c72179c12684250e86204c1fa84050c0a2f2c2e248138e86030c1268425047e204c31d881916760a841538bb5171a04645b48bb916ca4c1434b875509121174231902716dd2ee61268425047e204c3a18bb5054e2e345b48119018618ec31e804703c606e45ae860516e2119480e848916ce1d3c2cd8fc91fa243143da4b698c7618f42188b69176f011c1e84b69886204640618b6508664c145b4868d0c0a3eac5b88f0508ca2e4c5b34bb58e860934212823f102618ec40c8b3b0212197c31e862505520a842f3822f176e116c5da8437087e05246004bb581862ed25dbc0c30c7618f402383d108622ed63d986a10eaa32942444743849a109411f8813021218ec31e82a70bce08bc5da874327a6011c1fa83d108622dac5abc0b711391d0e5ab8425047e093432f863b0c72179c1fa85c50c0a16645e58b6b17ba116c60983fb04e21d0c6044b57849a2dac1538109084a2ed411780b716ae22725dac6390c7a046417a8f9b27b2047c5f94b57849a2d5c5b54b8d8c720bd45b14b5788620934212823f1026042434cc699181a10ec60146998cbe18f43128149885249dc21680af029205342804425977609345ad80270d3202dc1538b590232016434b8755045e22742188b3b0c7618f41548437087e2ee45da838916ae0f445db804508c22dd424681590a9e10945c64b598c7246725abc40d0d3209345ad80b70c7618f411783c90c0a10c45e087b308ca4f5234cc24d16b602dc03685e70cc2097c024865f0c7618e431e82a9045e0fd42e2860517762f0420283ff08ca2ed45db83c90b5a10c422b8ba90f6611cc13a869920a2059c39f424d849a2d645ff8b5707ea10147e28bb496af2ffc5ac8b57049a090c603808900822ed43028bab17823c142328bb91ff30e0c5ec4c0797fe2d645ab824d04862eac0388b3b0092197c31d863d05520a842f3808d0862181480e8bc108a2119413884730d46059c6bd4bff8c0a2d641268bb707fe11845ab824317560aa45e08bff180e2ee42e6838519f610c45cc8488980f010431d863d27412ffe126824317562f045ac8bb707fe11845ab807516760a845da838117b22ee43368475204d2f6621993eb0b9a2e663a6874108392d661268bba96af09340618bba96770a841538b3b017e02dc5cc8ff916b12cee31d86390bce4f845ab83f50c0a17145ec824d176a2eec7e28b3a97b32f2c5dd840917792f2e1fa865f045e08fc9e78c0308b62f6460383ff04e22ffc9e685ad1e0a1a645e58c011fb606dc96e4b57a7c2042431d863d05420a9c1178b571776300c5d18ff9047e011c9f18b6b1026438c44e4b57a7c2042431e93e527da2d5c5cf8b6502b6336c5bf4b57847e204c31d86390c7a0a9c117804707a210c45ab8b5927be22725abc63b008e18f411f881307a210c408482a7045e4f8c66d889d16aa00a402c86970eaa4fbc0aa8b56a7df1f6c2448b6f08ba06049ee53ed8c7a2e645da8b5b02b62dd49f3c04502094f969f0863b0c7a09345da804127ca4e861c493a0a7cb4f841268bb500820a9c5cc93e7021218f45dc93e500b200a40828b74a7cb117c34b8755225a2ef29f0c2a1054e08bc01693e127ca09345dd840527ce01647e886970e9e4fb49f58bb8a7db09345dd81090c7a1d543ed8bbf08ea) (ReplayFast.packedGroup 6 0x32cc0068e03044d0036658826d1966098c00e822d04ea331c23b8cbf08f632f41c2847d198a33041368cb304ce32d41398cb9012e025406c801f0022005c17b9253061e0c1465584e921561ae435f8745223a32ec7a98caf0366003401586ef182d413623b904ca79f05cc33d82d9197143c623990f124bd4f368148ca6a1e343c460b4bb982e205cc6558cb921e204645dc50f1805a1d0e2a88742929f01242a884630d561cfc3a587df21e210c478b84e50d510fa65aa894f198a330c2a88cc7038232cc010801307d20fcc99283f519762e647a6849b03852e662328cbf054243c42e6838317310fa66638cb3014a11cc1f48cbf0b9a4f2c0328c16a797154420486f715cd4e860b68f18a6ff1194660535388ca09dc7e55307809632cc038868d0e7e32dc5b8ccb902d62dc296ec20b262549b63a787daa473121c218852f1e2d43c63558cbf0542117c243452f89ca14ba871ccb1036632f485e86e30e7611bc2cd8b9f07c51a9e05f812100b10b861ff846f0d4e05cc65c82e10b32438a170c3ff08de0b84871c6ab1986154491c42e18b3632c4170913e8d4f0ffc355846f009a09c4038873f0d1a43c4353859b19622584657802b21c6016a353c07104e211bc02686ab0d4d43c602686ab0d5a1cec878417d84e24b72088c17d182e04441fa8cc10142330c9e08403197505f60888cc10812330a088c11124d9059e3aa87da82233304355817d02ee32b40888cb10096059c13981851e323312355c0c3018e1aaa936c1831971497e6938cba97270fdc5c952398e620f8a0bec06f02fa32aa911c22d0d0710bc17b86829f2f031406086ab995a333c60b41118222305c61b8f968223488c0888177195a02fc0248185198a060c65c86ab02ce015c7e88c37268632cc7cf84631981044605680a716aa00ac0168caf197606e40fe82df02223cc248fccb3195e32d412b8231123d3e5e05080ad03fa004c08680608d57028405686ab186e07f40098b6996d20182355c0ad182e1aac82f8f968d57305c02481670b3216ac2d68cc7197a11bc0c1817d02ee32e46558cad04ee01bc05f86aaa447330c090817719594676061902aa1e3166481650e384f625847cbc2031f2e32ba860c0d520d9349622f838308393426230874f1f924302667cd09197a349466390e31986333c809c4611981333e06886771976333c6588d25198e3c9c86087391f3a416409682c3202643c46574d09882234228b2c39107e543c60d981f7040e438e3028cb49a13034468450c585f2051a85fc2e119710a66132823105314236660846108c62f0465e4fc796aa11842318cbd129e331214bc26504620a5c7e39002969705c40b68cab195a2d2c738ce71182d3c662318f1896df00e4657820716de32d25b6c41116d93bce20885ad1de60fca83fc00f00f6027c65f8065198210447b08cbca0c3034c059502182d609a439f4fc599560bdc0a64f9f80e209bc7e54f97841232dc16d8cb09e630e2c7984f61994a031c9dc874f0292330a7a3c605198d3c9e131826504ce09ac6598cb126a6331a771c2070366099c230804d019211f423b8cc5197e01cc7718cad02da3bc67e58fc9194a4c82771c07308c2013465293210e723f247ce8fcb03ee05c41618b4b195539c66528cb501920834015805b0d1a3eac7388cb1179e3b8a738cca5196a0324106802b00b61a5437f868d1f5639c42cc8e9f1dc7331c23b9321197d3a7e65a820d019209ac4b58299046232ca738d031197e11dc6098cc69c670d9c65b4de588ca331a667cd25198e0a242d581ff0026333a692c5ef1a49363e0bc8c9a9a4b330409681771a4a32d464d8d8786e632da5b5d04520a232c45b58cb29a4b331c23780d1025a442465d8381194a0f747e4874f02ee0324246854f03513486061805a9a1301a409c8cb6999f3c9c65b4ca781921232652c3fd1985311e118908c8f5b2e8465881b90f5a3f246098599040230de16d8cb698270ffc23783e2981b3e3c65746f384e21bca1cad25f072a126c2174c07870a0e0c65e8cbb1807103c9e04c0180e243c25ffc20717ef32bc6608ba18b3611bc0648bcf182e32dc8308cc3195a05241fe8ba10e9d2f762cd846f1f923f541ef800b21792f3e064827504162f2e1ff81f8848b099c02587e10cf23c3c0d881b7195e08bc65982451de23a7c18592389783131c6624bb9a23232da5dac169263e32aa5d1c67b196d2e867e483e2973f330c1fe8cc0971b32dc5c0c13116ff305c3e9c401198519ee33d8cad01e204bc0728cab02de3d1c65c467b82d205b40b58cab198a32e42618b550cf64dfc658467b898e38cc6598cbd25d204c460b8cc30802046433d866b198d19ee0289055000a30da028c46f0b3606dc038827500962d5498383df0416082439987391f921cec65a8caf1f3a1a5c3e982c300a23f2c5bf8119025e311c02c8cad197600940b4816d02d632ac6628cb900ee03942618f371ec20e2c0114051817e0144656867b01b203c25bfd2e9195605a45b8cd2519592dae5b783f50dde32ec2088cbd1a42166c1c08e7116d52dbe0698b6d96d201a25b5c6ef1976034c03882750096166c3e9846f07020b0c82c8cad196e3e5c0988cb900d20fd41ef93b519812da60988cb687cb166c1c0846f07c92d9e206911a96cb37bc3044b6396c632641ff8ee296c7))) (q (q (ReplayFast.packedGroup 6 0x12477a9115196632bc038826f00563eda04ac16d2085024e1698cb6801b33042318cc48007000c02d400984164b74001c00303ed001e00680d9003e0394655806f000e00240498cc704fe0a2c1428289196a32e46598cb11f2e0be40258095197a131c662904d197e42ac2348fa8812b001c0498cc7051232c41428cb3036e0044051827f196a02540728cab051632e417c80e70636002407480d9003a2d5448f8097028e1af43788219045e385c0f04097800e024c6638289196209fc65a800d00963e5c00480e5195601bc04b90132015025e27280070126331c13f828b01ce0394142831b195632e465982f90022028c65a82891962025448f8cb7036e00347d98c170162007c00e8fbf0e56086410f822f03c210bc2c18595197e32ec1c2841907f600b41d5409584162da460b4093800e024c65a827b1962012c00480e5195601bc006809526fe2dfc805409581ca32ac0038093196a09f465c827919660be413d8cb1036e0024058800d01b2007c7df86b7043e051c2e684e5085e32fa049c093196232dc07380e9003a0b6c04b82008127001c05180110126082c5ff8c1720ba32f2049cf970012001c05880e5195601bc006801f012633142388095182e07e465e81fd0b3210441f941fd999e32b40258f971e8a1bfc6008cb305061f6465c41f99f2e166c33c8bf6812b002402580e5195601bc0068fcb1f923d147ce8095197a166c86490bc812b00240728cab00de003400380b101d2039c00f8b55012a0fd42d24095a09e40ac2cc802d24bd024e9bf804b1f2e002400380e5195601bc0068f450dfe3e740498cb9012a305c66787d919590256004804b01ca32ac037800d1f96131c65e87d317b9024e1418cb3036e42f435c4009800e02c405180e51956003400b809302e205a40b78cc5195a32e42e08ccf206a0a1c6638c17196a32c410584c7197a1f4c0fc400781ca32ac0038cbd001205c45e04009802e04440fe80b3001232b416782c5198e430465a846507ca02d41298cb9012a32c40728cab00de107c1224009858a331c9bf80e5195605a420f8009197e0f9400b811103fa02cc05a80951962012c037800d01b2007c00e90631f6a30049118cb2883f001c65e81fd01ca32ac037800d003e16641f984c707ea349c2088cc3198a32ec660894f182d001e1628cc707ca005c08881fd016602d404a8cb101ca32ac037800d0b3611bc2738cad02d2001c8654009858a331c1f28017022207f405980b5012a32c40728cab001a11ac20f8cbd0b36139c65681690011139e05a8ccf059e32940fc8c16883f0b14663846b002e04440fe80b3016a0254658804b01ca32ac037800d098e33140b8841e80132e7c004441f89d2418c3bc853287cb005c08881fd016602d41298cb9012a32c402580e5195601bc07480e7001a007c5aa83e5197a16941fa840d082232ec6608c17198600b41058cb5206a32b40b486a7129e1a34662873f0cd637921f2c017022207f405980b504a632e404a8cb100960394655806f001a036400f82c5198e166c5ff846f196a418481a8c17195a33040b48cb720c61a048078fb50d0632fa162c01f01ca03a40fe8017022202cc04a8cb11ea602d41298cb9009632ac037800d0cd633140b890630ef20b149a78cbe87bf0b6465b42c582e213a429941fd84a632e404a8cb100960394655806f01ce0034052845d16fe07f416283e5197a107c663847d08ee0f7c660441f97fe32d465b900f06ce3d0c15643e5858a02546588b7f03fa32cc0db845d014a094c65c804b01ca32ac037800d01b211e4239847b198a32fc663817109d2173435686bb0e8a0bdc20f8c07182e082c65b900f19690b165bf81fd1966039465580e9058a32f423c847308f633142838cbf198e13a42e6896e858b330404a8cb116fe07f4659845d00960394655806f001a0b14663847d08ee0f7e6628cbf02e23bc2162c1b708ba0394655800d217a166c3718c010e7605c41628cc5070a0c1623a8cbe83fb094c65c81fd196e0b1e16c867a83fb07f423a801d061208b2162c45d194a0f7a0fec0e5195601bc006845d012a32c402590631f6a07f46638fcb1f92036400e8cbf045a0bdc8558cc508f232f42cd8385173e0f7a0fec0d9003a11f423b8cc5197e07f4855425381ca32ac07380d9003a0c941f2906f1f6a094c23e84770d7e3312129d06f1f6a0394655816f064a039c06c801f003a4f4c1298cbf060a3cd465984e52189094e00f83e516fe0394655806f001a05bc04a8cb10096039c0748f531e8a1bc483787191f6a0c9406c801d16a62d541828cb3036e0be467482190c5e094c0a382c7058a15b42ed84e6a7a70394655801f01ce03a48378fb5064a036400e8cc5269e1afe65f90ab05f21afa9a7c42f0852148c2804f539ea63314234904d197d41be5bf80e5195605bc04a8cb1009601bc006908d20c53d4e66084610d710f961f28b7f8d56330235fc30519650f9666380e5195605bc04a8cb1009601bc006937f20c63f2c3bc8fc902161afc65e83e520aa32ec1fa91e516fd1afe0728cab02de131c6628cc32082330235cc4c719790c1611690c3044d025661b809483fb0bdc116409796aa4d3a04ac01d03f900360068263003a07f40068095198e09dc85f4095801a098c00e906e801b098c00b801d022232c4133826d196a) (ReplayFast.packedGroup 6 0x16ac663826b01b205141068caf196e0b6c7c741459f2e0b1460b82a3004a0014016802b0f6a32ec65787390b2a06e437f902303c103661628c170d1a3eac609409b812632f4028828d058a305c088905f195e00ac10682a30d2a1bfc74f81ff052e420a049c5ad04a616b4088847b2105014665a8051012632c42d682448127330465a8111028a024c232845f198e32fc13f9296812732d40498cb304da330435582c5182e012404d80710d5a1df402884c719864104662409b828a024c65981b7196e32d406c811101362dc413e836701661814156807b198e08bc65f85cd0de505160498cb304da0b1460b8cb719821aac65a805101b2012422e847908e611ec6628cbf198e4f3c2e6807110e5024e1628c17012632dc1048caf19821aac65a8051009204448288241225211e4239847b06e60d9c65d8cc5197e331c6568cb9080a01cc13a816b1e31024e66086ab196a014406c8111196e0514828809308ba11e4239847b195e331465f8cc7036601cc13a93cf0fc1051665b8cc10d5632d402880d9058a305c0248111196601c41368fbb1faa3e740fc81450166117423c8f45279e33120a2ccb300f6201c0a28cbe83f332cc03886ab058a305c024827f04fa331c65c8b7126a505162d48cc70b9a2022049ccc1196a01441628c17022241448948473197632fc0168405049901460498cbd01b20b1460b811119821aac1ff846100a232fc8188fc90e9e05146598079208a32c43028489198e3fc413a841f225208246574145997a03641628c171982014465f90310e723e743558145196209b40fd868102fb0b0c5d1414582fa085465e80d9058a305c6608051197e40c439987410126044413d8d3103f241147778cc700ee09c42e687d519561a040a2886882fb014465f8cbd058a305c66083ff012604440be8cb104f6420c0fc90450b724d8c663417d81b20b1460b90310e663efc0db826d0d02181465b8cc716e205f413e901680a3024c088807b208a32c465e8f67058a305c3028cc7198209d420f8209195e181c5aa824119660b8466280510cd2092c0ef8f8d0b2a116c93b4051858a305c13a841f041232bc1208cb305c2331465b83ff09ea32ec1c08050848309e486b4093997a03645aa845d0482198c33382d307f618146638cc1060a32c4889833708e232fc1ca80930c5d11c61628c1707fe1aac08890311f921d3c246854f198606b40a48cac860b08bc22e82c5182e09d420f8209195e08fc65982e1036e0c1220fc2c5182e1aac5e543fb854e0b4a19bd3431fda097a169c0d90c0a331c1628c1719820ffc35592ef08ba01240038111066e32c41698caf196e0dcc1b38cad19720b6c0b59343207e32cc9b08fd11f3d0cde1628c1707fe117413a8cb706e60d9c6568cb902d61a0465f8475198a1f6c81c875285a740944b04241997a2d5412092ef0c0e0b4a120c607045e036422e82c5182e2d543028cc7198219a4120824b196632bc0da82e1060b1bcc66285cd06090b4e6ea8cb685470ffc69040d9998203643028cc705a632c42cd8cbd0b320a8c7688cbf08d60b1460b81110d560cdc13c9051055a11e411f8cc5195e08240158cc307b710242a883db1a410cde3558605198e0b4c658859b197a16641518ed1197e0b1460b8cb30b9a0cd465d838725b633149e58cc2866b11ac2028ff885470b4c6588605198e09d40888cc1066e41442638cb3198a01c41f440d985a632c42cc82c5182e044430282a3054e331c66082750b3632f419a83f5081a330c65d802d066e41440598cb301b201ec5cc836b0aae32b219bc47908e6331465f807307d10cd6355811126fe0d5c1628c1700920cd47688479197e33140398e33197205cc83186ad0e321c6c19b85f505ee08a465940d9858a305c1fa8cc119861aac23293070d4e03621f4c40d1976330c1fa82c5182e2ee44a743e58db21a5219ac0b300360fca169c59904890b166608ccf195a0b140b68cc5098e32f47b08bb5197d0b166678cad02220b1465a80d320fe0cd41f282d3198e331423a8b6a866b333c6568cbf1ec20cd465e42d38a5a0b1465a86ef1976333c16983e9082245241c78cc30ad23bcc201895b16de32c21f4c463058a32d43778cbb05a61aac65e83f707021cc41ee43e588ee09fc8304335858a32d40698b6c858b001c0888b55058a32f465b84110262416c08b8067014a131416a80150b490b161628cbb0076104c65b813100cd0b4e6678cad0aae330a162c38107ee118479386ab196e01346678cad000e044409881171fc20b0c65c83dd0e6e3f2438c8fcb066a01bc7e24003997a32c40018caf058a438c663400384ce0134355845d1742331c23b847d197e33140398385194a19fc003811102da32b46678c1726421ce439d8f9d0d2e017481b8002858b0a347718e70852f0a346638477197e11f46628ca5070a01cc02686ab08ba06e40e08caf1966099433f8b4b02e642fa129c3e920d1091661b913e812f028c82f8caf0d2a1bfc3468fdb000e091465c82db0f5e025c0b58cac812f02d40518097040a3bd47e38cb3059e324465642458146417c65780b502220b5c1028ef503620a5c659421f805602d4353805b195a083406a8cb48433082c1338f97000e04447e88fd500ba40dc00441fd9f2e12320fcc2890b56420a074c38716cd03666c38cac812f)) (q (ReplayFast.packedGroup 6 0x47ec07492248d7b0a1c10246bb82864d221bbc3770ce10e362498e93096e01141e6838d070e13240c28251200d1ae619f8377238d1aae19293488d2b15148e34683863a448a340c65505621ee233fc1df03c6179c808467b83de16047b190a48cf3175c95e4617868e4dec6f745ab8b564ce22ffc5ff0cd90dde1bb8375247a19ba0fec47503f913fe0a68151030213fa2facc97086e32522d4c5a912ca25642d4839f12b916a64ab89588b0b28bc07a88d28a63033404744f588b6148c217845289cf1a94338447f9e2e1052238c12b0dd24dec08b446f818a0d6417c8efe887310cc21c86f888bb11a47d1435582f206b40518354883f1efc30b858487f74c3c327921087d3174438782fc87c70c842f3937487bf3adc45043959cd23e1a19cc0df02ea053a19ac0cd060b00f404642e1899a36da16fc2df05c231341048de685c308341038c4a85bf377c624820b1bb90b4e01c8066859f19546db42c7830e1c1a162c39708590ab629492948533179478142978bae214a140ca37126a262c8a08a3884f30cfc3b6427581ca2722136c327031a37aa129c6171e15093651a81f783ee1bda122c18d21390906309860f0a36394a0fbc5f903ed087e2f6825704c2199c18f919508ad086622d845703fb0e2421741fb834215a20fbc63f164e07dc59641f9814a33cc1a9853d1cb615a408781a683ef18fc3208a730a7a396c55a91c1152633cc1a9828b064a4c0458d88a50c2a184c31985fb2726146c3f489c1055207dc56f84d10c9a1f1c3e8870b0eb21c9417f918f095907de2f385630b7e15a43338b2b1af64ca48dc41ef803e445a0f6c0f5145107863328374836f0a9c1ba41b396c6101464f417da4b24e1405941118926469204dc3b921f5025e31b92ba8127118c0b9873e804b0a2c819400d81be053a005c0c71ba1001e47e8d7e8007000c1628c170016035465680070242330a003c0251962003484680070006002c06a8cad016a0b1460b8049196e0b6465c816b04e61cfc0388cb3004a32c41628c17012608246578003001603546568cc1016a44a465d93050c0a1a5c663875526fe44b46614093804a32c400682c3000e1c54001800b01aa32b404982f707be32e40b582730671024e0128cb1000e3ec400682c31eba32cc3ba8003001603546568cc1016a0b1460b9019195e11fc895908d013209d465c8cc70cd63314028c5550a61009661b800d804a003465840258006002c06a8cad004a32f42638cc502da33042318cc30aae0b1460b8409225e001c05a804900a2025c1f5895b14ae221c049409792ea29dc422809383da1cfa028c003001603546568cc1004a32f46618557098e44bc6628007016a0b1460b80490b3243c465f809503de07d44a24025800e3eac0058cc1058a305c1ff90551e8d00360038fab0006002c66080a3058a305c5aa82450b3242bc2628cbd211a40b2003ccc300060b1460b800b001a32c434680d5195a330405a809f000e2d542048121043e4c146578cbb1fda06e416f8f30801b1d8c3468003001603546568cc1016a0b1460b800d041232bc65b8cc3081204842ab86a7260a137c0128cbb094a44a42ca8cb3203a09b465e84611fba0b1c5b8400d8006002c06a8cad198202d41628c1719861024090805c8017330c1628c1700161024660400b801632f42638cc519860b1460b8cb5001a32c400180b504321d3c66084630aa21232005c0510d1a3eac5cf8cb5001a32c413382c5182e000c1058fb1000e330406b846107ba002c0fb82c301e232da028c2c5182e32d40068cb10416000c05a80070222014408b8119171a0172028c2c5182e32d40068cb10416000c05a809f000e2d541618051198a130c6618401043e016c02e8caf005a026c79b8f311975014613382c5182e082c001846d00a205b465682cf194a0a8c00480051b7a1b8a028c003016a0b1460b804919820ffc028400d800e04440068c37022d01467f180010545003600180a316aa043c0068cbd098a42ba006c10f023232d400180b501460b1460b800d0d1a4d34606400d821e046465a8003016a028c1628c171f5632dc5c08f8f195e08349a680970b320f8c23785ab198d000e660800d000632f40498cb100a20b1460b84c719863314204855104321d3c0fe4145805a1014690409b800e044408c811705aa32da006c003197a131c006400399820f54028809319620b1460b820b02222f3c0018cc7013632cc03c8c7c81b313dc0a740b180923f8a04dc093196206dc0388461058a305c1ff805104ce082c7cb80491fc611841628c1707fe01440498cb104ce082c04d81f70dc63ec434692dd000a36f204dc0511f2e05f2049c0511f2e0b1460b809304c60a241408cc719663304232809b197a0ffc0d98caf0f5a02c42cc85f681630b1460b80511f2e024c1408cb31982026c65e83ff03660514657409b81363304049828119660a2466380b100a23e5c1628c17264a16b465d8ed1066a32fa04dc0930512331c0288cc1050232cc03882631f2e0b1460b83f5036632bc04d80d903f232f206cc0d90b32051661b913481b303640a2409b80a2024c13182811966330403881f9197a026c0f041f987d22f020f0c2c507aa10520d9c02b041a016c34a86ff0531026e1628c17041a32bc0dc8f4e8127330402882c5182e024c65e809b0b32) (q (ReplayFast.packedGroup 6 0x17742ec8053087a10d46808d17185233f467a827303a9290e4ee89f1064e280a282c54b1f7113fe27f8504947703e407d8022946349547b54a258a1a34fa238c0dd08e10e5e1cb904c8293031c0a4423b8bb608ea50bc07126ed281e28f933693eb11948d549e188ce306a4e0c4331a4926d62308b9283ef153c0fb49938a524a8a4bac1291e91258605b934a92b30a9c85b493d82523fba48fc02726d51f862f387e091df149c84b48d58a423852443c49326d921ce03a938a909b0d34926484b8bce4b8a424c5e725cd144e28989b48fd3177477044558bae45ea0e0c1c108a916362ee858c8fc30c8497247bd8a4e15aa3d6c5d723311d1618e924e8aef15e42bb457f857215fa38ec1df03c606ec9b846f1819a33ea35dc6331479186e021871c81b3060406f80d88c330a146e241b383662d8c20083fd07f2325a0d9c1b30c32101c2018c9c8c333b6c2048c92836706cc76e4589a1ca3b0a143c287040510e60c7819311dd102e28a83a7099a389a1ebc633099a12443ee87f90ee210e4276413f88160c941eb81d114a21eb4521813f140e37ac84f91f513c1156630f82fe88170f5c0e88a510c661eb452187070ce2293429685450c7e497451d850b0ed6285c72f84cd14622fe47f98a250bba1d12170c5131d960b821ebc13f140e1eb40c98a42856b151429091331e0a3852159c38d038907463d68a4303a22894159848305690ace15982b58b86285a159c40b03a228941598a31056a1eb452185150fd10ad61cf87ad1486145409f8a070c3212ac3ac878121e90ace3d68a4303a2289428a85c3038a285c2de87e9071a148492e42958a8a44c488c867083a31f8409f87ad03a206ac49e85c3142e23542f2813f140e1eb452181930816015462c80692146019c01d80a5002a13d20e8c635027e281c3d68a430326145c20586391092212c2e192911e46285c2db89e1149a24f432181f10ade186c51883a30d76123c24d920d24ba1d743b087590f7a1e443ce87250f020acc15a8589242216841b0835d0ab207441eb8291052a0cbc7d346bba64e04bc6f6461b8926339c99381351bd9102e3d68a430816497451d850b0b8616f42db8f23142e292452684cb14621f64512852917b5102e2e187ad1486285c26c84cb11aa28c4764812b038907d6321930e83e71f94707413f827e29242d98a4d03e616f48a18a5113c224f431f86490f8a1c043378325067e4c3c4fa41f38bf617bc426813f1492185c8fc893d027e29242d98a4d0b7e285c4ac87ad14863e243e787850f8a1c0431f81f511aa3de42968e5b238e07cc33841f5855604fc52485b3149a16fc50b89590f5a290c7c487c50e021f343ce87c70e1218fc0cf81f505ca278490881f10c36187416583250ce20de42968545063a28ec4fa81430f6107d6426813f149216cc526868303320dec0f9c9f513c20c94987413f910e1eb45218635027e256450b85c314a213345188bf9144a17740f987870f8e07d42fc91cb149907d644386350f5a290c09f8959142e170c52884cd14622fe451285dd03e61f5c7e7866f228647ec192833f13c228ec35d89f4827f102c528888703e604fc4c992130f8e3e2452685f92286192c4f0413fa72221340fa854d1ece0c8409f81891ae60de20fac1f32722102c5288887109a396c3f391c70ce235144f08a4d13ea0c943208f8912c20ac46db87c7132617743858a2505fa085478e41f3a4ba1a548a9413f8816294443989e10c821eb45218887045e04fc336852d1cbd04fe2058a5110e6278432093910f5a290c4438849109a17bc2fc8617149a02d42b78f890f8e1f343e7870b0f3a1e142cf859d0ab607d40f9846d0a5a471c33889f5064a4d24158813f0de20bf2439c7ad1486102c52888871cb6450c29685f90ab629343c187c91f11102e769893d0b6e29342b78873110e1eb452188d5031e170c50b805508162894919891f146121ce2db8a4d22a6221c2e18a1710e61f64512487393ea454c4e08a3112ea21ca4e0c93d0c6a221c15683211326177c79c914092eb1eb4521818f0bca170c50b893d110e1da41d180f5147612c4291875d235a1e448a089928817120c205496f8bf2450a4b0c5df1b6d25762a387f092b7179c153867f25c9102e70083a1081525663d68a4309ae13644398a5092af145c3df494f81f60efc25d491f874603d435a48a5a282482c80048a1a56a4842443c7ad0a2e290a439ced311a921a68c6924090a714440a1927890130fac8d748078c7639ba3d7ccf3004a1bda3d6c84d0a7a1eb450b87b5144a1ebc52887f10ce24bfc33685bd0ac615a4292851f02f2009451883c924c235ec0d08cd71a391fa62de85b714921f6452647e18b7a29223ecc6350ade177479c8e008fab1cec0cd81a11bde19b23e9c04121511ed629e91ce8f5f424c3d68a170a7a1494293851f1462289451d84d1073e44043af87cf1f121f9c52647ad8a7a158c2928a31239e28942e18a510b7216fc52691c514911de631e8ee68e8b16fc524473b8a4e159a39cc087084106ce0d98eec8e33487484341b7864206da0dfc1bf0b22328a38ac3c9079e0104796470f8c6a18dc56946f981ce0b02379c529096d1bc60388fde8dc71254199863d10ee14d489e824f26da037c2b490cd0fca132415b91211da10e469d583908db3037495c46bfa266) (ReplayFast.packedGroup 6 0x24dc2becb6310aa368a220c5c30b7a09cc220819313fe27e44fe84cb0e79110651f8a3704e6280c5098a2d09961dfa04bc66702a20c8418f8b5516da025a195c9eb13fa0cac4eb43e593ce27e419589d2872b4a4446341ad825e06aa04bc5c3246a1a6409f809713de28d450881ad06bf16f451f41ad8c6a175c33c8395253228aa04bc13f0d32170c04b8a0f0b7a28dc31a85d71efe34bc201920e812f170c0d687810aba156c2de835f012e280c1f28a12812f18d42eb920f012e0e6c20183d914190d7e4f389f108060bfe31a920e835b1c2c38492730f6213c4305861f08321e1c2eb85cb060627ac4f4811113e105465b68b5502a20c7c1908667148a282451e89f70326050c17f81ad0d861c245cc927301de3a4c51941ad89de05445278b55063e27dc51e814305fe04fc2b98851272206b4192866f26f617bc6f7876f144e021c10c41ad82a21994190831f16aa2db417f84ef149e48d450489f7148a064c51e8143027e4e443c0855d18561c7c2b98851045e0d7c14686090bde17f43b78a27035a086403e80871b262d941a989e28433199c3328218835b11049bd81ab035a35ec0688153023233445398c4485ff0c845b6852d02a22d5451e8a450ce20c945048193246a0bfc7a843018222453a17fc31f13ee050c385870905fe0c04306861f101e2f3c27944ef900605442db831f13ee2d5451e8143064228245b68a45032636747a8870b0e120bfc30f87b088833684702843d8302054a21ac8c5031e2dc21f2c4d90656234494889dc86570c9c3458b628653136491d4257870e14141f94191843e18220a8c5c90c662db45aa831f0642199c3309235065205444f789e513da20a40c98653032227ac2498e9301f212dc19584d713ce2fe49de83b113d227c451d85dd0f0e196c38f86cb06c2059430d906504ad0cae0c9832b22d61a02195c325021e273c32581d38f9e19c43c2852d185506460c984cd1796386c61587610a5a1c94559415196da2d5491a85c90c66199c332865502a228d40a181d31456124419581910d821d5c3eb8163095e01f4220845b143d06465aa8b6d06420ca40a88a01146a050c7e78b6303210cae51a8a2b0922050c32a92350c660e6c25787570ec21d7c7b886cb0fba36040b18417087a01f422b8a1e83a72db45aa8151146a050c1908a010652199c3308e9301f203ec0e9832b0f8e0f945c68f7b13b50f9641e857d23962902195c70b269206420e9c3270323043c4ed415186522d54190815113fe064c0878f8313b105461948b6d16aa48d419085c9063e050c1958193086a05444fe84cd0e223dcc939415186420c7c2e48b6d06522d5491a832b032620b40c881430232199c330822f09263a4c07c84b702a2043c9658a3b0c36070c5ed89751b9e36cc6dd8c4309ae074c1f29360886b14b4338810f021a1a92195c1430caa18cc7c383950d8a1b0436586c90f921d6c7b88fcf0f121c8c5e5832b13fa10d4296810f13a21aac33844358ab613c42ae84d7086a4a82195c14306ba0c94338852d177213ba194cb6d16aa48d419085c90c660c7c35888c30fd61fb446688cf118a19540a1819302be0e5436086cb0d923dc43c4872306ba0d84192832b065219c42968c2b09e2157426b843508be45da358c32116da0c7c5da89ef13ca063426d86b10e421e0c1ae925b1ef11ac618f8b6d176a27bc26d832113ca06342e486b102452ed65b68b55246a0c842e486330caa2ed45008a35031a050c7c383950d821b247b88fcf0e460d7419286710a5a13bc278861f179e0c0a5dacb6d16aa48d419085c909b6063c5ee8bb513fd2fde31f8a3897bb063c26d8f87230e1b125e5c4cd0e211dfe939877f185513ae06884ea8b932fdc5b68bcb0b922f745aa9235064227f4465819509b62ed25fbcb6d179617245ee8b55246a1914190914d01ea23140c98bb497bb28ac07a88ce8b93043c2e44bcf8b9604fa2e4c5c91796275c5aa832116da27444ed8193099a48d45da4bcb81de199c7494bc1801e4d6a5dcc6130c912ed632687cf0f0a427492d855a96df02f45b74ba38f061f2477d4ab39bb219c2340c10f139d17265b6831f0b922acc34084cd13dd1a06190831f0b9227945b6868113dd2ace333831f0b9203bc74989ea8dbb15cc908468183260b0c325916b0f9e0c943c2937b185614b427345c996da0c845d180ef0cce172474986dd13f917265b68b5506422e8c5da8ab313fe050c24882b10caa19043198db70c8e1f1c38586810606172409f4bb58cce0c845d180ef1d2627f25d1c3271bd60c9c5d1870b02aa4d225d1c7c71ef52e860bc84e6973f050c51e4b999f0e28f25c9c01f002a04125c6d269021e03f25c0c0470b2a40725bfc06f09d211a435441ed83da23325b8c9ff118a1da44fe4b6f886e117c3704b6d8a7a31b25b5c8d701ea28ca5b4c4db1a5d2d9e32a83271d31095e03e828d04ad25460c9895096c70c9c9a44b55863e2c9a5a9c7e522792d2e9e48f6902992abe28d8aae921b242c2eb890c965b19142e24b2b947e064c5014b278cce2ad258dc5bf121d2ae629a91ce956b1f948984a938bae04fa539c40916ad294604480fc949b4d1425e427397b607120f9c1f307bd09be139826f1cc9245651d8e92887310e455c818d122907ce93b81f29493176409f41d58c4e18b47ab40538bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c4458aef11e623e44d1c53d19e61bdc1a781fb1bdd23ce26a818d0a7a33cc8e0832514b1214e07a88c6901f0e9c47944a38a1a146456142fb92ba18e424d854510b23b4c30b86710fce396c05084a3156a141c2918429003e045a14bc2fb052e18e440785230936151433887e709464734283480f956a0bea3fcc1cd2511128e0bf814d09462d2a281c53926764b04281429785f60a5c205c52315690a5e4f382fb0e1e3094407888115a62b042ee840b0a3a1f0456b8545272247ec6a285ef05562ad414b86630cce085c4d1440b9582177456c8c25153a14743bf8ad10326214c3fc840a901f0bec28d880f142615143f38c250e1e1eec3df87c915921c3c61b920f15e52b266128ac91162102a564cf8915920d545724a898bbe4f1252cd16b14b1203e5a982fa8f7717742eb8aca813b0274281476d8bda3d0233ec13d2261102e47e810f121d0e562a28e5a86ab14641d3840b0c22184c68c910485f728344f382fb101e0e54310870f06aa284a310c2e70686396c8a1876d0bfa18141ba837b258a08621aac5b7141e1ed41aa892f0922309433e8a1486ab295c1aa8ed311b10e56506880f1512279c3108a0f14220d541ca4621901e279c2db8a0f13f212443878c251426050c4e98a150ade188233ec56f0562190c0f887bb250219f2310c2b10c8618845b14a89901e18e417d85e50a4e19a492c83230e724bfc338873b15120d4c6bd82188e73338c2f285431c06182439c8dee951319c45d0873a8ab314443eb8fcf02861f9c383852d064a156460b480f901e2832429cc250f7e34bc3e4852d1f121f9c56a480f90a6279c5098a0f229e1c3c549880e850708b498582830cdd2a062288a8101152a1629385e5239e15ac21080cd21521144540c0151e6929f62ef85d71355214e3da82fa901f12446128a1919ca214c3e3852d1f121f9c50a44ed89da43a23fcc3271a790bee17d8a0a8ee345040e7829309db203c3ca42fb941a0bec3878a1309da313457044ed874e177428c8c7d189216dc57842fb8e1e0bec5608ac309222b1c53e8c250b8a1f9c2968acb0bae214a1ebc2a90c110bee38782fb15ba2b3c9528519241e2b82170c4cd05c10bee3878c250a1e0bec2ee83d715ae2b6420c87dd0ee21fe456a87e70a5a13b430988ac87af2a043f3852d0bba3f4c3f3852d0a1e309457983d7255e2b9a540c70f074e17742878c6d184a4e6c5784a7f883227923fccc25242d0bee28787f90e1e30945698aef09222bb42ec841924923c4429687e715d618fc2b982fb1d391fe65428a8b150229fc1d385190bba2a2420c87f91896372a63ec3a718db10647e9928113c931361d38519241d312e2f786f725a53126612939a86fb0c841be4c458c7e22b261bcad9255a2bba619c52121253096328813e983714e43364c178a2249e20d7c5e5035d304e1d986f281c70cd407e810101c61a22606c30f02a5301e1b58d8e8beb17d4612438187020ea2600c5e50d552ffe28f83d2967f081c59f4bdd989e32342aa8c8897b7359c61982091aa52f3e2908eae97973ec434692dc977311841ee4bb59e1204fa5ccc65326052e3692d916a881717742054b89864e0d722cdce3d1c42166c7234b71841a31c25b6c62f06224d6235cc31d067e495435c4b558562276a587c96b1da92bee06893c1097d2ace31d9245230129ce1a9937a8c2f185c1a3866e948710dc3d949e59db22356766929290c3235443049cd939a05640ab8d4a939b000c0aa8cea93972f347f285272101269e2e68ea6931301dc8b148d599ba056c0aa8cc8905319841be480f8dea08ea401c989130a132c4c647ed8ebe3e2a04ac555012917de232826b0bed1fae22f8437090e3fec04047b1a4fa45fa3c4ca3b0975128631784a30942008a3c1c46509191dfe28f8dc28edf41dc2b54769807e078a3b0c1a101ad1d7e0a7831a8eaf11dc214473d80f238d236dc06f1c59025622f80c7012a406a362c17f061a4f22358cac915f60e8c58746ab8c7a1b6a345c30911a91a0626884cd134d19969dd80028c3f19bc91e86708c1701c41328fca82bf057c28b8e6888a3115c88784508b97172c58985e11395172e2ef85dd136d17264e689cb0bb62cda2d5c477216113be2b78e00888314e433844358a5a3c421f2d1a50c523a3a1aac18f099e1da20a8c1510b924a0c5154151918e233c26588ca812f199c0a88273063e2d545b69235012e27ac2e189e70c6e16f44f88679027d025e33384ef02a209cc190831f16aa025c1958b6d028628e451a819314520d5494889d9126a0c9c7c08da286ab2d540a885c3012e050c5078b6d146a233426c832103560c7c1958193094a03d40808d4c865727fc0a189e4812f05442e184ef16da2d5418f83210cce025c296918d088209cc19589f9140a27944fe84cb0cda10d494889d10b5624b40f88dbe8657199c13985c3231a110491a85cb252216f419583e50996182c31b83551ba604fc33c8a4287cb064c1f2432b83260caa305c1931b55172e3338273231a11042e5813f0356064c5c485c3118e48d408088cb1a5219e42de90848b9706ac33385c3231a11040ca8dab04e6172626c84cf1419110650089ef148217240d588cf031a170c5088dab04e6134c515409782a213bc5b68b55063e0c843338097088228044f78a41031a233c2e4d29113b6) (ReplayFast.packedGroup 6 0x9a478786a32016178403f92290d6e0b3c5cc816501b6051a489c913099a242a52dc51f0cd1296628e8af885f7195417d4a55892a14841ef4a4d8fca4eba4adc32112b5279e31e862e933b050c924488b806e12f2441c351016512fe17183498692393225cc09704bd0f0e29483c3097212dc1d98a3a878714a424b8ef914760f0c25f476984b21da412e485582123e923ebd201027d1c6608980fc8d67135426888c68947134425143e9892a0fa2120c0f50481161e72d847d228500960d080248ab314d48fb43e98c7a1c6217dc651152d0afe19283e884f3175c2c341d194aa135446c415f8ab207447c2815f0ab2074476982fb0d7209e4290829484f30cfc33792ab238e09e418e8ed30c7a4dec835860506f235ec35982bf14611ace130895b0f96011c75042fb8ab2074417d87d70ab207440ef814102be18f42db84930c2e4c9c35980a1125e054c4e989e7141e26140a1888b1b5e36b40f893788faf07440a0815f0c7a179c19082a70926185c0518f5712b21c3e12e8f370ed11ace832822a83a315640af930104e6199c35981d11426284438789f88f7718d419641d182be156413986670d6614243319301142627e431a8c25142234f43e083250cde17bc302858703a11c3e28b8635184a064c32d872506c224bc14989848c070cfc18e8e5b0c06450a2acc559143119ce15586088c074e047774559852e15640af9233063a1acc19f87070e1e180c52c8c250c661efc3e48a9c8c0748cc31e852509621d1430186eb029e00345264603867e0c742a193830ce6180c1bc470f82be0a5c2ac833f0c7a4cac284831d0e1e1c1c3598c25116218cc612921714b5156650985590bbe261414b8a130ab2057c1908c010f7515662ac815f150e283a39dc5091161156614b85590e1f0d0c387455993ce284c3198c25028614444e987d71f9e4d24192870723d2285217ec85505f90a5e50c89f90ab20a5c359831f14fa156414b86b3063e26a42ed8aec8d6717540af86ab0f76057c2ea86ab158e17645764297852e18cc3598c250c7e284439cc51711591ace6128a110e7228522acc9f902be284c2ac85d50d66267454446b38bba175439d8a0a8ab3057c3598a830c7a0c8c56e8633184a1e1c3e391cb0c66220c2ac8a878a422ad2541c6b302be18cc31e8c2506462b2414c8ac30f0e1f1c8e5855913cd1ace0af86b3154a179c541809726e92a0e3198c250f0e1f1c8e588830ab330942ac4883984a2a0c54387399b3a34f2359c15f0d662b2454d888315861f542a0c5410e712a6e61286330f0e1f1c0af8ac92396279c2acca0f0ab228524cec3230d551ace35988c68e77025c35546b394320a5c5528ad9052e057c3598aa31542063c26d873b0bbe2a6c04b899c8d672b6414b815f0c7a06345098ad70d6645e42eb85dd0a522b2a56ec5091eee296254dc5d50bba1aac54d473b8c6630949978db70a5a18fc320873a95b3286414b815f15b2145c2888a5915b6179459386aa95b30a5c0af8a1313f2063456c85e7012e1acc35587ba95b3063456bca7d0d6718cc61287871d321f1c19291cb0e0e19c4572852d16d11a2e29c868a89e71acc2794893842e478a441c3331126220a569c50509912b463c587a123c52b3e249911e9593149424a8ec9267614e48d34ac38a2214745614aa7a49619ba552c5171421296628e8517158927160518f20914b029405781a6911b152c059488b839e284a3c0c781111610dc2198d0a91173aec21f8d0e8beb17d46508433087e309a3c0cd111d8e10ec75e45ff8a9617fa3aed2cb07990a5e980815f82be0a5c18e833f0eba19bc33886390f021d143dbc1810a8a0afa3c0c31d067e4ec433786710a0e09e495586390bce4cac996817b1af61f844ad8015008e13d42a2852a8a0f150c28391931bdd1d7614b815f067e1c3e38385c48a0f0aac2834617a722185a283cf671bde4a9a15fc4fb029e0afc92544b18a72471a0afc15f1419023e067808e82bf27e4258875d0f02141c14b879b0e1e0a5c5098f230b6e2844497851b184a28540a88a0f05d2064c24889d3114a200c0e885d7241e34f43db84a9064a0abc754815e8f03141c3ae84b1052e1e043cdc5450a46126c9ca47818e1e284c3c085d703a11e0628d8c250f7e1e1c3ad879b0f02284450781d1125e16dc388857118562854429852d252219b44e9856d8bde4842283c4b1138a1d7414b870f184a284c2838a890f7e1e3c52c85450ce21f9c192888d1115141e9c889c50c72309418f85e7273e14ac3dd854510b2126c3df86710612141c3c7834f0d8a0c3c701862f04b215b48da4a599416283c479cc7d027d22366128d3c91174a6c7528ae48ebb12c48a78a19052e12c43878a130a362a4c61287bf0f0e1f243c0864b1f121cec2968c2b14ae4acc572473b8fce470452d44b189620a5c445853d0e761d743368671069e158c2b4851f034237bc43f888318fa2232475c7992421222e14b84b11116268c3aec53d23823f5a258c29711e62a8c55384b10e7717949c8853d19e64aac39d834f1af60c2479644b190de12c44d188ea89632a6c1d387bb0a36135407a84b10eba1e449578ea5154923ce14b8a5911e6223c4d148f38e1e23cc3da8c250a361eec3c387c7255e2a768e58a1494b3231c14b8a1909aa063429e8cf323820c948b589d291e7)) (q (ReplayFast.packedGroup 6 0x231c25b83bd0ef30e6c76c88d08d17136c26e93bd1421091626d86410c921f1c3c68493096e0e6c76c8a3e828f04fc0a388c10d16051c12289430ef219343e88725237625fa3bcc64d0f8e194448e85db246e1de453087fc928719343e3878d12524d9487489dc848b051c32282f3048a040465189d68ffb33944a14245848a0ca62f387fc848b09140a3868b0c9a1f3c34386510c8a0bcc0d58957246e17640c685bf1252276c4ea89d3185a03bc194495795b237fa122c63d028e1a2c32889570a4a45e44ee8245064a1c1c2eb8645246e14444ec8a070b89255e0a3895713f3175c4ee49578c9a1f24328863312ad1de665289448d17051c4e8426d99ca232a0a3cc8d0c82191c3e386510c6632cc0a3826d13f21de445e85db24ae3394464868b11951de632086470f8e28943e887250f9e1a1c319818d24ae40044c3898500aa049436a868b8bc61de4191868b1eb643f4626cf35061128963858651123632c42ed8ce5116224cc288868b126927e613681470c82191c3e386510c8a0bcc49688c5130627e42ed8055144a33944fe4a2590ee3e54645426d828e178c31d86410c8e1f1438087c70c6628941368c9d24ae23242938df3118616cc6d18c4c993b33b41224bff8a4e45e2136c6410c8e1f1c31988b524ae09b4498892b063e17a2512c6410c8e1f1c3ac88c5116e27f4512809717fe27fa45bc5e30ffb025c3bc41478c82191c3e887250f9a1e743e381470ffa22dc8f3900106ba16cc4c883250ae6327490848b78ca218cc48d8c6d126d1ff63288a011306176c6524147835619141798cab028e0b4c32282f3125a06ac50088c513f2063c86841478356178c32086470f9a1e7432282f30b66051c0808d7f1bfe161445b857303e2484473f85ef227e18220a3c1ab0bc6190432387d10e4a19141798cb5028e479c04b83611bc20a341038259268637a20a3c22f0c82191c3e887250f9e1e1445b89370ffe22d43fe8245028e0d8265ac6410c8e025c3e787851802280446289f913f6063c5744cb38b7e3232658c91b1af224aa657d13f26721822656c28d0c0a350c1ad4b4b84162d2a1f7c3ef0b89327e2f380a30552075412c4c959c060962646c6410ca2191417986330c8e1f1c3ac8c9f191a32b4080908516f628b463e88d1192a1c441368a3713e2148c8bc4cad8c82191c3e887250f8e18cc31e893918fa2344294826d031a27c48009179131d323664f86410c8e1f1c328864505e6175c6568ce5191932b632086470f8e1e3476c839b21de06ac655d1e71bfd329628b9236993f19141798c9f020223144fe8ca381ea35fa64fc6410c8e1f1c3c68c9f012e179c3bc81ab118a28040c78dfe9943194491b4c9f940643a4240c92d039e260a0a3c269031a30ac28b814702e61202530c50921de4ef408886e314c132762f7866e933f176c2ec899e992f487c4584c958c82191c3e387d719c9324e8998ed111d1324620b88e8991b194432086470f8e18cc465824523c20c946798a2a98fb495c510488d8a9a22324cbc5db0bb2265a46fd22511bd255e4ab89da98db176c8f045f18ae617c49884c4d940a234c13689f291db46c44768ab683330b940cc46738bca19ca1aac4cd06a9150629c85408f0703243c142538c1e094a028c46300a12e560638b94981b05fc606453f8a7e22e24c9c49713252f66187938086631944198441f8c6a107a1fdc64307f5213622f8bd887b7030c1ed484b815a213232bc3211095094e32b82528013099c00440c5818a4082005c16d001501460b68050988f09946234b9588c22e524d6c6811359144e2eb85128fd314643f4414ba766052a625d25524c52b6628b8ad89893144450e4681a59e1a0426b89b8984f179c3bc48ff87460e8447f4a5f8746297a534c51b0a2229a260bc8b114e92e8626b84dd119d2c2e28b851d16152da61f584930db23a82120c63304824cd25b1c52d1011281e9128ed7140e26ac1d8842896a724dc266893294d729ac26684db11b92bd62888af494a3276c26689d68d13146c8ee44998a424ef21dcc0dd0275026e1dc85290bda1a2404d849914a2116a481c51d12052d2e13390da964f15343364b23947e13345164a7b8c8218fc53d46b78642179c35b8958963b067c155805f01ad2c566968ccb19be366a578d37b1bde19ba4a5c6550ca2252a52cc51b14b12bbe1a7937a95db19048ff45078cd6141a535c8e109aa29aa575d1fd145d29be53b84cd14dd244e58e891295cf0fac24986d91d252b9600f849d25712b8628b851d14c52aa628d8aa895bb146c46e49638a3a145c4b14ad9831a238256bc043004526f64de89bb0bb62c8a567c51b0a3a297a565c5d914152956066825c9357295476449a1959626842ec89aa9597176c2f08aca8abf17b435544818abe12142408f0e959318f45674ab58832085c03f8cfe94c314742888a608bd318ec2f48f0291df33cc29e88ef068d2a8e35b825892171374268890a9543033c1824a8392d62a0a54ec51b0a2e28aa54dc023152f386493e435186a24aa2474c54511d115661278f050ab12a0e0ff827b04b129f693b83088d6f477c12e46a3937e401a2a1c3530a8619c2167c5dd0bae2c520cacf6324d10596615925b1ef9051e26d86470fa21c943e787850f8e1b0c3e481950c66145c7bc855f20120d7423180c902e6) (ReplayFast.packedGroup 6 0x18a432c89db09ae475a32cc3190ca248dc325c5d913a918a618c8ae1063219442f892370c9618cc32887bf0f92192431f86450c520a5a325c6510c6617c43e0879109ae305c95b8a628c5316e44ef45f18bae17645324319863204fa2b6c9a319e614f445c86a4883f19243e387c90f1a107a29fc65511610cbe2cb862909750c9e26692fa8633190418c86490fa21c94325832f022214fc19387090ada17c432086490f8a1c042d986591336270c6d189228be326e44cc8193171115b632086490f8e1c2c32885db1af22a3445843278c960c64197853f064e025c2f485b30c8219243e287010cb227bc5208da3126d0c9e04b81110c8219243e6879d0bd216cc1938deb032628aa193c325064e19bc547856d129114fe197864b063214fc39d87090222190432487cf0f0a194437688ad0bb617c44c6473b82221c2432085bf0c921f4439287cf0f0a194437688ad0bb61a040b289b88ddb142458c88e90a8a0c2229fc64b065e14fc31d80970532179432086490f9a1e742d9939115de24dc520883d0ae6380c8f892108a7f192c18c853f065d196632086490f9e1e142f845c7812e17942e3825f80f201d412f45c7812e17949c88aef2556380c9d380b28a7f14fc32c85c68d17428c63345c78c76025c14c81110c8219243e887250f9e1e14322819306ba0c94338852d0b7e453c2ad453f8c76025c14c81110d150cbe325832f0e121904328853f153a1f5c456453f8c8219243e386331a8e0e6c784898f048a28fa197c09b0a7e0cbc32585c7063117c62668193171a30aa2e3c6410ca2171c54e88ad0bae27c41938b2b1bd5171e32086490fa21c946a3839b1e1227c45958b88865f026c29f864b0632171c54e86ed0e76175c04b87fd045e179432086490fa21c943e6879d27222bbc9558e030166182405a85ef0bf22cac41f8841147e291c1ae8361261a15cc90885f10b3a0cbc7f3473b8b8e1a2e54e868a8ddb194445885d71459171e31e852922f10c6632585c7063204442df86ed0e132ae454246ed8c8a2ac45578651130610862ed92368633171c32585e501360c6429387bd1572473c0d08a810841171e32580970e7618ec14c873b0c961de408886450c8216cc2e386ed0c8e16fc55846ed8f9a1e7450286dd1259171e55785ef0cda14b44fe86510c82192445687c70b8e1c2437689fe8ef31cec04b864b0a460f4a39dc09b0a7e0c6618c8aaf0ca219048aa88ac8c97192c4388779133e194439d88b08ef31de432588718a7a33cc19292071bd51ff62f3887a8a7f14fc2f380970dee14f4679925909ce17f42b481fb1f22268c6bd88708ef31ff455486510c821de445647fd8c9622dc18c473b8a3a27ea325c651243e22c42ec8a1f0ca2192c90f88b10bb2135c39d85bf14151cee32886410c921f1c90f88b10bae18cc63e456d8ae615b2325c8910ffa192c3e6879d0e7616cc50f89311446064c2b99211232e4272448c64b0f8e18cc63e86510bae325a3fecaab0ca219046db87798bb227ea199c33311211cee32086490f8e18cc92b45cd990e323c2e68c72828f0c7c717814714751b8e18f81468633190432487c70ca218cc50185d71e121e1c1cd8511244a27fa122c65118d9074632886332379051e15e82230632204c006409b827e051c04d81d1048a1b8c47188dd09a216fc46c46e383a2026c0a3824511ba29ac56e82ff074e1ed446d4245813607443288147048a044446d85d90a3a22b431f88e526022e8446c83bd16d1091604d81d1028e238c122863f11ca4c045d088e111b2145c5b4826d87360bfa122c5d70ca23c24456839b0a22237a0e8c09b028e137426a824514a629ac0e8818d04da175c2df8a6c84db1944371863319da3a62122c14709b6137404d8245260204443288a5715c2298c1de85d916d222b431f8a76848b051c26d84dd01364c043288a7514ae09142eb850905fe22b41cd863f16d229da122ca7514ae175c57383d920f229da04dc6510c66190404d824504da19243e388bd0bb622b428d85090bb6194448391e11b862422345c64123dd09b6122809b0c8219440a384d504da19243e3868b0ef2176c39d47798c66424c92b8527135d1cee45686e38a12424a345c6410c921f4439284d509b626e40c6900112d109b60a384d513fa091604d86410ca218cc122868b0c921f1c08886e311620ad413646e38bb6176445f468b848a026c32086490f8e1e34249868b0ef21bca345c6410ca226cc45886490f8e18cc4818f0907364894136d2570a222402122c09b0c8219440a384dd09b60914136852521de04449de89a10dc62b0c456426d8c8219243e386510c6604444d8826d24ae2b12136c73b277909169808245028d026e3208651028e026c34587fd0c921f1c13688cb0bae1acc2df88d08ffb190431986490f8e1e3492b88c921de04443bc468b8136051c3458b21123a19444848517116216fc486468b8ca21ff4284852911621764464409b8ca2051c26a868b0136424c28485271162176450d409b8d16051c26e86510a4a026c87793bd02221b8c5618acb1161026e32086490f8e1e3431990ef07363b64509809b18f91a2e0a384db09aa28ac0a384db0ca2091434585090a5222c42ec8a1e848b136c32882450a1214a48e988b09287232c48ec4cd119d1ff632086490f8e1e3446784d70926))) (q (q (ReplayFast.packedGroup 6 0x75a250c31d150217ac13082239dde088c2f58275063a34d419d82b70c762a0c76a89c30942020c98e932c95032724777831d06763bf4172918d093649144b4822694ef423c4fc4a6f821e23f21bbc34306ed29ae158830293f316cc4fc8d070402026c5358a6f14ee47b409f82a70fc217645e686ed126129ae4fc8a6f14ee2c445354a778c8a16fc8a74a6f813629a629e86f7251e0504532c6a50ad10ee62668ca48277104c09d83b927cd27e62df89f8942b034c130432f8de20cd419749f994d2026c532930113f2276c4e984d714dd27e6980809b14ca190432487c70f4629dc50a85b312b20f8c503821513f204fc2ec8419228d29de534809b14ca29be3f08959054e428c9a186ec94d34c044b18a65013618ec74d8937125e24a4498864109063d642968959238e124c4cf4a65a60229a45374a61942a298450385e114c929be980921f14db47b4535cc25246d29a68f685b3140e299631f921f14bd298e53085e1142929864c284d71319297e61288ac8d4b06743524a578bd60982529c319115928963598a2e8f6f0cfc8e387b70cdd285650f84d71415281e50a84d7148127e651a84d7141d277e92b87c6917f2c1445f878693a3127c96144438a3a110a4e3c8dd060a028c11649c3a31a430a120c4d5048113464d084d115f925b62ee85df1241249649285e112c9133e267896c93770e2c4d344a19c3212824dcc73508a5248e49192649357148c7bb49118c0a26aa441c353110520fe67b86ed107d241648884191209249e4b3807f124d26be7128c6b040e31ea4d5c0d71bdd25c64b88abe93532b4487448139026053a06cd0c301b219c24d3cf371a6d1c0e3c387031b45240e48192369347190c0f88ee92281267e83282829337067c4464903920622b24ccc51d0a222c1a475c571261223aa4cbcb3103262af24c1c08f0c1125c60c98b3492d3173c1bc49578a2e271a454c09f00c521ae4128c36903f22cc435881f1136333445446bd893e3da21b0ccd31a66000a102c2050d7a0d824a4c6550ca22a62496d03d071616020f3cf0d03ce19ba491c49f09863f84338491d82a605fe0bf81810ce1245e344851b073a1f1a151c02b054524363328d5092133f9422b450da436143428c8b02920f184445b49038c7e190453748e78caa194c5ce88e7031e2a42480d22d135523e631a939a91e32bcc566841915c523967068e1d080a3162407c8f5101e23e21ccc62d0731238e00a802100f61284215481d903a17742ef89ae91c32a2456385e11351237e1d08a6c91bb4e7412c482591ba237c592481d9376178457c4817904a207440b48df873e0e8c58948dd87420e8c57f48db903e085c43548d9831e063455d48d5922e064c47848bf8a22145c58048b78c6a46da256c4ad189d22469748fd9062921fe03d80750f0221fa3bec0cd08a517362e68db88ef316542e2464b8efa192a33cc6790ef2101c2048eb08ef331fc2018c788cf319e4640442da346007c21645598ef23062212c55912f90a8615084251b0921ee6178207186121c60578fa090c3007c1e7485d994a25ca41fc923194a249a410c5e30af6165a3bcc86104122c522b6c56d0ef11d1e3a38c668f7b06cc0af47b5a33a40ac05b8d108efb1df463784071d0d1df6204840318d11de67628ecf19151d1e73c83ff1cf91cee52f8a648ddb1bb486e8c63041638e2376ce7316e238aa366cc631cc20ffc72b46ad9b4a08242028e508d4b06946f746a38b2a06ca02bc26700ad19e69be8eb48c97192c63846599c7a0ffc720464b9d12101474a44ad895a37f205cc0b90d991736325820b0b99192e74b89a71d5918a63148c6f07fa31aa314c40108123a2a2f8cc711d1a0ffc74a40578182082c14e901f00ad173e05180ad035116d611f92508b43235487445898052009c0014575817e065a287c5890a1e3354644456d8ada32241fe8c848adb100487943998c560e622acc967083225c229cc51b01ea14e2281c51f0a0514e61d187471ed914ce2f691068a1f3ae41fb8c82895b10146fb44ab8c6a19e2251c5590945121670c86a2888315042b343a59192143c466439da4ae2bd20bec5270a86338c1a8817c86331474624409d8a86147c18c85391836027423b84290a06007c0a643278a3614445144319869611020f5c78d0f463b6493d929281e7135c5d18ae8813704fc07981eb0632026c1d28ace8137026c079832706321214384899707390f6e23183da873b19441ce4485864e03cc31d80970532026c18c80f3064e1944325839d8b6622b442e856c864f0c64079832726020e741d2cab914d10e7618c80f3064e4c045674361851219ba193c31901e60c9c3da80f2864f17c43288633115a1f0430887a70dee1dfc2f781f70b9e10644ea41eba60203ce07983190a2e276a079c31913b618a432c83190ca2191407981eb246e22b448784cd0b6a49aa0f5c3190bb625fa079c6290cb20c643228b1b045e18a432c83190c9a1f1c3e687cf0fa21d643ce87850e4a2744410882313ae064c61585bf064e42741b0846313a6121413481730d5a3c3c3be8533095612b41d2839d07ee03cc2d98fa713be15d40f5863f0b4114ce24885328cb318a418c8a510cb118a631481110c520c6432c86a514ea0bfc1cd8d468d4b135c5fc815e8cb30c6432889f9246d18a618c8ae10632) (ReplayFast.packedGroup 6 0x1fd441984348feb04fc41f85d70ca22a7445887f4907f1c2421a48338bda149c42b84410d4a45823fac97f14a2273c4ed85df0caa3292365c6990f0d17561908f071dc9147619085ed10d112be393901a8947007c0a74435886a2754320809d039a19243e3878d21d204fa21cc641251e273a21ac51d0bba02740e682528483487c456409d83f200bc04e8a2083f309d404d81f9013a00bc4929301027e1944689810f122d07e60fc809d005e296421a813f164632820fcc275013602740178435108604fc32881f9048110d604e802f12490906516824111a10ee604b832283f710e497340d9874e12ba04eca93013a0ee40fd893b243e0cb41cd80d8813b02741dc893b086a27a490f8a1f0caa48dc26d91d4886b07ec31e809d127600bc2ea85d71366225c249809714e64e4425143b9a60207ea195c39b244907ee04e81fb143604fc50f86510bae0ee20fdc93b013a20cc50d813f0ca2175c12088c903f333cc29e81f903f6220a14bc52d0ad1027628e85dd12760cb41cd8297013a03661a582b707b20cac06c8ea0865718f41a582b709260f643338aa6852f2c4404e893b06961774196813f0ca222b431f8707107d027649d8275005e04fc8a9832b086a0a5c90f809d06310a5e2ee86450c660bfc456865b246e0e6c1d086130c7e1b2c14b922512c64c044a587f5146a136c08788cc92c727b44f987f596c63c4221ac5dd0c662c4417f88ad074e1fd4309863f13d620fc8b8899d14510cae09f9153127609d4017851d065627f42ee86450c660bfc456839b0742184c31f8297140a4894404843513fd0cae09f8be306aa1e2c5008f71013a0caa4a5d2250c7e290451c8ea101de4efa49dc2750135107e515922514690cb6319841f0c22183c19649259492288248ec655116d245e46884db147d241e1d08ad491ff2f3467d84148d671acc95f480f91fe203a0f0c1e10c111fd62c187f4917f15bc4d144418a4e110224bc49718251f5667187d489e71444279484d82e22dfa36ac0c727411ade1c1884c8a0f0a9c35b40e3807a038a13ccf3d15f509d613a87e104f20d0c72d858706a24b149964279805e09d44ac87e10a0e0a9c36a85e7064222fc2f785f9027e09e43e68649239649d245fd16104e91b5690f853f13e228844ee86550c822924456450790220c848b0850714c914fe19f8221265a4e0c6bd85fb22c109d601789070a7e22fc4b789b304ea1b544b1894b188a24ea36ac9b312de487c8a9891d0da91d8610b89ee8dab31144c842759cb6450c18e8d351dde27240c282751bde2f648a2814f0cbe23a229fc02f14d223ec90f87610daa24ac29f89288ec329a490f890711f61d8448b891d839e094a48bc97f0c8222b41298655039e2602483c02f117e241c4b78b091366297c31f8a46920f22fc47d802f1612263c51089dd13e2178429f48fb8c8a239e19f93b1063a4e4430b8aef0d723d9c178819f06f122fe8478a6890ff0b9419d81b690d30a9c8f8827884a7094c48388ac907f288c1d38a2e8feb0e840af47eba76a0f72369c6d30fb51d862ef85dd130d1b5e02f87608dab25b44924689a756429a184c50f10fd088e16e92f6805f16cc0174165817a1faa017c68902ca27e41118309260200bc32285bf021e06ac30186670a120bd443488e7115a18fc503468982ca17544fc8223260200bc32285bf14e64e440878a630fea025c3448e0305ea20847508261073a10e601e89c686131484543854511d248bc84a919a82cb05944fc8223260200bc08786bf061218cc32688bf0f8d0c26319864d13be06ac3228b0b087248dc17a8b9c82cb27e4087802f061200bc4fc8223260219343e887250f9e1e142ea84930c7619140b2809705ea0e74656899f04b105960b289b08d13025c2f183c711ba01e432b44d189261e221cec31f06962c3c902432b93f60cac78089fe8447088c04b89f90bd618ec1ce8a7327220f4c2958545093621648e084a3933e32521cec223012e341c2f589f90c76296c1a88a730dee21a4116884911ba01d40418dee861329244fd42238612088c32284a30b7e23f2184c5e30c7600bc18482230b7e1a2426888fb0ca20e7431f8a248d1347b4319864d122e1a22184ca5b0a6a093c18483228d13497491b44a395ee29b21cec6330c9222b43e3868909460e72197ce25135e317205dd15b03aa0b8a017c5bf14ee27e41a1802f0b66178c4ac81b7265a1f8419780ba805f16cc53b8a61005d195e089822b878e0edc242402f805e27e4302914280a749bc410402f8b6627e401785eb0642096413083432286396c2c38379050a4b12017c02f13f2014c111834320fa180a111c10f13f1014e4fc82e5005e1914111822b00a6199c30189f880a7396c1a183510bc618ec17284a10cae4dd41bc8699123a14c478a849301a24d7c67b883f0dda014c49046579e1a1822301c4931d264d9c38c44a18c062722115c9f905ca075c01742238bc645cc97a41d790ee221c38c41b586764b8205dc223036900be53b89f9094200bc2f5832104b2043c05d41b585ca02ee68386570b9e08b2017c9f914ee128405d83571a0e08ac087834306f614c401740bb93f20b941ab8d07045600bc1a891431fca371c04881ff002a1bb488d81b3125d00be080858319ee1b540018d611ae235d401781b504ca02ec14d86fb0dae)) (q (ReplayFast.packedGroup 6 0x16543c0407f80c2158c33386632462473c2b493ad0bde01fc0e680d909d6068c2de860503be279410a8a13135204fa0d1c1a306d316541e441a3834606ca06cc44300fe07342b1851f0a1248c48e78a3d144e28cc1b4849101b204fa221c07f00c2158c28f86670cc648c48e785690312292c51e8a2714662864248839f06d237d44ca81d909d624fc30285950b6627cc33c89e50366192c105900d1e2e17d21b4d1cf144e48c4519806114320e7c2b1851f147a124432991670a1204fc2ec841924921f740ac8749088501fe03f83691496473c918856300c201fc1b4886b0a3e17bc51e8a2714fe04fa1b4c5b700c2158c28486670cc648c48e78569275a18140d1836909923c8c24f812f01e205dc7c281a7019a09844708a13125e30944c9896286d34eb42b480610346473c91883c90366034403481391e45068e88d8f23003e04bc0bb8ddb022d01fe2de91cf2462341c2d9928500c2158c33386630ad2181450c81a30de241d433b82610d9a289c49f89950dda26bc03f83fd080230a20d1c5630cc601842cb85792236460a030c53108da473c2b1851f06d216ac2b486f100c20464557809d0cce198c918854f034616fc1308de30b8603a420993e71716319472e8e591cc6162423388ba834715a403081a1034611dc74245318ad2158c8e783690de22abc28f86670cc648c4302809d0b7e09842e18b8b0b1911b68e785630a3e0da42d585690de2018408c8aaf013a199c331923108da11dc04e854f0b7e378c2e180e908264f9c5c58d6f18ba2aac72a44778ad2158c8e783690de22abc333866308ed11b608c83f50a9e13843b18fab264211b423bc60504c111b62df85c31716415a1b4c56900c2068445c81190ac6473c557809d0a3e142433386630a9e16fc1b485c3082a23fc09c860504c22e2c71e8e451c761cdc72143698b7e068404e847b06d2097c70180b3050a27921b4cf170a62170c5c5836916264a2458b4369825e1e02030c569239e48c42b18aaf08da11dc333866300c2097c302826113ca0334142906c80c3158c28f91cf0ad248c4557846d00c23c5c30285310b7e040404e854f0b8610445b58b8b00060a846aa8d531abe358c6178d5d1ab201b44938899136e0bd41b480c114be0a3c6ab80930e95018623b85bf0202027433386630b8610545b580d1179a01843028011002a098442f8427171634ac1508d630e62357223bc5bf020202742f780a508f611dc45285c311fe1f845b586050542000c5c58b13136e2c5c6a9823313511cc62748b0688db473c2b1851f0b5615a4378923102022abc04e83f50cce198c2a786050b7e09842e18a6901d22dac5c58d5b1aa6357c6b18c2f1aba11b4060873126412abe30285630cce198c8e785690b7e206482381df13ca06ec55788b9034237ba557d30b25622bbc08b4aab8b1222ea486c02911751cde1fc93230e6e1d9c27044fd89fa0d0231bc6350c6d1996332890c9553004c9ae46298c522aa462b83fd18b12aa61ff84011c3918a67088c530812384a2f8c6290be116365138a33147a16345254a9b8c762a6a366c6cd18c210241fe8c5c954f43ac6c648a9801e22a233bc0d10ced2a6660e8c21040e307a548c1db03b2008a37cc1bd0df12a3e3178f3701d6340a546c0bf00b92a262df85e31512165c377860895131a443044a878ce2151493f4a85a65a0c844f24a8184ce081c6be4a778c5e16448234a6d81ba0e2c30d44818902280a534c41323c92996023804125cd169626085a494c7124c1db83c71565215e29385e510ae1822267c4cf12f1298681e8f4e94bf117c21987de94b3339c67d4a558196114a528c17902f619c250ac5e7142921860088860942b1cd450a806894930ff463f4a25850e4ce43374a23983227341ff8c3a9437310c6e683ff1b91281e6868c2307fe344246dc2bb1ed1222e0319109111522ce46d88b2939b27346d489cd19b234e24fdc36110ce0fe461d49f99af609824f9c5eb12d607fc99f80a3154527ae089802293d317ac2bd81d90b2d279652a8aa293bf428c22949d59e6e245a4e7c2b70f61271e2f1863b1a3d151e2a383228663176c2b983309363125431e921d24850ed61da83c5137d18de31b8a2c93470c7c920439da5660e724cec51712f1264e0e78984930f021c06b437786420dda4c0c935039e262a332c0030cca08e46b6496da51a22f24b1cf3b116e15bc483494b83de264a2c5c25d04c206ec0da40d98b1603624a1cd91079a12ea49dcd7b04b9241e2c186b1074e241a48bd06511b9225e1d08a7e85ff0bfc09f486996ba398a1c0d3a5070120fe03c807504b9141e83d819f0a0d1fd620b839b13c91ede944813e8a8f0d2c76a44238a8e108a3b0c2f10a1d136e39c861a89ab250c26a84db14551ce601091748a7f077c13a43df87be026a21cc0970abd10d61d18a2887bf10d41ef85ed087214a431e8f4087bf10e431e83df063a1edc3a243df8a7e10e409f85d70ca210d42c183df0c822fe44ed815f09ae32921efc13f0bae14fc21c84350e7214a42eb8651115a192478492350f8e0e6c24a87a32206362c20b83de8e73194439c8761131914fe98084388963256429f87e0887304fc32885d7107e1fd417b813f0bae194421c84b1064e22b242bc5ef03d51fd63fa813f0bae194441fca9d1162294465289da8feb) (q (ReplayFast.packedGroup 6 0x2d5a274c45f1cf512be1ee809f014a002c05181651bd2409c1478c671cfe39f45e3811f1ad2037426384c30716186c0a28e7887bb002c73e8431086e10fc73d933d1ced05961478c67004e39fc005886b1cfa155c35386970eaa055c6dd83dd1cee12bc218843702c912be4358e7d016a02840ad84871ad2117c44c43dd851e319c73f802710d61a9c34b87551cfa155c00580a114be056c452428f9cfe002c4358e7d016a028406580d119f237a42ab828f1cee10fc0ad81571ad236ec06f800d1cf6139422f84af22390a3e1478e79001602945e38387081e1692147c0cb19f203446f48e7f001639f41478e7707ba10c421b8e7b071213f435943dd9cfa03446f48e7f00162e543a680998e82032c67c80d11bd2056c6b480a10132055c272838f801a36ea147c0d11bd2032c67c8e7d087e34245ca41459cda38840a2900521ed05969ab8e7a813302840ad89e11149016e0658c671cf221ac05a802d00b21a3473e8fab1369002e73e8e810016154473f4051845e08e41198e211cca011c893400b9cfa3a04231886b00b639e40058cf9013237a406880d518ce39b401380511cf610dc4298165051e42ea028c0d118ce009c06a8e6d00a239f4231886b016a0e3c24390bb0e9a31dc34d87b3045e08cc398438f9cfa0294218843f248e39da04cc06d009a39f443586d500a239f4231886b0132319c0698e6d04d2099473a8e650d521d3c3a68fc90d360e3c9908e7a871f39f415190f71c4206ec985830f0d650a8e218843f0eae0e2473b409982da39f4231886b016a029404a874f0eee121c2188437087e39ec73b852f21610256013886b1fa22212028ce83012a39b406a8de910d639f43ed874b0eea014204ac06d009a39f4231886b016a02945e3828d04d61e0c36a874f0e9a1d2c6f48fd10d36024c36d80d1028a39d46dd8c6710a6009c73d80e50bea10c421f8e7725b23cdc681400b80b639e40268e8110d639f406780cd1cda37a40058e7b00e60254741826b0da9025673d8385019a37a40678e6d0196319c0268e7d1d0221ac2f78095013239da04ac463005a297c21990bb0e9e1d3404a820d0e5a1d0413283ab1352270204cce7b070a03346f4816d019e39b40268e7d08c621ac05a80991cca442c3054099808239ec06780cb1cfa02640a28247224d05166338c770546388204cc3851cfa118c43590e08017033c7368e7d08c621ac05a800b0d1a1a5c7d587550132121c3c1837f08621d5c741400b9cfa118c43580b50016123204cc86b1cfa118c1ee400b819a37a40268e7d08c621ac3a7874b1f92026484c800a8133033c73680a5178e09ac7418099085242544714099819e39b41328e6504d63a0c0658c67028a39f202dce7d1d02118c02d84e91cf60e3c04c8cf90196033c6338e6d04d609943548e831cca1d3c3ab8fd1028b021c22386191cee31dc0a240999d0239f423180990d421d5435440999d02016c2748e7b071e027c04c8c6701a603447368de904d609947418e650eae10c47a690f702b6148c7108d6926de06ec56b409989d239ec73e8463135e39b406a8098935f0e3c435826b0d523a0c3a787571fa210c448f828f0f6502662748e7b013239f4231886b016a26bc34686970eea1d5491c49af9bd2009c435888489d339f4231886b135e1d3c3a68fd10e8213a473680cf01aa034c67c8de918ce009c442c6a71cfd13a673e826904d6099473a8e831cca221488e84e509d230346dd49af90d639f405a8487086e33e40678ca71cd9016e73e8e8108c6016c67c80cb019a1aa46338de91cfa21ac05a892712c7048473f492780921d3c3a58fd10016000402c46a990d639f405a848c80b701b473e8e8108c621ac05a80a50146027c3548de901a243046338e6d0092009c4298e7b071e258c36d80931b7639d449393cd00b5249e0728c67004e39b44358e7d016a027c63b89af12c21a3c34b869b0eaa249c2fa49af81ca2f1c2628e7f0c36047c6b4496390d639f405a874b090e249e3c1843f1d0622160748e7690a7319c01380491cda01b473e846310d602d4051843702ca121c85d822f04661d2c63b8e650db6024c80a8dbb061e39d2354ce8102da01b473e846310d602d4442873f0d521d2c2728487086210dc4294885831221ac0248c67082215a4442486b90d6238673e88b99cfe0ff43d748a59ad2226606f8e7a90d739f473f84031cee0ff473c885f81d219b2429cf171cf520be20384011cee1f760748e788f5f131c73c40df82ae36ec06f90fe8e6f2d5c87b822f04663884398c6191cc91ace0ab8dba8beb0204119903b1cc916ae0ad8d688b1b37a4633811b1f4235a22c5c66d1a0a19ba2c4c74b225914c690591408a3f1c2c97945138b160dd223bc35101650c1e1dc8545060d11be4298a0c88db360c69d8d611a9a35d42378d708887124428943cb86a2161c72d828303ce06140dd932d1af61f821b4d08507be2daa0d1c5bd02bd03661fa8597036615e488d407f81b201848e7807f013a48c41b491cf246201842b4807f013a13ac32281a30342069435983ca834715a48e7807f00c202742759231034606cc23d87ae87970bd475f41a3801e006c1e5911b03650366030882f00fe15a406c86a5013503662b1851f00c201fc8e7809d141615a40af86450bfa17ec33886a50a8635ec215802505ea) (ReplayFast.packedGroup 6 0x155c2a88de91d0205ec09381a8806326d4018843f070102665fc83f51cfa12940288001082210346338e77244a00b49cb8f17060a1a3c73d87810e560262053d39708660e0c86c868e81330e0c1d4405180a239f203bcbcd0a663f92028c07702321cd403b80511bd202646b48feb007a0cd463380a7023200040bb8d6b1e4a17540d440998132319a053c07700a237a40008bc7014e02646b440a782320cd47f5844d089e05dc8834095886e3c6a03bccf900a237a40bb811900ee3e846b492e9017101de67c80771ad2044c0288de902ee046400081a724e2057405c407780ee39dc02280511e9637a2049c81909b501de08c800100ee0fd4202806918cd01de67c843f073601446f48119012a038404980a7180e01dc64d409380a237a402d843f017a024c11793d501d9024e08c80511bd2301c73a805b18ce012421f80bd0dbe12243a5811b033a016c05e806d1ece051474182770e7e024c0b78e811b7614dc8c64145a47a01fa08dc0511bd204640bb904a80ef39d403b807900f64ec46dd8e6508a60be443140e1812a319c7368cf901c210fc34e874f0f6643dc4fa822f046638843988e8281c3319c08c8fd1123e31dc04c8d69008603f406e8d68812b33e408c800100d2104473f910d1cf1016e23284631d0648f4740405192c6319c0008e7f023a3ff46b4400b886e121a000c0511bd2016c67c80cb18ce000408c811b1ffe35a2000c05b19f2032c63380cf1cda000474080511bd239f443580951cca002c1238c77151a059c34b4095809201c413286d48017016c67c80cb18ce01240678e6d00023a040288de902da39f42aa8463001618ac31680b501462f1c0e3822516da0c2c6dd8e7500de0d649a8405b812a35a40288de900b602840ab838e812b0144040c15b1bd1014605280a1014635ec06a8cf91cda02546b4808100a202e60ac8dba810302e434e80a1014602946bd8cf901a2319c013805b1cfa02d40768a43010239dc73d8431216102e604a8d690142028c0528d7b19f20344633886b1fa2258404cc11f1cfd025605080a3014a35ec67c80d118ce009c02d80011d02002c316886b1cfa027c5e380e1067236ec0b88095013206f430d837f03c607742c18595045e39dc21f80ed0e5e0eaa04cc0a1014602946bd8cf900da0344633802701aa39b473e80011d02118c43580b518ee388448f87b504721a3c135869b1d06290c04082a31cf5025606a8e6d0142028c0528d7b19f20344633886b1cfa010c0228c771c4239dc48f8239200a03b202dc001001618b473e805b1b76140433186670a46025467c815702b237a46b480d101aa39b404c8043008a31dc71082611cee08e421f89208133002c02d8dbb012a33e40ac8d6901c200048928104812b0004005805b224a36ec0668de902aa35a407093e880b739f40008e8108c6002c05080eb0d8a053473a8311056e05cc732805b19f2032c06780cd18ce39b46f48a170aaa0d6436885750232163202dc00b0d8a39d407580a1029a0c4473280011d0205cc73e8463016a016c73680d501a637a46338049012a3e7a02dc00b01d602840a683111cca01c43628e7504de000474081731cfa02d414682330132319c0688de90aaa016c1ac815b032e35a408c80372115026673e80011d02118c005862b0c5a21ac05a8bc7009e0124013919d16de1b8463b8e7b087e2a3c73b405b80023a0473e886b0da50146005862b0c5a028c5e3822f0466016a000ce7d00a239dc000809918ce4e5c3468fab136a1eba04cc7af00a239dc0658cf91cfa10fc4da80990e65000608c80511cee002c73e84c71cf211840738d1b1cfe0b748868e75000233e2028ce7d00a2119423087dd1d05016e5b68e6480a339fc028800b0172319c02d8121023e37a416e90cd1ad102e60688de9019633e4005862d05ba039c26392b9025216aa02dc051001621ac73e8c6700b637a42ab82dd01ce131c10e8e79008a431c3b384df094a041202dc86b014a02840518d7b19f225843468fab10d639f405284c71cf22ee4990837f1cf644cc2174051801618ac316886b1cfa0294051809f178e39d40008cf900a237a4068902718ce39b41348e7f00b605bc6dd84c71cf202e44b0868d1f562ee4990837f1cf613f45478431028902e608c811f25d235a415b818a80b7319c013806d001621ac05a902b18ee06f47a740519cea06240288c6701a600ec1bd8e7f00a2319c0698e6d06b209a40b5800119f201b4005886b1cfa028404f855700b6046408e8d69098e3e8473c89bf009a0dfc3f5405b80da02e443a886d0dae1fca028c16b000233e4036800b10d602d402480271cfe1a9c346873f04de055c6dd83110fc900064358e7d016a032c06780cd18ce39b46f4835902d639fc0288001018901462ab81210d9e1a9a005ce7d0016014467c805b1cee05945e3846508c2117c7418e791cf61304223909a82cb014467c8e7f051e319c0668de9024239f42ab88bb00b639dc1478c670016027c5e38029005635a471084c314d9031602480c50b11016e73f828f18ce014467c80cd1bd2048400584c700b5014673f800b1cfa014473b8165221a1eba0b2c3dd013e029400580a302ca37a48138e6d051e319c4358b57045e08e41198e211b8a3992028c3dd013e029400580a302ca37a48138e6d051e319c43584af00a2))))) (q (q (q (ReplayFast.packedGroup 6 0xd473b8033070610cc243874f0e5a4c6473f403581da0fd405b8cf9006239f42aa80c7010239ec0008385009a39dc5dc8fc9006901360408e7b070a00c473e8555018e11a421984870e9e3f245dc40358e9e037a018c0811cf600c422f8e7c8063016c7418e7f006220bc63380ff017100c602d8e8301b639d40b58e7f1d02020473d8073000a35a4000803118ce00a405f80e104de025439e403180b63a0c06d8e751d0200146b4800101ee013401a826f0e7a0604018404d9d0201343d740359d02016c741847d01b639d40b580811cf601cc0028d6900023d1437f80b719f201d401a8155011636ec1178181016609fc73683590535038602480e080b702e474088e100b503867c986a680b7016c73b80db1cea09dc73f8e81098e39e40268e7d010239ec0398001018e155c9b4875501bf037c67d405b81b639d413b816b1cfe020473d8073000a35a4254805b18ce056c67c80ff01c2020473d8383000a35a401983a90e521c9c20d84e502aa46346dd40ff87ea428a07bc0c71cf9016e0248407017e3e4c02d40e188622f3206dce7f000a35a40288e7d0aae036c4868c6681b702dc67c8e7f1cfa155c0638e81010239ec0028d691172038473c80db1cee10cc07f80f681b7104c06d40f788664c6a06dc0b701b5038600080750b823a0c0c380811cf611e407080b31f22098c13e8e651cda1e0c3a986b70ef639dc2f98387081e2e42070c081000208d40c38f911b71036e8518cf8817302dc67c4081810233e406d80b91b7600146b4815501ed036e06d80e11d01036e0028d69010233e473f8051028a10c42238e7d1cee036c63393970d1e1cac98d87ae81ef3fa46f440db828a020467c80db0896112405c8dbb000a35a40008bc702aa37a40bd812d220d036e0028d69010233e40a284471cee39f405c8dbb01b6000404580051ad239fc028803518ce4e5c34786af01ed05160a2801524ed05160408cf90002023205cc0b9028903fe396874f172902e60408cf91cfa038401a8e7f0aa2118c03d80051ad201440008bcd0862111c73b80330952100c05c84870e9e3f24396876526460ea41d684e31cf20dfc1ef84730fca26fc25f40b99cfa038406380ff1bd102060028d69010200146b480b9029203840a241578002300a031ce7f000a35a40288001025a018c01d8e771d424f1a0a4c0051ad2056407f8dba828b4c7c74040ff82ea4c7c79480e526e6158a070ce7f000a35a4633802900a21d0c73e40c5a05e016205bc0050b5502560028d6902f606046f4803182aa36ea005d3972052297a002c005001600c487780dd000a39dc73f80ff18ce101c04a4031800a39dc73f800b0a9e0144349876721de03fc633840709c2001400580311cf243bc26380dd19b6473c04e409580a2038202dc02d0d4d00c60058031000a43ba018c05b006233e202dce7d1cfe001473b83f90016153c2308145017a342424340059cfa001473c8e7f00a200041fe805b0e9e3f4404a8e7b016e33e44b08ffd18cd02de223830480b7001473c805b016e39fc1fe8461008a002c2a78051018a319c061815d090e33e4218896107a21a4c3b38595013a1382062c0051cf239fc0008fc1026605246f440b79cfe0ff423080010712468473d80950e9e02dc63393c102660ebc6f48cfb018a2e5205bc00b0a9e030c0ae80c5090d025673f83fd2771016e73c8e7f07fa1184005854f0002016c1c484971cf633ec67c80bd0129016e25984a51cf239fc1fe84610016153c02884df0ec61d947d5874f264239ec264853508ea0d04859843119f202f42434005808a00040028c67081e04a403140059cfa001467c802701ba39fc005854f00a2016c21884371cf63c5c45d84630a6a3a0202dc0511cfe10244b086970eaa1a3c34d80b70016153c243846308ca117c7408e831cf6452c03d87371b7639b40ab805b1bd1001673f805100023ef41828447086239f473d845f02ca319c061840902ba1d3c3a68fd10e824d8402c805d1c4200147fb8247083a03a42e64165808a0004207806482bb39f400083051cfe002c2a780c30812037e218844709d2121a018c0dd27d1002e0188e7d1cfe057473b80450016155c0b3400b82ba39dc01880df001503b62068e7881bf011479240c5886e33e2005c0011ffa39f46f480c702ca3a040ae8e771cfe03b41fa805118ce031467c89610d2e06143aa80df1cf6117c00540c5818e014400080751f7a0c1421884471cf601cc22f84870e9e1d347e887410d4e4d840028e21083a3fdc1238db91cda17040628e7482cb057473b8045006205940b3cf251bd1059673e8e7f0aa203b41fa80011ffa319c3ed816d018e01443a78751124e3f44368896100ba4d842ba8cf9052238847fb8e6c82bb39fc73e805100020574740855108c63ff463393970d2e1d540a287de82bb0e6c07680011ffa462a0a2c001086210fc1828cf88237220444784cd111103b60188f23229e39fa070c96127d233e204cc58f1f9900c60188e7f1cfa000404c8403081239dc63384b3096a04a444540999cfe39f404c8e790062129402884c71d02154447b84df024e1d949368de8813339fc73e800101c239fc73e83fd0062129402888f709be04a43b390c718cd00c604c8e7917f20fd473f8e7d094a0144000830519f200c473b841318ce431c3b384df01c3) (ReplayFast.packedGroup 6 0x16cc46788d30a2a16f42df88d7118e00bc31f816709063d6429680f31cb644d404040f3804a233c2de88d70b7e231c07991e7118905de90c834b1245020645a8081118105c6294827282cf059426b88d1004a233a0b2c64502c905760ae8171118e170c46485dd0c6a235c0ca91c30f920e9c5cc8167119505c646484ef0f221f340ca8177117a05c409f4195a396235a0c5c3a105fd05de46484ef02ee1e4c3a483a10efe233409f85dd083247aa0bbc8c90a2a0e9428c88cf1866232a0b8c7ef00b2179c2e192591192231c1d0877f119a29fc2f786090cda19bc0c38e0282cf30cc466416582ca234c2fc86f7027e18cc46781670f8e1924326861309ae1354463880917f245c429688c91e2223320b3c16702d7074409f41678a2e1bdc467416591ae04fc2b885d70c7e3c2c0e68059013905762db88d282b70a2484141578b6641cc683928482ab241448c40258a7a00942b4414b856e270a0a4d18d167505162de92d481c31a4435140bfa1fa3cd2012c5e30c7600942ca80bf0a4e06bc12a8668817f02fc2b080df80fe19b205fc0bf138e0f4c1b780e0817f02fc063c63b0bc6025c33440bf804a178c05f860920e616fc27585950b7a18ec2fd86691f1a4bd412a911b018e0bd406f8781159a151c04d40c78bfa17ec0c481a1033606cc4c48def184a20144d0886f102a140c447887d0526472205fc145004a16d41e9824b0fc603542de832307a6092c9778fa5015218142d985bf1a923e340a783f3017e026c0634145849e00941e9824b25de4bd2012c5bd004904b619183d281b71e6c19140c78bc6182405485bf063602fc31582ef1512031a012c53d01b61f5401786710cda1fc4428802481ef15e42cb40db81b6035407b869e81ff281c50d8159186903de06d836b06e218ec2f180d50c0a3c5433a40ed8022045a070c68301c21a94847814081c3178c30440db8bc6182406d909281bf165417a850e81b7158403f40c78ada2862062c1cd0139030e31d91b2817f0d2490a400788de001a05ed365125102ee4b688d0817318c40c98480816f07344d4409581ea275a040c2f100b501de0c9909d0c9a0c940e9405980b201dc09f80630bde17e404086390b86231c2de88d114e6065404a9295012e22f44b689a90b42085410b8417118623a4053c34b056e1d7a04ac5290a46149c46588cd0886233a040c05900c617e446988d70c7e01dc1a880590bca1fbc5398b6511ae020446286490fa21c943e38095119e18cc09f91e7048a0d7445e8325012e021c12e82f5073a02ea04ac08100ee016409f85e50c1217e4469863f0c921f1c42b92b111a20ee42f4408180ee1fbc2c388ef00ee25bc469863f027e19243e387cd0102231c2df88b511a2480c28e88bc8103233c4b788d31cb614b41a18633072a48d43b5824503124cb445e407780b201dc46b83df11a216cc04088d3118222d417881f100020a1c99c81e0810301dc04d88d680ef23042f285b711a6190c02c85c3118e16f445a88d103e215bc03185ef0b3e04fc3cc878d03d63db429488ca80c7179430440598c0a016446080630b6e19bc46988b5144a07c4000836705d9018e02c88c111ae0f7c46885b3116a44fc17888d300b707c400040598c0a0a3402c805b228619bc46788d7118a0c9434284d709aa2fe4463405b80b2233c14687ef0c0a16f48a1866f0a2e2344462832506960d4c461835b0caa1c7c90988bd2722380a02cc3510fde149c2a192590166035484840518a4e45ba026d32d036e0bc40cf861680930a9c2f383210686161c72d8351265a05ec1e5893a806b102471b40338a4e0272018cc3d1b5a082c6d8400b96d60a8433289b6800b025c52b4001806237a40008431001639dc73e8081006639ea000c051006a319c00083f5000a35a40148e7d0186016434b875501024cc473d400b9cfe00041fa80051ad200d46338029010239ec02884a9014e39f2000c03518ce000473b800b080e39fa005c0011cee020473d800b086639f2005c051000a00047508d691cee39fc25488f5006a042c08680811cf6012474084690706319c01483a90e521c9c20d845d09ca053c6dd40019cfa020473d800101d23a0c235803518ce39fc20480491d0215440054049898e000201ac00102ae000420880051ad239dc0408e7b1cfa10cc73f84a9080600d44ef8ac0806b001475040019cf200c46f480811cf600146b480511cfa00047948c670e8e00a406180c4800339f40188de902ee39e40408e7b00022f1c2a78035025a012467c80bd086e4e8c1fa806280932f3403b844d139500d673e80811cf639e42338c670e8e002e0188de9010239ec0028d6900a200a4061800b00b239dc34b8755090e10c4019c4370de233e2018c001016e33e401a8e77006210c467d4031816e33e4019803100921a2a018c0311cfa031c0408e7b08d205b403980051ad201347e5900b1f7e05546dd805b006a39dc1c38001016e33e401a8e770082022c117807501ca46343f2802302960bdc18781b120063992026c0b719f200d473b804d00b603a4741826b04e239b48888e6480b739f473c805b07fa39fa02dc0811cf60e147e48bb91cf901360188e7d0aaa031c0408e7b0e9e3caa01ac033016e33e40188e7d0aaa020473d805100161a2a019c0311cfa155406380811cf611a40028d6907ea)) (q (ReplayFast.packedGroup 6 0xc3e17592e90c720c3c08b8fe1015a02bc1f98391063a28c2187c639003a007c073862f0b7a1602181c011002a4b3408b427784ee0402180c9e70b1e250a17ec6ed023a0a5217cd11b22c10bde13080390e390b9e8238f9a85bb35646b084031abd092e1259344859740d430f42c98c6a24e2151c8f11516366457142a18bce0a9c83d85130d560cd214dcdef016619bc13e8608852b2f6c43d820d0416353a148c0311882081c61f428f92a225ca144c953032625da112c225128909fe8768c8884ef124c36c42718a0a4592135c8e504d6315a137cce714c23a82135c4071c15037e29e80de84cb11347bb42638c0a19bc13e858a84ab29a47ca8ea0849f043c37c919f0c5d092e00e801707862182122c07507862f32120d39114e611da11dc53124cd08d64468670845f03d44994099808a07bc07e8099245508960c98940842f217c8d74081810229f20faca69137107a6291842283c30ccc54e41d183d21ab20dac5bd03bd06be0128a12834f00ac5e58a808343411c0a7419d966629e20c5c0db02a20594522818b023224dc06c89db07be0bc451f85b3148207c40ce40d9831604640b28a4502a2036c0d08a410c7e036451f81a7035e48cc09f84d50c8e14743e640d98b7e054406d92b501b60544190818b0232071c0b28a451422137449b80551952036c0a88165148a28442f38321100e06d401787e1089a03620dac165031629140d08a1109ba18ec2ca81b31d7e376c85c41a192de05420c5c8cf02ca29140d081b507be062a0dac0db02a20a9c41e81988343233c0b28a45034216fc0e88a3e8343233c0f0893702ca291452081b502a20f7c51f80db04ea276c0f8819d034228442ca822f02a2059452281b507be28fc13a859501b6290449b89db03e2068450882a70bce0c840fa825d2146192a0fac32513b6054410a833f13de2d5417e81f4836b059452280db02a2069c17282750a0e28fc0db81d90369078606d81510642233c508855f042e28fc403852302ca453c5228a410c7e24dc0f089db034207c4323819d0f8e1f343e287590f3a1c0497e839b044a08be99681390c9508960f8832505961874450421782ca29140e8c10f07bd071e1698a14834344d477a8958833b06dc143800082cb036c0a885e7107a16dc520893702ca276c2de8a3f054e0c8409f92b511d50596173837682a30544520818b02ca0684522819d027d05960d08a4501360594508813f02a2290450081c70b6628fc0e88a1109ba078608788ce83a3175c29486510c9a48dc3e392350f1a125476c839b097a043c7ca91e703560bd425641c794222a7451584ab031506860a881d082cb05442dc8a4082a307840e381e106be07841fa821701b6025c15681a1246a28ac1d18a35092204fc22a81512522276c3218f6d0f2a1b9c3c587970e0215bc49b81f102ca22744f784010b8e0734108421783c2071c10b89db027e15cc50f8225147e38043c587010f2e24dc36e81f10bde19bc19282c8844b16f40f0421783c216f409f81e1147e085c0e38a2b07ea4a4402c81510a71085e51f81e1126e287c50085c32522479c508805903560e8402a86bf027e287c51a9261083238245348c5483c32914319863f03c22a7432487c7042e287c09f86510bb21e1a10ec5d90b45085e41e8a01148a078454e863f0c921f1c0b58a3f0c76036c2f385bf0136453c10b8063012e29cc5b28087000a09740ec81db0b22273c985421781b620f414682a90d0a0c9457841f986a6380a0f0ca450c66472c3e381e1143e495c09f41e18872036a0e9c65918b5062e2d98a3e81b7036c522818b03a316dc52041c78b8628420c5c18b01b616f4522418b827e28fc318818b251207444f7418b931a085c2c18573126e18c48a0877113521e2c50085ef0e021e5c0b2914313b5036e4c681d31482036c51f85df027e062c328863f03a222b209ec5e11159036e0e98a410c7e263409f86510bb6078409e88ad0a1248d406d83d2827b078409f81d3148218fc322898d0b7e050c09e87c70602191a0a1c63b0c8a1284473413d8f461c2c2b985db0ca218fc31989ef038e2d5410b83030f72174c09e8143091e105c68a8a3483c3263409f85db0ca2074c520863f0481074e2d98a3f07be16cc51f898d126e18c44b7870714020d2c14989ef09da04fa0c5c633131a04fc4f785db0ca228fc0e9865b0f8222b438987a70c2a062a0e9ca9d246a28fc09f8571131a27bc10b85db0a42074c3d28c910ba5074e09f878f06563b620e8d21f0f3648d20e3c9ef009226348a185ef0c7e20f409f82170ae617443d287ab0f921bd432381b1039a08ec146819900b213742df8a108363191401785bf07ca453a0d7c9ef0b06450c2f78049131a04fc10b86311351069e50f8a45027e450c4b785ef1482069c1cd83a703f207342d08419083d069e522863f176906860d089370b7a28fc2db8a410f3627bc2919295072a280404b813f0ee226320d0cf23126e16dc52089db0f3627bc29181a1140219f42be41a18a463b4c14a419d943e487c3fc81f8833729e42f385b312f20bbc52781f1195e00020cbc63b21bd065627d938c8317224c8cb92f282cf3a8c938889082cb48448cb81f482bb010442440f39d1e00ba040c79b1899016602c88c9010223440b288d702ba233c28a85c30316231a040c8c9004a) (q (ReplayFast.packedGroup 6 0x9042f18a730c761644934811f029e2a4401f8039008645b448892151d4214ac1e9832306de067c287800681c3002c00c863b06860d2c1dc83d30b22088c29584930df900de2bc92c6801716fc00b8019013e178c2cb85bd01fe002c9c88579085200bc08781131fc228642878a270e6a1e02005c82105064e442f185970af210a431585bd005e0d442d980e10cde043c97c86050226012450c8e19036600dc39a8255001503fe1a5866f1bae463489d40e183fe417c41040bfa2da00144f481db05060adc0898a9a813f16cc2df939107e615e431d849d098e1bf43384019802e09042d985e3272216fc00c825707e63b4401080150af2114c2cb808703b900662de809f0032041449f4019813e0d4400b82410032033c043863b14e616cc2de93911af6178c30480ff03ce03842df83431cb60e540cc8379087a02fc02c810111fa348c117859508d9027e31d8a73002e16cc2de82410032033c9c883511af6178c30480ff01c217bc04385bf2146027c08283431cb60e540cc8379017e23f46918595268e1bb2082c63b14e6005c2d985bd04820064067939106a235ec2f1860901fe02141dc83d304ca11240828399137d04161a880170b66178c53982410032033c304863b0b7a4e446bd80ff0772099408283d30a461a642df808701c22a7485192f9023629bc91b8195827e176c4c2411b85b2143a082d05f10424a1207fc2b70696435497c81c1250903869c8810f1eb61afc4a5842e813f293c4ca9167153a04fc968833080cb30ec4e683fd10cd006600b8a730bc64e4404f85bd002e0d4453980e1003201949c885bf0c760f141e085950b1e0ed493492f7020a053c055899501fe41841658a2281ff079c8a78cf681c34e4431d82b723821e6c755821908a64904902858f03290066032801706a229cc9c8863b003241847018605045219bc8fd866d017e114c1e285950b1e0ed43d881cb05ae15b200cc065002e29cc12093910b7e18ec00c83c5078216542c783b5153a001493492f70f62079c082814f0d32072c07080ff0d02219a070c0d101c103fe09f81b10841038616d80fe80cb16f400b8241272216fc612806501aa00641cd83c10b2a001450c8a0d01b204fc4c285db05c102ae701800480cb005c53985e32722019404fc4f508a6006470190fc80cb18ec00b8a730862090405a9391078a0f042c783b524d24bdc7558105029e30ec4e6846109121d3c7e493212142392200cc5e306a218ec27a845b08a6199c85390fd056e075412e4017802e216404f80750bc64e4431d80190686450c72d8605106e086483e837905ca0c6a00cc82d002e00642de85bf08b2453c03b80d8803316f44284017a76e216400b85bd0b6606d442840178b7a205c04b8879051a027c00785bf00ca01d49db85e300324b9c408801b002e16442d985950c0a02ac337832506120b44070888f10de1a14803811a836b078443288ad0c7e211a0bdc0cb0829047e31d9269137e008c31781b925f2130c72d411d87be244a08bcb7b0cd103b60bd8f2e812b06f40dd88131ea9022e2a9886880a318c40c780ba800701442e18f2305d63e1400182770b6e0c3a001cf23125e000c17580591f0a022c04a8933045e134c61c8aa701d20e1c5c08d610b6e16f48b091370c124b6c768891b0e2a0dcc6ca8a94812b24bc673887712620594241818f09b2387404a80f0815b124c04a92b881173c8c49782eb00b23a84499822f09a636241d185bd1271000e79182eb1f0a03b479182eb14d21cd47c2805908224ba413b8ea1045e000c82c808a80a316dc028408f9cae39441fb8e60811730ec4338361221a2732028c5c31e460bac7c281b501de02b402882d3011e022c2ca804712b6077a047c05101de00fc04785950e7244e2047cf2300a20bac16980ad01de3e14045cea10b0a11bc04781f10c95014604582a700a10256073811e80a302b408b80510115023e04a88c080a33c8c17587350dda3e140478097019a03c498e801105f20234124805081173c8c17581170e6a02b47c2808b0dda0474047c08f05bd0476854801101e1023e08e805881173c8c175873501de3e14067808f0116443c673846f060606ca08bcf23022e0dcc07782eb26aa02b47c292e90ab1045e0568f2305d63e1408b411f893e007c00883011d41045e97480ef00b2045c00880670dda047c14881591531045e0788117014201a417e82de815b3c8c1758f85015906d679182eb1f0a06d4056c20104060074056811685f3022c0468097215906d679182eb1f0a18e417c81b506660cd495c80e706210cd601f8ff71f0a3c8c175849f066a0c8404580a1022d0cd67c28f2305d603c47f08378866706d47c28f2305d609dc0768295019e3c8c1b682a70b7a181c8b7910f0a1206cc50989930f6d06d67c28f2305d609dc0768ae50c7206d41b983330b7a0cd400e858113a10cd695c849b231a1562199c5bd06570a9c0ef41b59f0a3c8c175827701da0a5419584c90c5a06d2195cf231f0a0bac19583331a92346a199c5911e460bac7c28ae50c72025c43c89d115210cae79182eb1f0a411c68d431b86de3c520dac6391f0a3c8c1758311093e03c47f08379064206d2188ca77257103b60348067014203b2187c1ef10e20fca17cc4c51f0a3c8c1878311003e0be2188cf2305d63e140788fe12659) (ReplayFast.packedGroup 6 0xf0c15a811b011a029421580c7021617ac03a80210786046c04680cd0142028c9c782452602016c00680970046053c70c83b7006e165c85a8247062e0bbc304819b0cd600046f88bdd041624bc07f84ac818f00f404980750042046c02d80fb018d046e03a80150082134207dc01f04961342063c075007a024c010805b00460fbc06340f982363142063c03d012601d4010824507864c040468023018e198c066805b02be025c31e81b30c520e6c1c584b5132e09bc46e8215061619bc2f787ad12e1031e02d815f092612dc1c683870ad9008602d8493002600740109245057a250c0a38ac90a42324a049c03d012e124c31e80fb0126004c0aa89d4812700340b380f900ea03ec02d8097092618f412283c302f63a843c480c701260e443de417b80ea18f496580412321059e249863d133d03e607d805b001a124c31e84b91e6e03e47508ce7008e1d742c9900702160b0207dc5ed02f503e607d84930c7a3cdc0f180938c7a124c00680f91e6e0b0470b408380b6003404b84930c7a157c4cf817b010612e479b81b101f603e4049814102cd06c631e8ea1008e1d742c986f9200d020e04b855f02f6020c1528aa114b23a820bdc05b001a124c31e86630bd64d9c3ae84b68107025c2af8075001a124c31e8aa304b2020c79b87690216059e31e802305822a5a01ec00d05e200f20aecc4b09460c5a01ec097007a157c249863d025b1ae44cf81058bce0a9c4f2907a807b00349749301013e06ac00682f32666367c082803d02ba055a01ec00f0026025c021803d10922bbc04b85e7272204b20aec105001e4c040d5800d05e6179c9c88aef1c062d940418b3a82af2e7c4fb41058c7a4ccc980800d00b6025c08281558a523dda082c09f03560bcc21681051bf623c403390d10849016e2dc805a81cf4044130405b97f2016c1de80970ffa179c1df83b1092618f40aa899f11ba3cdc4dd80e7004505562f3809724a606fc317411f80063f5a07ec23f25c225a4116405b8b7e3a8402d80fd0f95041617981ab0136055404f8dfa80b703f400681571fae003407e8b6907b2198c5fc8ea1023e2a8425c8ef502ae48940f7805b084e041423f405b9542027402d4157854e047e04b83d90cc62fe4750800d01fa098418280a11f4103f65fc8097092618f407e83d91d42489433180f9023e055c41f815d09a227a43718093018d0576331809707ce00dc39c826102f623fa0abc2a70926253c5fc938f01fa0f64331800d012e0cdc0ab83eb1d42489408f809b0b86016e1778a4f0f02259c02d8a6682af03f4750841500be3ff208fcf1708561054082c0a51ff903f65fc810501fa124c4a780970c7a41942f388dc820b0ec41de8097020a1ff448a410581fa0ec425a810b020903f61de8493129e18f412d40c38bce0a9c542400d801a030c02380431d41030e249863d0186096c006c10f01fa00345fc80c302ba025c249863d1d26047c75090070cc60efc089825f159206fa082c0971d263a8433183bf04be008a07ec5e7012e003407e84b904b2033c21c8cfb1d4103f604b825f01fa057480385a7092618f42bf81b102262b24082824325ce0d2c1718115209206d2082c097001a055c13040fd818606c42e240458c7a24b4803400d8bce00340228718818f06f40fd400d822a025c912800d0e32004c01e89a325cd030e0d8815d012e18f42f590070af615e4061810f018e097c0898fe1090a03f401e92e7000a052c29090e681fb0574803810f018e17ac04b825f022608ac2bc8485110e030c7f081150af606c45e7814b25ce020c0d481b4818f057480380c30af206c417a811310222a42061c15d200e15ec24980c30bd606c404b80c717f23a8c1de8ee50932043c162811312ea03f42c889f3007a07ec0b38104818f057480385790af6124c06185eb0362025c0878113018e14942948521058a06ec4f5822b15222a0c0e381c1007a0a8408241c1812e0574803810f0226031c29481bb04563a820ddc5eb001e22a412f85770b260c220d8c1bb0bd606c40ae8097200e164c12f86568377043c30181b102ba025c249863d0cc614a429084b5038a4a44803838b037e15fc2dd81bb14ca250a0dfc581134e06f600989168377044c7f0814a8363057404b849307b21bcc75092250cc607149489007155206fc0fd86e9029505760d8815d0c5645a408782bb01fa3a820dcc2b9056e025c120828305521da20dad32d05e906c60ae82bb05720adc04b84930c7a351c75084b70126198c0fd415d82ba0ae415d81b100ea008c115873907660adc04b8c9f011906c604b815d05720adc799884882bb0ae415b8097008e05720abc0411d4104b67018260823f0ec4750411b91ca10241354105813a06ac17a809f000237dc6f08c4f1bf63384104843b12cd03fe4aa819312f103865b58d40813f236446a401989b234ba00bc5451499002e00c9391000e491c005854523822932005c0070032005c0058097100e195c295400b8032005c0038595005e178c31d809f0c1216f42c792690456055c005819914d24b245b580e0801729cc31d80070b1e49a400c8351002e16541158d07044e029c00540e1852a24fa04fc019002e001c9c88a730c763d9c302858f0cde49a41a5822b001714ac0964007813e00640708a87006e19c42a2866f0b7e005c1a885bd0016)))) (q (q (ReplayFast.packedGroup 6 0x2c0a085bf1eb63a842498025001617ec2d985e30c7616f40218597104200bc2bc84d114320fcc7ca87608087010c921418383060cfc3374183a28605042f19391164e47ca0bfc2c1200d05ee1a292a882eb1e6c0a9416397f214fa0aec15d004a1934324863f0c1e18443bf92af00c214f4980810f02be473c48584dd0a1a203c16787ba82bb05740c5800b0c9a192431f84d702be16e4575415d80161934249800d02ba062c26b815f17f202720aec63d1e6e4a7c7ba84ba813f0c748e38745067e1a54425854d029e476404f40b18d2a102a019c033016101be019902a809b01bc026414b873e1cea039c0730b6e26040a5828d00e6018c51c898b0bbe3bac3ca86e7126a083c4ec821300aa4a4402c414b800601cc03185830b6e27fc4c581df13020a0449a879505261b9c0a5821282ab18e4138414b806a38e2096c2c70fcd01ce001812d02ba18e4039809704c901ce010812d00e605540a58a511452062c03183a3099638340c989fe82bb04b40398155029605fc52880af00c605740b18175086a0d820bac5e702c62e4c27a416384320ab20aec12d00e605540a5817f14a202842db806307ea160c12b8097180221849f393c1144505562c1807500f6228c3fe88a70cce145c13687c2829704b403183f50b064e44051c073029605542f380a30535055670185e70166261c3048087043e086401c867e8297380c2f389c51af6086460082610e72482427a4073a4b211042a0807319c6294497f80b2825b037c096414783064dea096c021012e14ac9cf406380c604b40af85c3147904b62df81a315c5018e0318a0e80df01bc024406380c616fc0a38a3707be0d0c096814b0091051e012815f00c31bdc29e806080c7051c0318a0f02aa16fc51b415593da195450e85dd02aa07dc5294155943a177453888ad0b722fda031c14702aa057c2f289ff146e1a642dc8a390c7e472c3e387d10e4a04fc2eb88ad0a1207ac2f78cad00c5051e0a381558b7e283a0a3c15502be19140a3809a82ab055404d8a37256204b6096898a82ab16fc01289a5153e2b6c2d98adf0c7e3fd4149892e82a7077c04e4147863e481415b834b0b7225ac97c411b843e027207ac0f5046e08e45ea40f5975608cc5d640e185b616ba062cb2f12e607c453a40bf804a474204fc153029e00440ae40738bce021c844407185ea04040d5809f01c101ae09f8a27147a27dc55a8994806700cc05f807100e6225407a806b06ae026c09688ab10360d5408d407380e202fc07a80c5028d01c605f813f1d821e943c78ed90736351c019807300e22a746cb411b801a227a05fc84101ea01ac1ab809b00db0094005403381ea01ac1ab809b0efe33cc2a190932562054c0198faf02a901ae05f80f5023601ac41580f512de01b205fc06b017e03d208dc3df00d6216c320864901e902fe2d9806da3962112035c82b00d61f1c3d188411d8204fa035c06d00d623ec07a406b939203d4035802500de02fc017879b231902fe19d8eef063a16d46e2837505ca046a037c02513920cec2f18eef054e0884996887f02ea3cfc6bd87e10b2a02fa036c7c702c600943e380d90d8601bc036851702c2063c0b3c10f00b1058e385806f00e2208c5358826828f43a47668ec081eb058c07a880d109e16f43ff806d02ce211411e884081eb008407a81ad028e01bc039806d107220ac0c588350922064c27940f5835a03d4288883881eb4c04037807301ea1b047b8817b1b0220d20bdc1ad107103d60d68163107201bc036817b02c203d40c687f682f701bc039806d02c206240bd829709e105ee4279291106a1dcc38987a9109e18e403888231dee209c18f8f03106223cc0bd41ad909e051c3bf882b02ca369c0c986c90e4637646eb419ba48213dc8e0417b828e20ac6d38841004a062a0b3c5b7109d058e0a3882a82ab01bc03882d91b8103d628d806f00da058c07a8058828f000c427412d8bbe051c0e7812d065a0e6c0e6812d013a351c5a992370ca6195449a879b1255051e2ef8253025b145c0c5411b867a173c869410d8c7a23f45f940c78a461db201bcaad03262c32010c00d012e124c31e80370006031c3318021133e098c2de870f04b1008601b8f23001a008407cc4711d4100f607c88e5080609aa010c037007a19bc2f7809724aa1afc02d884b046a031c791800326020034249863d073612d407480ad231a06b40988021062e44ec8578f4f042a298c0af86290552024c14487ad051d024e36685f1040e08243768a49065d00f601b85bd007a024c750403d806e00f433586bf012e016c2af884b018e198c2a58bc107ae3932063c0970abe016c40382b28127003401b808388e23c8a01ecf23042e19c43748ea0806f00342498097006e026c2af803d0c7a0bc4096403d81f6020a01bc851007a024c01083c3056a00dc154809709260434425888d15a602ca01bc03d012600841e182b5018e124c08d8037012e04340858023028e223405983ed0991051e1a6822102b900de2f3803d018e024c010811b07860ad4052842b006e025c8ae40378042046c0858023012e17ac70c83b7006e097480384c722f9046e04b8493002a4d9c268866322bd03ee04b91c7067e15142a6854b24aa212c14f888d033e4352063c093007a01d401083c302364e3c04680cd21aa01d401e80930042) (ReplayFast.packedGroup 6 0xb9a054c13304350076062801d0c46034c07980a90176189c06280d505c60dcc08a810f003a197c31d86390c7a0fc41f584c700fe0a9c2b281df1ece23f45de88010ff621cc0e88bd081e702a405d8627018a03541718373021e007432f86390c7a03cc1f584c726aa159447e8b4e81e7031400e862301a5035605d80a906ce043c31e81010435034e30285b0818b02ec054863b05b603141958bae818b02ec16d80c5023202a431d863901a60a9c0868b8b0e1214fa069c5b9003903160b380bb81e602a606288550c4e18e4054827d04f64be2054c1091ede02a49779061021e18ec0ef863905ea4f445ac8b9b020602ea00ec0d501a60074084865f0c7618e431e86ef0c0a17140ef84111ffa086c0988fc305ea4a7429f8a4f17162dac6b240d997162dd206ac01d01b203dc31c81090c76077c5ac93d105ea2e2c05d80fb01aa2e6c081c12117e503ee3138f9905c6026a07bc1090c76189c31c82ab03be002c30b8b8b00f2476c4598baa81b3036408780f3a7120aac30b40d9821e0316084863b0c7218f40ef82ef175e02c603b8b8a803b09ec10181ff0026007416d863d0436043c081407f834601fc0d7858302bd01fe5528a1900fe18cc61280b102ba1f1c0ca87868163286461289d30c820654456407f80fe0014509407f943218cc61283df02ba1f245528a930f7d01de03f807700be057405887c680ef01dc061c06d00bd01de03f80770316133406140778016017c03f8a2b13fa01dc08789128187002c02f80d900ee280a058ca9d02d502669c880d680ff017c03f854324b20d442f285270efe42446bd908880ff01fc3bf8327013200941ef89dd146e263c51086410ca604f204cc77f064e01fc0ae87c7256247b431986ca80ff017c005802500fe1ff49db83b880ff179c02f92590a86380c3048cf30cd601fa02fc00b0135016e2b78573166d00be19f8dd7005e067c19f93b1063a471c337884b01d900be947802f0042027a017c003067e4e0c04f8dd70d7214ac0cb81050961002e005804d00b5002e02d806d00b616fc02d809900be0504061802f0c764e440798f5b064e1a6406285b301622bb42f786470f9a1e7400580fb246d002e193923701ee04fc00586dd12fd03ee48d80f78bb604fa062c6990c8a2c7c48789ad0bb622c2061c5e90a4e14f467983650acd026602d802500b600bc02f80990b6601b434c8a7123da240a04cc09900b5017e0a1805b823603ec01780f707ea018c329863300b6057402487c70316142c061405b80be00bc08d810b01ee0fd403183df14f6016c1ef8645023a0da432387c70eb2044202fc0f700be016e02d816301ed017e08d80fb005e03dc1fa80630ca618cc54e805f02ba01243e380c38fae1e1a02fc0c3013a00bc08d817b021603dc10180fb07be05041fa80630ca6185c1558b1d00be021c06286ed0fae2172062ca9d031613344de8902818700bc08d817b0216080c07d814107be3eb40ef904719b6185c78e819f22c214ac06193150cd605241f08c11018a2dda0a4d1570315046e03080f682231c44516410b8b7203da07dc09f238e152c19f93b10a9a0a7c18e8379005e212c44680cd0cde046c07d86b90c8a04160d092ea81ef2cb407b85f922c214fa07bc0f7165a1c1c19f81410bf217fc05840f792de2cb2079c689085d02c63378673068d00be2a280b11cb60f7c34a802f108603cc291876d0c4a07a42808671068e456478e40f39cb60f7c017869513ba190417d877f031624948c482b5145902c601780b102a500be31d83950d2a47ec2a28a4d016200bc84a86f925ed001e6eb92f7061a20ea002c005004a03cc2ca800681e716f402680050b6644d4063c2ef0002026c063407185524e9a002c0710bd6025c9c88147000a097c055c087053500162f5809704be4e4400280ab0c0a2c9a06dc5490ce1035e33781f90c1101c606b802f0b7a0134012800d021e01c206bc5bd009a0bbc2f585b30b7e32bc06b80db2786428c00240db8b7e009401785bd0b6600040ce893f0002293c0f88a5d14ce120c13f40d78b6627a410085bd009a0bbc0178001018f293c046c93f03e2278a029caa32616004c04680e6809b01346eb804d0c76031c1f1881100da0c841a2833f0b7e014c2de8959020a0bc40ed81d90b22093a026c8110c2e0084012863b262a0a9c19085eb0a563c7404380e70b7a3d7c0264053a5c23eb4029400b827e26442ed80d7004a04fc32888ad00162bb206bc0250a2e036a056c6531d21028e9c88639012e26ac05140438bc602640218521060e4dd2021c099004a002c04d85bd10a2178c02180ad076e03da056c493004a002c2d985bf008616f49c8809907e602b436c8a3b1042491425a83b907a502b62df93910b660fcc08892f501320094005809b09260bbc75083c71b8e4634056810b004649140a486770ada0a8a021c4930c763cdc6a4804303ca3a8204cc4930132060c2c783bd0b6616f43bc80f304ae0f041e38091004a18ec06b800b2722239c35f918d1d264c9c40f81470c2e3d9c0cf8df90262156461d8c1910ce100449740d783060ef42d9809904ae009400580ac8133060c1de83c10c7602642f18183078216f42c783bd0b661de4079863b096a419c1db84b303e6207c1e380910c2e0aac0cf8199127a035a0c1c6bf004a060c2fd809f25da)) (q (ReplayFast.packedGroup 6 0xe4205dc0091ec902c600488da8153002411140a78012296a04dc0091eed021600486fc80e700246ed406f80120a62031c00925950186004917880bb00247a040578012070a02ac0090cd100ee004862e8073004c00a8580805b002416a862e805700b40128a37005601cc51e402b807200ac04e81cd063228742ee8252805700e41ef802d005605f402c4039805a009451b402b80c6015401580ef10ee00b2015c02d0a9e00ec51e824d09ba00e44ff86470f9e1a1c0c6802b0249015601d8119005a153c01c81ed13fe28f40c6824d09ba191c3e78687024500ee08c80391e460bb4016803913fe063408c893500aa009451b81d7064e28a40f683a309a61ad2016c02d0b7a01cc51b402d947a1aec01c9235013604fc92e815d0f8e1e1c01685d7000a28da01cc003001628f2019c00917fd00b609f85db131500ae02a89348053177c69e4027839e4bc200ec00900ee026c1a58671056e19bc3838185003a027401386bd245e008478f80a6804f0024290917907d10076004834b0ce206149db866f1bde17ec38382b70bca1e6c3558219230a021469183b300124edc15b86bd245e029c0e4802280130314004865d0cc2009c014863b03be00e463a801d1f86039a014c02b07c200a40138009003a18ec33086390cba2ef45c58fc304c100ae0148027001204c4004801d0c76198431c863d0cba1cd4080826101b100a631e8076804f009c01480090c7a00ac10d80dd268100ae004841317d62fcc5f8865f0cc218f432e80a91736155c51584a90252045a014cbf100562fb40148bf280572fc403f802b07ee2faa015c0090cbe18ec31e865d00760f241e783892146115a013cbf10012197c2b5876f17e6158c068847d0e7a2f5c0148bed07fa009c03f80010b72056a014c00901d210445f5840300fd009e00480d1003a2f7c5f880c90a9e11841fe848d0ea602a437f9053188e2eba004c01d0cba1824004866b005602c43138639004e4be402b4027803a00ac5f080b11792099c5a280c10176009c1fa863b0c7a0d5c14e86fb1fa24b7438b805d00522ecc08c82e716f900ae313802b0cc20c540138009003a197c32e93910a8a018433781470bfa01bc016837906ea35ec22b8033021e01240694033801218e41789389133500b6004854500de009c01580b1005a0fd400e86270c724be45a182ef094e2fc45ef8b8f00022fb45f7845f04d205bc01940d3816218ec31c863d03be14fc5c580e300b2133c5de406f882e002400e865d0c1211f42f7802b016218ec31386610c7218f403b866b085e0c5439c919501c609644bd897d17161682015c009263e009c069802b0cbe18ec31e865d01aa02c4071839b0056085400e863d0cba18242f7807700dd035639c900d08ae2eda037c63b0c7225f43d6897a805700240c0865f0c76189c3308625018a19ac189802b01e60074330865d167a0964037402b81c21984004865d018a19ac0c0801d01ea0964015806f175900ae00481810cc2189c189802b01aa03da015c0290056041c5ba40d5803a198432e82590162038c01383f50cbe18e431e8b4b01aa0104854856b00de24fc5a98bbc81ef02c4071802707ea2f245e18269175200ac11890da81eb198431383130cbe18ec31280f3a08e13fc3f640e1804e034e0168414818b007432e86088163009c00e86610cba18242dc9073195e25ac12c806f05b62eba037c63b0c7218f4058405785de2fa2016c4c70011009e02b802700fe00b420084091811015e013807f005a007432e860901d24ea2016c02700fe007432e8609169a0ff42018b4901d22d1a013cb4f0012131c605807f07fe303a004c02700122d3a013c009003a19743048625094e009c6078057003a18e403f91bf081a2f9460a8bf3180a118c17880e1005a0b645e8806f17f500ce105803280df05cc134820b00dd02ee00e8bc904162f82013c009181e00740879389094e002431280bb00fe13248a880270a76067c41440bb803a197430480090c4a015e2028c0501d21322013cc1508c60464097812b174a2e14246902925ad002600e80270012129c0648b40804f009c1f08b82804f037431e80572592009a02bc12b17e1009e00e865f0c76198431c863d0cba3e6c9438bf117764a7413082f504ea2e2a004c65f0ac618f40048b5101e60f8459c8101003a04ac0938828801303d4204807f00ae1544062874f0ea23f447ea86d1001204649cb92d7004e02ec095812f16e502ee0b68574804f197c330863d0cba045c5f5812702750026204807f003a18f431284c907c200245ef821b273203747cd802d01a62eba004c01d0812197430486610c720bd417880e105860b641bc802701762de40048b76804f102403f80e3004e0f6a02bc01d0812197430486390c7a18945f3805717ea132417883e101c20b0c0898b8717a63e6c0d38bbe80af102403f85b901ee2fd408c801d17ce197409582e5170e32bc014805717a503de31c90cf17e903d600e863906ae03d45f38bf505ea0bbc09782d9174e0d645fe40f586ae197c2b180f38aa20542062c55108c618ec31e848d09160fd4204840308624e1a013c029004e00ac5ba80c516b5038e07180f3167a082c5d440f3841a2cfa071c01d16822eb41048bc481ab007407a8b6116b608c45af40d3841a4c4a062c13501c502ee31d863d0256) (q (ReplayFast.packedGroup 6 0x6c08a802f006e00cc06480d101a619543814033805e037c0588077013a03fc5b3401b8016177400781170ade037c0c580d10a2a2472007c5f90e0e00cc2d9800f067e006c2db800b022a47ec09f802b0ae243a43c587a101b2044410e401b801e16dc017400f8bf2003c2d9801b0bce182201bc0df01c5006e2dc801b0b6e077c00781151c6217e472391a9001600cc07a8707064a1f9c2cc80df00fe00fc02790a319de1824720813f0cc6119408985f721d21c6c3ca86e7042243e401b867704f203dc71d4037a14633bc5d88de102d236cc07280e3006e452c21b8e3e807f16dc08a803303be003c06f807f0b6e39040e981130b5a31da00dc5b705de0b64383400f8b7217e48fd9391001e16cc2db91a9001600cc06f80f30e0e00ac329807f051a0c940968e031ece03d408a8f3b074201ba007c07f0066037c007801b00f6216401585b70b66036c09f80e100160f342418ede80671c1c01f827d0066179409687e701be16dc02e82a9012e1aac54e85b300161ff4059847508a609b409f405d8e0e00fc01985f900ba0d8c97791fb043101762db80df0bca1aac54e85b3008f002c08a87b6807f17942fc8608806717942fc860900ea1c1c3f3827d019e2232012c021063e179c019803f04b20a340238025064a04fc002810900b900fe0238025064a073409f800502121944017803e80df3c4c06a403f8016459c54e80370fd200fa023c06f00470c7c00287fd0f36411c39c80950102008c044804708a501be09f80050016175c18f802f0f3600ac3298025006642b41469167153a01ba026c58322ce194c54e87bf0f761d6c1d1804d145500ce0198025027e001400585d70f3603bc038403f807e28aa019c005021200cc146813f004a0c9402ec02f0ca246a4071805c80e300bc00291a900660a3409f865100df0c9402ecf1301a5015608b8053811a0002019c13f0ca20094192802f006601fc0298005001646a4084857101c600dc1d087ba80a70094019807f064a1e6c01580ef005e04fc3288005023a002c8d485d70f7e1d6c0c5804da352002c945803f9a7a27f201bc0371d320352019c5b912d6001403c8025063e00bc2f38061069e182401f8def039a00d409f800b0bae46a4328832506960bbc0008c77023234f404e40258bce0c7c053802b0ca600cc08380250016309c09f80bf0ae2042c3dd403f827e001400585710bae194445b8021153900be026802f0bce0a9c30485f90b8900be017813e806b032c17b402f809a002c19082a70bce00bc30485ef007e3c7401a8070807f0a9c01785e70c1200fc057847b00a601741be805505b20bc202ec02f007e0c8402a806f1e7d015615385e70c12013400585ef0b72045c190810f015623ac0644053864201342f3932d036e015441981a90272105422683bb12b500fe15385e70c1220441a3932d007e0a140768d44807f0134005802f06420a9c2f38811068e4cb40c4851d0d8e256412e803f0e7201f4625805500ba148c08d8160805f45841538121005e0df498b82a7005e0df40908325009a002c2f785b9022e15c417290d501a203241fd80aa805f179c153802f033e014a017c12102f2179c1538811005e37ba01ac215016d00be1458321014a06940668035005e279407380fc82434cb40db8121033e00bc02482f082434cb415385e700a70c840178052823b001409f800b0a520f643cd80ef04d9002e0058a4a80b7002c02d408d80160232035c00b00d502fe00580be81ff002c07f4037801600da08dc00b02ad0466005819c822f002c527411580162e2a089c00b12bd044600592de821b002c4ce410b80161c32084c00b23a1041e0058998820b002c4ab410380162522080c00b244d03ee00585c881ef002c41240f58016172a079c00b165103be005923e81c7002c91040e18016226a06ec00b10a1036e00588ae81b3002c51340d580162ab2069c00b1411034600589f68193002c4f140c3801628ca058c00b129902b600589948157002c49f409d8016255203bc00b128d017e1a58671030a1c1c15b831f2186001403084fb033602c40a7401d801601b42e4400b8186017c03b800b003a02b429285430156027419481de815749643bf85e50136338c10c80ab064502b60c58077004202b205ac88301b602ca056c05f02ba1f2403b8633016a00ac056804300ee002c4d9852901a502d603b800b0a4226c404e804302ea0342045c52b00a90176284805c809717b40c8403582f240d44fc402781be059400184cb13fa16f451680df01ba2a740ef83f51006177c1498d770dca1c7c0138cad006900c60ef939107ea037c94885b7028e349c5128ed107e6006c00f80c107264aac00380b3005602d432980d5009603242298a550efa053c01e80cf18be1bb433c84c701ba099c105808b18ca213401840c98b6e037c54e81df0192036406e8165099628b440e8f3a81bb18c4265879e81b307447288c99040e418475940c987ea03240f886b1120e0e7c51640d58b6e28940ef80d51d1238ac3cf83a3073e288452a864a81ab28940ef80d5017a388c2018e2881ab037c06a8165099628ba06ac3f501be059440184cb117e28b2069c01d01a30c8c04d40c98e76052c46f408f811e032472783f91ca903261fe84031c9500260d9841500fd001e0048006818b00243ae40c18012) (ReplayFast.packedGroup 6 0x50012000c000800f12ba001c899400580060004004879b000a003400780df0b7e170c07a81df022e038c005811505de15bc5d888b68013002400985bd00220c940158653001a001400780df148e18d40b2899100522812004c0130b8601fc00285bd03be003c0018a25000200441a78325001a037c00485ef0c0a00541ea80e92172055400f82af1e463f5c12880f102623a8401e801b051208942b98643059a193c2ce40158026000c0068fd71e46002409880130006004430285c300fe00142de81df001e2894192802b0ca6003406f80930d9a0b243eb801c8013004c336852d0b8601fc2de8003000200441a78325000a003400780df002e18c405e84810172145c1ae87230f0a156c2ae83fd08063c8c7eb80190012092c0a780150c523f9409b8064802b004c001800d1fae3c8c2e1800100220d340028f6f026a0052004ce070272002200cc32506ba1c84382864302aa0abc16640178cda131c00985c300fe00142de81df001e000c512800d0b360bb4047807f0d9a1bbc09b8015a26e1822009c011001e00340018287006d0046338802b0ca600140018001001e037c00b8019002619bc9558a310cce005408b80ef0022002c07d804307b1005633386012722004c0068003000a003c2e182731fae077c03f80210046023c1ea8f4d07e600c46918015172602442d482dd19e205646da402380fe349c1e481fd12121b32010c5c300fe199c9c882730c02004c296800d000a003c06f86310902064c0108d27079207f422b845101961f4c31440218026001406f8631001a12040c9866704e618dc54e85c300fe000c7eb802b0ca600841ea8f4d0062348c4d985a91efe0bfc2418964804306cc7f28139026e27ea00cc0170006003c00c862d004e3c8c001800f00a9004609f80df153a0014008401980060004337913b098600ea00bc00d0006003c27d8181005e009c2de803680270514006c0050006027c0004003801e01b400980031f0a1712001c00d002e02ec009800500da003c19185c5056e005c009800500da003c06f81550005005e09f80df001e001403680130cda19bc1a5800d22860c8c04d807f002e00844d9852d064a008c32880190902007405c860d06ba263c4f8851f0e3d006632881df00fe4a440d588ed172e3a6455b865100b223b400c40238ca2037c002806d002619bc1a5800d22860c8c04d802113660c9431a801d2511008654e890114e100763188d3d0901005e08b800b0206038c01a4013800a01b400780df0b86045c09f800b022a004c337914325120c94082810104760432009c00500da170c08a800b027e003400785ef017626a410a801306460d2c8e09215030a375c01740138b8604fc002806d001604542f789a9001a02ec18e8110801b00140368509001a170c0234011807e002a001c07f0b8a000c79182e90356005c7f2806900ce3e540508013002200e48388177029a019200bc1df00450036006800f27220fcc03685c500e63c8a006c06d001a003c010801700fe1714002806d01be1884012400d801e01b40108017005601fc06f852b0926007433785ef001a00cc01681c4806704fc005889701b100363158039008a003200ec021002e037c295810f003a0014333800f14e601b401792410cc619ac4c180330c5619ec0228ea0806b1f6406c4033800a079c80382d1038a01aa00ec021002e00ac03f866701be19c48c1801d0a56124c042401d8ce20c9472d800500da003c06f8c010066045c005805b003a0132019ce5b000a01b406f8025a522077c0fa81ab004718a402886cc802f199c0cd8016804300846eb854523f613e41cb80a88043003c768939100da49842178445002a00362e2929100ce0022002c00d0002001401185c6800b0034000806101be00842958dd7001a000403080df004214ac4ae92ab00660c7c00285e7001e0d3c01280b31c06170c01a807f000e0f240d9400d800a003c06f813f0ca2012408b800b0bae00344ae804101c6010c912810b11f10106002800b01ba148c2f3804101ae021c2f7929d0fea115a021c39b11f10036002800d01be0124005813f01de4a240e6804f0c0a012c0438042809f01242f380dd0131003606f85e7001a025c04540498b86017c02480050bce003c06f800d012e29cc9cf87fd0372028c0aa91330a55010e04b87fd048101064ae83510169001e1f98ed10726001a017c14f0dd603ac017403f822a4a22019c005063e1ff2000c001023e00042e1807f008600cc2de800f1e4600fc0a384e7009e014c0a08131025e06cc89b8063079e0104488860880a7020c0004043806600042de800f0b8607147eb8171008603e2027c0c125b5010e12580c5207a00e40bf403f84c600ce0018000805f3d8c01d402780ae081200dc0270dd900060078a25001e045c000802f0065000600d800f022e04fc2b980dd011a032406880ad02220ac42ed800105de00fc02185ef0cd6202c6eb811a808719b433885ef057d00fe2f2866d0cde19cc0c3836716c9006e06c800f0036178c657803f003600142df807f0086079c007811701860e7c04681111cce165470f403f801e045c00d80050086073468382010b7e01fc0f380df0316023408884831cd500de00780c680670bbc029401b801e045c00591a90bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34846 : (runProg 6 (evenMask 217) (s34846,get4 s34846 0) p34846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h75 h78 h84 h90 h104 h107 h108 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5345 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1827,Z6606,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7450 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z270,Z4476,Z270,Z270⟩,⟨(R u71 Z1167 71),Z5524,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z6835 u108 108),Z2035,Z2035⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4851,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1471 u30 30),Z5725,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2344 u125 125),(R Z6977 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R (R Z5194 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6146,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z7139,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4253 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R (R Z5367 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1898,Z6720,Z1898,Z1898⟩,⟨(R u57 Z2948 57),(R Z7491 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4576 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z5591,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),(R Z6869 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,(R Z7673 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z564,(R Z5062 u84 84),Z564,Z564⟩,⟨(R u126 Z1541 126),Z5772,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z7017 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3616⟩,⟨⟨Z802,Z5247,Z802,Z802⟩,⟨Z1724,Z6326,Z1724,Z1724⟩,⟨(R Z2637 u52 52),Z7298,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4291 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,(R (R Z5398 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1943,Z6768,Z1943,Z1943⟩,⟨(R u57 Z3022 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4784 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),Z5653,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2226 107),(R Z6896 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3451,(R Z7748 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z603 14),(R Z5089 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1585,Z5986,Z1585,Z1585⟩,⟨(R u127 Z2435 127),(R Z7072 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3663⟩,⟨⟨(R u65 Z849 65),Z5287,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z6398,Z1755,Z1755⟩,⟨(R u116 Z2706 116),(R Z7333 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4364,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1128,Z5456,Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R Z6801 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),(R (R Z7557 u104 104) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u75 Z1384 75),(R Z5683 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2267 u43 43),(R Z6936 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3505,(R Z7804 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5138 u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6058,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z7091 u108 108),Z2484,Z2484⟩,Z3715⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1789 u43 43),Z6498,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2792 62),(R Z7401 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4176 u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5350 u26 26) u90 90),Z973,Z973⟩,⟨Z1836,(R Z6634 u104 104),Z1836,Z1836⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7462,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z292,Z4488,Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5528 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),(R (R Z6843 u28 28) u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3339,(R Z7608 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u75 Z522 75),Z4861,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1479,Z5732,Z1479,Z1479⟩,⟨Z2348,(R Z6992 u28 28),Z2348,Z2348⟩,Z3589⟩,⟨⟨Z758,(R (R Z5198 u26 26) u90 90),Z758,Z758⟩,⟨(R u65 Z1692 65),Z6233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u52 52),(R Z7148 u108 108),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4260 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),(R (R Z5374 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6726 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7496 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z5598,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2151,(R Z6880 u108 108),Z2151,Z2151⟩,⟨Z3386,(R (R Z7692 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u75 Z574 75),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1555,Z5821,Z1555,Z1555⟩,⟨(R u126 Z2391 126),Z7053,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3632⟩,⟨⟨(R Z806 u78 78),Z5252,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1734,Z6350,Z1734,Z1734⟩,⟨(R u116 Z2645 116),(R Z7302 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1112,Z1112⟩,⟨Z1959,Z6779,Z1959,Z1959⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7533,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4788 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5658,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6918,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3456,(R (R Z7755 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z641,(R Z5105 u84 84),Z641,Z641⟩,⟨Z1590,Z6002,Z1590,Z1590⟩,⟨(R u127 Z2443 127),Z7076,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3677⟩,⟨⟨(R u65 Z856 65),(R Z5299 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z6414,Z1759,Z1759⟩,⟨Z2726,(R Z7355 u28 28),Z2726,Z2726⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4408 u117 117),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),Z5465,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6810,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7572,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4822 u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1430,Z5691,Z1430,Z1430⟩,⟨Z2310,Z6940,Z2310,Z2310⟩,⟨Z3517,Z7820,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z5150 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z6078,Z1638,Z1638⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7097 u28 28),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3733⟩,⟨⟨Z917,(R (R Z5329 u26 26) u90 90),Z917,Z917⟩,⟨(R u107 Z1796 107),(R Z6534 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2815 126),(R Z7413 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5356 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u116 Z1854 116),(R Z6678 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2939 57),(R Z7469 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4524,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1187,Z5559,Z1187,Z1187⟩,⟨(R u57 Z2089 57),Z6850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R Z7619 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u75 Z531 75),Z4881,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1490,(R Z5739 u117 117),Z1490,Z1490⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6996 u28 28) u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3595⟩,⟨⟨(R u14 Z773 14),(R (R Z5203 u26 26) u90 90),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1700 65),Z6269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R Z7159 u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4271 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨Z1924,Z6735,Z1924,Z1924⟩,⟨Z2965,(R Z7512 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),Z4704,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5615,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,Z6888,Z2162,Z2162⟩,⟨Z3434,(R Z7707 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u75 Z580 75),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1564,Z5841,Z1564,Z1564⟩,⟨(R (R Z2426 u43 43) u63 63),Z7059,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3642⟩,⟨⟨Z811,Z5261,Z811,Z811⟩,⟨Z1740,(R Z6363 u28 28),Z1740,Z1740⟩,⟨(R Z2665 u123 123),Z7309,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3824⟩⟩,⟨⟨⟨Z153,(R (R Z4308 u26 26) u90 90),Z153,Z153⟩,⟨Z1116,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1116,Z1116⟩,⟨(R Z1971 u104 104),Z6785,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7542 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4793 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1368,Z5665,Z1368,Z1368⟩,⟨Z2256,Z6923,Z2256,Z2256⟩,⟨Z3472,Z7776,Z3472,Z3472⟩⟩,⟨⟨(R Z650 u78 78),(R Z5121 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 Z1597 127),Z6018,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2459,Z7083,Z2459,Z2459⟩,Z3692⟩,⟨⟨Z880,(R (R Z5314 u26 26) u90 90),Z880,Z880⟩,⟨Z1763,(R Z6434 u108 108),Z1763,Z1763⟩,⟨Z2741,Z7364,Z2741,Z2741⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4432,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5471,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z6814 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7582,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z441 14),Z4836,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5698 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2319,Z6951,Z2319,Z2319⟩,⟨Z3524,(R Z7834 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z5170 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,Z6098,Z1646,Z1646⟩,⟨(R u57 Z2512 57),(R Z7114 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩,⟨⟨Z926,(R (R Z5334 u26 26) u90 90),Z926,Z926⟩,⟨(R u107 Z1808 107),(R (R Z6550 u28 28) u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2838,(R Z7434 u28 28),Z2838,Z2838⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5361 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1879,Z6715,Z1879,Z1879⟩,⟨(R u57 Z2943 57),Z7476,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4545,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),(R Z5582 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),(R Z6859 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7637,Z3372,Z3372⟩⟩,⟨⟨Z546,(R Z4899 u117 117),Z546,Z546⟩,⟨(R Z1498 u125 125),Z5761,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2365 62),(R Z7005 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3610⟩,⟨⟨Z790,Z5225,Z790,Z790⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,⟨Z2613,Z7293,Z2613,Z2613⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4283 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z5392 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1930,(R Z6744 u108 108),Z1930,Z1930⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7518 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4761 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R Z5634 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u108 108),Z6892,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3445,(R Z7741 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z589,(R (R (R Z5082 u26 26) u84 84) u90 90),Z589,Z589⟩,⟨(R Z1579 u63 63),Z5958,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2430 127),(R Z7063 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3649⟩,⟨⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z6378,Z1749,Z1749⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7320,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3835⟩⟩,⟨⟨⟨Z163,Z4344,Z163,Z163⟩,⟨Z1124,Z5448,Z1124,Z1124⟩,⟨Z1975,(R Z6789 u108 108),Z1975,Z1975⟩,⟨(R u62 Z3191 62),Z7549,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z387,Z4801,Z387,Z387⟩,⟨(R u75 Z1373 75),Z5670,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2260,(R Z6927 u104 104),Z2260,Z2260⟩,⟨Z3495,Z7786,Z3495,Z3495⟩⟩,⟨⟨(R u14 Z657 14),(R Z5128 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1614,Z6042,Z1614,Z1614⟩,⟨(R Z2475 u64 64),Z7087,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3708⟩,⟨⟨Z897,(R (R Z5319 u26 26) u90 90),Z897,Z897⟩,⟨Z1771,Z6462,Z1771,Z1771⟩,⟨(R u62 Z2780 62),(R Z7384 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4452,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5492,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R Z7590 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z470,Z4843,Z470,Z470⟩,⟨Z1461,Z5711,Z1461,Z1461⟩,⟨Z2330,(R Z6961 u28 28),Z2330,Z2330⟩,Z3546⟩,⟨⟨(R u71 Z739 71),(R Z5176 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),Z6126,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2541 121),(R Z7130 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩,⟨⟨Z940,(R (R Z5340 u26 26) u90 90),Z940,Z940⟩,⟨Z1820,Z6578,Z1820,Z1820⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7446 u28 28),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4140 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5346 u26 26) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1829,(R Z6610 u104 104),Z1829,Z1829⟩,⟨(R u120 Z2908 120),Z7455,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z285,Z4484,Z285,Z285⟩,⟨(R u71 Z1169 71),Z5525,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,(R Z6840 u28 28),Z2041,Z2041⟩,⟨Z3328,(R Z7596 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z490 u90 90),Z4853,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1472 u30 30),Z5727,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2345 u125 125),(R Z6978 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3574⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5195 u26 26) u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u1 Z1666 1),(R Z6150 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z7141 u108 108),Z2560,Z2560⟩,Z3760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4255 u26 26) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1054,(R (R Z5368 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1899,(R Z6721 u28 28),Z1899,Z1899⟩,⟨(R u121 Z2951 121),Z7493,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4624,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),Z5592,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z6871,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R Z7674 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z5066 u84 84),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5775 u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2382 126),(R Z7022 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3618⟩,⟨⟨Z803,Z5248,Z803,Z803⟩,⟨Z1726,(R Z6330 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2640 116),Z7299,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4292 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1105,Z1105⟩,⟨Z1949,(R Z6769 u28 28),Z1949,Z1949⟩,⟨(R u57 Z3033 57),(R (R Z7527 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4785 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5655,Z1341,Z1341⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6897 u108 108),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3452,(R (R Z7749 u28 28) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z609 14),(R Z5092 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u127 Z1586 127),(R Z5990 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2437 127),Z7073,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3668⟩,⟨⟨(R u65 Z851 65),Z5293,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z6402,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7337,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4380,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1129,Z5457,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z6802 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),(R Z7558 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4807,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u123 123),Z5685,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2268,Z6937,Z2268,Z2268⟩,⟨Z3506,(R (R Z7808 u104 104) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5141 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1634,(R Z6062 u28 28),Z1634,Z1634⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7092,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3725⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),(R Z6514 u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7405,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4184 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R (R Z5352 u26 26) u90 90),Z976,Z976⟩,⟨(R Z1844 u52 52),(R Z6638 u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2936 57),(R Z7463 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4492,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1175 71),Z5530,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),(R (R Z6844 u28 28) u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3341,(R Z7613 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z4862,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1484,(R Z5734 u117 117),Z1484,Z1484⟩,⟨(R u62 Z2351 62),(R Z6993 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3591⟩,⟨⟨(R u14 Z769 14),(R (R Z5200 u26 26) u90 90),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u65 Z1694 65),Z6234,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z7152,Z2585,Z2585⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4263 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R (R Z5375 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1921 u117 117),Z6732,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7497 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4659 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z5601,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2157,Z6885,Z2157,Z2157⟩,⟨Z3388,(R Z7694 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u75 Z575 75),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1556,Z5823,Z1556,Z1556⟩,⟨(R Z2396 u78 78),Z7054,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3633⟩,⟨⟨(R Z807 u78 78),(R Z5254 u117 117),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1735,Z6354,Z1735,Z1735⟩,⟨(R u116 Z2646 116),(R Z7303 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R Z5406 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1960,Z6780,Z1960,Z1960⟩,⟨(R (R Z3094 u28 28) u64 64),Z7539,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4789 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5659 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z6919,Z2253,Z2253⟩,⟨Z3458,(R Z7756 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z644,(R (R Z5111 u84 84) u117 117),Z644,Z644⟩,⟨(R u127 Z1592 127),Z6006,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7077 u104 104),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3689⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨Z1760,Z6418,Z1760,Z1760⟩,⟨Z2729,(R Z7356 u28 28),Z2729,Z2729⟩,Z3861⟩⟩,⟨⟨⟨Z194,Z4416,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z6811,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3257 127),(R Z7573 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4826,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1439,Z5693,Z1439,Z1439⟩,⟨Z2313,(R Z6941 u104 104),Z2313,Z2313⟩,⟨Z3519,Z7822,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z5151 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z6082 u104 104),Z1640,Z1640⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7101,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3735⟩,⟨⟨Z921,(R (R Z5330 u26 26) u90 90),Z921,Z921⟩,⟨(R u107 Z1799 107),(R Z6538 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2816 126),Z7417,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3985 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5357 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),(R Z6686 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2940 57),(R Z7470 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4528,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5561,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6856,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3355,Z7622,Z3355,Z3355⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z4883,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1495 u125 125),Z5741,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2360 62),(R (R Z6997 u28 28) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3596⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1701 65),Z6270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z7160,Z2596,Z2596⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4272 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z5380 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1925,Z6737,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7515,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4716 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1250 57),Z5625,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2171,Z6889,Z2171,Z2171⟩,⟨Z3437,(R Z7708 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z583,(R (R (R Z5078 u26 26) u84 84) u90 90),Z583,Z583⟩,⟨Z1565,Z5845,Z1565,Z1565⟩,⟨(R (R Z2427 u43 43) u63 63),Z7060,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),Z5262,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z6366,Z1743,Z1743⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7310 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3825⟩⟩,⟨⟨⟨Z158,Z4320,Z158,Z158⟩,⟨Z1118,Z5433,Z1118,Z1118⟩,⟨(R Z1972 u104 104),Z6786,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7546,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4794 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z5666,Z1369,Z1369⟩,⟨Z2257,Z6924,Z2257,Z2257⟩,⟨Z3475,(R Z7782 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z651,(R (R Z5123 u84 84) u117 117),Z651,Z651⟩,⟨(R u127 Z1598 127),Z6029,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2461,Z7084,Z2461,Z2461⟩,Z3694⟩,⟨⟨(R Z885 u26 26),(R (R Z5315 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1764,Z6438,Z1764,Z1764⟩,⟨Z2744,(R Z7366 u108 108),Z2744,Z2744⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4440,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5483,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R Z6819 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7584 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z447 14),Z4838,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1445 u84 84),(R Z5703 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2320,Z6953,Z2320,Z2320⟩,⟨Z3525,(R Z7837 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R Z5172 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z6110,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z7122,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩,⟨⟨Z932,(R (R Z5335 u26 26) u90 90),Z932,Z932⟩,⟨(R Z1814 u67 67),(R (R Z6554 u28 28) u108 108),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2848 u56 56),Z7438,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4239 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5363 u26 26) u90 90),Z1046,Z1046⟩,⟨Z1893,Z6716,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z7478,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),Z5587,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6863,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R Z7639 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z557,(R (R (R Z5057 u26 26) u84 84) u90 90),Z557,Z557⟩,⟨(R Z1499 u125 125),Z5763,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7010,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3613⟩,⟨⟨Z791,Z5228,Z791,Z791⟩,⟨Z1712,(R Z6310 u28 28),Z1712,Z1712⟩,⟨Z2632,Z7294,Z2632,Z2632⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4284 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z6764,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4764 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5636,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u108 108),Z6893,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3446,(R Z7742 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1580,Z5966,Z1580,Z1580⟩,⟨(R u107 Z2432 107),(R Z7064 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3651⟩,⟨⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1751,(R Z6382 u104 104),Z1751,Z1751⟩,⟨(R u116 Z2700 116),(R Z7322 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3837⟩⟩,⟨⟨⟨Z164,Z4347,Z164,Z164⟩,⟨Z1125,Z5449,Z1125,Z1125⟩,⟨(R Z1976 u104 104),(R Z6796 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7552 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4802,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u75 Z1375 75),Z5680,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2261,(R Z6928 u108 108),Z2261,Z2261⟩,⟨Z3498,(R Z7798 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z663 14),(R Z5131 u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6046,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z7088,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3710⟩,⟨⟨Z909,(R (R Z5320 u26 26) u90 90),Z909,Z909⟩,⟨Z1777,Z6470,Z1777,Z1777⟩,⟨(R u62 Z2781 62),Z7385,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5494,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6832,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,(R Z7591 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z481,(R Z4845 u117 117),Z481,Z481⟩,⟨Z1464,Z5712,Z1464,Z1464⟩,⟨Z2334,Z6965,Z2334,Z2334⟩,Z3547⟩,⟨⟨(R u71 Z740 71),(R Z5181 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1657 u128 128),(R Z6130 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2542 121),(R Z7131 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z943,(R (R Z5341 u26 26) u90 90),Z943,Z943⟩,⟨Z1822,(R Z6586 u108 108),Z1822,Z1822⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7447 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4144 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R (R Z5347 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1831,(R Z6614 u108 108),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7458,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z286,Z4485,Z286,Z286⟩,⟨(R u71 Z1171 71),Z5526,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,(R Z6841 u28 28),Z2048,Z2048⟩,⟨Z3333,Z7599,Z3333,Z3333⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4857,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1475,(R Z5728 u117 117),Z1475,Z1475⟩,⟨(R Z2346 u125 125),Z6986,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3575⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5196 u26 26) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u1 Z1672 1),(R Z6154 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),Z7146,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R (R Z4256 u26 26) u90 90),Z35,Z35⟩,⟨Z1070,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1070,Z1070⟩,⟨Z1902,Z6723,Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z7494,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4632,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z5593,Z1222,Z1222⟩,⟨Z2136,Z6873,Z2136,Z2136⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨(R Z572 u28 28),(R Z5067 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z7023 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨Z804,Z5250,Z804,Z804⟩,⟨Z1727,(R Z6334 u108 108),Z1727,Z1727⟩,⟨(R u116 Z2642 116),Z7300,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4295 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R (R Z5401 u26 26) u90 90),Z1107,Z1107⟩,⟨Z1955,Z6770,Z1955,Z1955⟩,⟨Z3071,(R Z7528 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4786 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,Z5656,Z1352,Z1352⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6898,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3454,(R (R Z7750 u28 28) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z615,(R Z5095 u84 84),Z615,Z615⟩,⟨(R u127 Z1588 127),Z5994,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7074,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3670⟩,⟨⟨(R u65 Z853 65),(R Z5294 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z6406,Z1757,Z1757⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7347,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4392,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),Z5458,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),(R Z7568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4808,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1426,Z5688,Z1426,Z1426⟩,⟨Z2295,Z6938,Z2295,Z2295⟩,⟨Z3509,(R Z7818 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z5142 u84 84),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1635,Z6070,Z1635,Z1635⟩,⟨(R (R Z2503 u108 108) u128 128),Z7094,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3727⟩,⟨⟨(R Z915 u90 90),(R (R Z5327 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1791 u43 43),(R Z6518 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7408,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4191 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5353 u26 26) u90 90),Z982,Z982⟩,⟨(R u116 Z1847 116),(R Z6654 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2937 57),(R Z7464 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4500 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,⟨(R Z2055 u56 56),(R Z6845 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3351,(R Z7614 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z4864 u117 117),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1485,Z5736,Z1485,Z1485⟩,⟨(R u62 Z2354 62),(R Z6994 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3593⟩,⟨⟨(R u14 Z770 14),(R (R Z5201 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1695 65),Z6238,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2586 u52 52),(R Z7154 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4264 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R (R Z5376 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1922 u117 117),Z6733,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),Z7506,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4660 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z5606,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,Z6886,Z2159,Z2159⟩,⟨Z3390,(R Z7696 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u75 Z577 75),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1558,(R Z5828 u117 117),Z1558,Z1558⟩,⟨Z2401,Z7055,Z2401,Z2401⟩,Z3635⟩,⟨⟨(R Z808 u78 78),Z5256,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1738,Z6358,Z1738,Z1738⟩,⟨(R u116 Z2649 116),Z7307,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1114,Z1114⟩,⟨Z1968,Z6782,Z1968,Z1968⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7540,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4791 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5661,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2254,Z6920,Z2254,Z2254⟩,⟨Z3469,(R Z7758 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z646 u78 78),(R Z5113 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u127 Z1594 127),(R Z6010 u104 104),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7078 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3690⟩,⟨⟨Z864,(R Z5308 u117 117),Z864,Z864⟩,⟨Z1761,Z6426,Z1761,Z1761⟩,⟨Z2735,(R (R Z7357 u28 28) u104 104),Z2735,Z2735⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4421,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5467,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z6812,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7578 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4832,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5694 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2316,(R Z6942 u108 108),Z2316,Z2316⟩,⟨Z3521,(R (R Z7823 u104 104) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5155 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,(R Z6086 u108 108),Z1643,Z1643⟩,⟨Z2507,Z7107,Z2507,Z2507⟩,Z3737⟩,⟨⟨Z922,(R (R Z5332 u26 26) u90 90),Z922,Z922⟩,⟨(R u107 Z1802 107),(R Z6542 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2818 126),(R Z7419 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3987 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5358 u26 26) u90 90),Z1023,Z1023⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6690 u108 108),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u57 Z2941 57),(R Z7474 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4539 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1199,(R Z5562 u117 117),Z1199,Z1199⟩,⟨(R u121 Z2115 121),Z6857,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R (R Z7623 u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z4885 u117 117),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R Z1496 u125 125),(R Z5743 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2362 62),Z7003,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3606⟩,⟨⟨Z777,(R (R Z5206 u26 26) u90 90),Z777,Z777⟩,⟨(R u65 Z1703 65),Z6271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),(R (R Z7163 u104 104) u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4275 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,(R (R Z5390 u26 26) u90 90),Z1080,Z1080⟩,⟨Z1927,(R Z6738 u28 28),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7516,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R (R (R Z4752 u26 26) u84 84) u90 90),Z334,Z334⟩,⟨(R u57 Z1251 57),Z5627,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2180,Z6890,Z2180,Z2180⟩,⟨Z3439,(R (R Z7723 u104 104) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z584,(R (R (R Z5080 u26 26) u84 84) u90 90),Z584,Z584⟩,⟨Z1574,(R Z5848 u117 117),Z1574,Z1574⟩,⟨(R u107 Z2428 107),Z7061,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3645⟩,⟨⟨(R u1 Z817 1),(R Z5264 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,⟨(R u116 Z2695 116),Z7312,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3830⟩⟩,⟨⟨⟨Z161,Z4332,Z161,Z161⟩,⟨Z1119,Z5444,Z1119,Z1119⟩,⟨(R Z1973 u104 104),Z6787,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7547 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u75 Z1370 75),Z5667,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2258,Z6925,Z2258,Z2258⟩,⟨Z3489,(R Z7783 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z653 14),(R Z5125 u84 84),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1600,Z6030,Z1600,Z1600⟩,⟨Z2463,(R Z7085 u28 28),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z887,(R (R Z5316 u26 26) u90 90),Z887,Z887⟩,⟨Z1765,Z6450,Z1765,Z1765⟩,⟨Z2772,Z7377,Z2772,Z2772⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4441,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5488,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6823,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7588 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u14 Z453 14),Z4839,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5709,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2323,(R Z6954 u104 104),Z2323,Z2323⟩,Z3534⟩,⟨⟨(R u71 Z733 71),(R Z5173 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u128 128),Z6114,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2525 57),(R Z7124 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3750⟩,⟨⟨Z935,(R (R (R Z5336 u26 26) u90 90) u117 117),Z935,Z935⟩,⟨Z1818,(R Z6558 u28 28),Z1818,Z1818⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7444 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4240 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R (R Z5365 u26 26) u90 90),Z1047,Z1047⟩,⟨Z1894,Z6717,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R (R Z7479 u104 104) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4560,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u56 56),Z5588,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6864 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,(R Z7646 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z559,(R Z5058 u84 84),Z559,Z559⟩,⟨(R u126 Z1530 126),Z5768,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7012 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3614⟩,⟨⟨Z794,Z5235,Z794,Z794⟩,⟨Z1714,(R Z6311 u28 28),Z1714,Z1714⟩,⟨(R Z2634 u52 52),Z7295,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4288 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R (R Z5395 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1934,Z6765,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4768 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6894,Z2187,Z2187⟩,⟨Z3447,(R (R Z7743 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z599,Z599⟩,⟨Z1581,Z5974,Z1581,Z1581⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7068,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3658⟩,⟨⟨(R u65 Z845 65),(R Z5273 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1752,(R Z6386 u108 108),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7326,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3839⟩⟩,⟨⟨⟨Z166,Z4352,Z166,Z166⟩,⟨Z1126,Z5452,Z1126,Z1126⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u126 Z3204 126),Z7554,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4803,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u75 Z1379 75),Z5681,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2262,Z6932,Z2262,Z2262⟩,⟨Z3500,(R Z7799 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u14 Z665 14),(R Z5132 u84 84),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6050,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z7089,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3712⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R Z6474 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2789 62),Z7398,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3876⟩⟩,⟨⟨⟨Z247,Z4464,Z247,Z247⟩,⟨(R u71 Z1163 71),Z5521,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6833,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R (R Z7592 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4847,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5713 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,(R Z6966 u104 104),Z2336,Z2336⟩,Z3548⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5188 u84 84) u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1658 u128 128),Z6134,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5342 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1823,Z6590,Z1823,Z1823⟩,⟨(R u127 (R u120 Z2860 120) 127),(R (R Z7448 u28 28) u104 104),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R (R (R Z4125 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4172 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R (R (R Z5348 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨Z1833,Z6626,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7461,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z289,Z4487,Z289,Z289⟩,⟨(R u71 Z1172 71),Z5527,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z6842 u28 28),Z2052,Z2052⟩,⟨Z3337,(R Z7607 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4860,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1476,Z5730,Z1476,Z1476⟩,⟨(R Z2347 u125 125),(R Z6988 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3579⟩,⟨⟨(R u71 Z751 71),(R (R Z5197 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z6158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u52 52),(R Z7147 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4259 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5371 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1919,Z6725,Z1919,Z1919⟩,⟨(R u121 Z2953 121),Z7495,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4636 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z5596,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2149,(R (R Z6874 u104 104) u108 108),Z2149,Z2149⟩,⟨Z3385,(R Z7691 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u75 Z573 75),(R Z5071 u84 84),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z7026,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R Z805 u78 78),Z5251,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1729,Z6338,Z1729,Z1729⟩,⟨(R u116 Z2643 116),Z7301,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4296 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5403 u26 26) u90 90),Z1108,Z1108⟩,⟨Z1957,Z6773,Z1957,Z1957⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7530 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4787 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1359,Z5657,Z1359,Z1359⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6900,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3455,(R (R Z7754 u28 28) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z625,(R Z5100 u84 84),Z625,Z625⟩,⟨(R u127 Z1589 127),Z5998,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2441 127),Z7075,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3674⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z6410 u28 28),Z1758,Z1758⟩,⟨Z2722,(R Z7353 u28 28),Z2722,Z2722⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4396,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1135 7),Z5462,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z6808 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z7570,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4818,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1427,(R Z5689 u117 117),Z1427,Z1427⟩,⟨Z2304,Z6939,Z2304,Z2304⟩,⟨Z3515,(R Z7819 u108 108),Z3515,Z3515⟩⟩,⟨⟨Z705,(R Z5146 u84 84),Z705,Z705⟩,⟨Z1637,Z6074,Z1637,Z1637⟩,⟨(R (R Z2504 u104 104) u128 128),Z7096,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3729⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z6522,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7412,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4192 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5355 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1848,(R (R Z6674 u104 104) u108 108),Z1848,Z1848⟩,⟨(R u57 Z2938 57),Z7468,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4508,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1183,Z5546,Z1183,Z1183⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,⟨Z3352,(R Z7618 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z4866,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1487,Z5738,Z1487,Z1487⟩,⟨(R u62 Z2356 62),(R Z6995 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3594⟩,⟨⟨(R u14 Z771 14),(R (R Z5202 u26 26) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1698 65),(R Z6254 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z7158 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4268 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5377 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z1923 u117 117),Z6734,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7508 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5610,Z1235,Z1235⟩,⟨Z2161,Z6887,Z2161,Z2161⟩,⟨Z3413,Z7699,Z3413,Z3413⟩⟩,⟨⟨(R u75 Z578 75),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1559,Z5838,Z1559,Z1559⟩,⟨(R Z2423 u43 43),(R Z7058 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3641⟩,⟨⟨(R Z810 u78 78),Z5258,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1739,(R Z6362 u28 28),Z1739,Z1739⟩,⟨Z2658,Z7308,Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R (R Z4307 u26 26) u90 90),Z141,Z141⟩,⟨Z1115,(R (R Z5410 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1969,(R Z6783 u28 28),Z1969,Z1969⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7541 u104 104),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4792 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5664,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2255,(R Z6922 u28 28),Z2255,Z2255⟩,⟨Z3471,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z647 u78 78),(R Z5120 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u127 Z1595 127),(R Z6014 u108 108),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2454,Z7082,Z2454,Z2454⟩,Z3691⟩,⟨⟨Z877,(R (R Z5313 u26 26) u90 90),Z877,Z877⟩,⟨Z1762,(R Z6430 u104 104),Z1762,Z1762⟩,⟨Z2740,(R (R Z7358 u28 28) u108 108),Z2740,Z2740⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4424,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5468,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z6813 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7581,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,(R Z4834 u117 117),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),Z5696,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2318,(R Z6949 u28 28),Z2318,Z2318⟩,⟨Z3522,(R (R Z7833 u104 104) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5168 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1644,Z6090,Z1644,Z1644⟩,⟨(R u57 Z2509 57),Z7112,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨Z924,(R (R Z5333 u26 26) u90 90),Z924,Z924⟩,⟨(R u107 Z1805 107),(R Z6546 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,Z7428,Z2825,Z2825⟩,(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1032,Z1032⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u57 Z2942 57),(R Z7475 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4540 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1203,(R Z5573 u117 117),Z1203,Z1203⟩,⟨(R u121 Z2117 121),(R Z6858 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7633 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4887,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R Z1497 u125 125),(R Z5748 u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7004 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3608⟩,⟨⟨Z783,Z5211,Z783,Z783⟩,⟨(R u65 Z1704 65),Z6293,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,(R Z7167 u108 108),Z2611,Z2611⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4276 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5391 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1928,Z6742,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7517 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4755 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),Z5632,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u108 108),(R Z6891 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3443,(R Z7735 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z586,(R (R (R Z5081 u26 26) u84 84) u90 90),Z586,Z586⟩,⟨(R Z1577 u63 63),(R Z5858 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2429,Z7062,Z2429,Z2429⟩,Z3647⟩,⟨⟨(R u1 Z823 1),Z5266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z6374,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7314,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3833⟩⟩,⟨⟨⟨Z162,Z4340,Z162,Z162⟩,⟨Z1123,Z5447,Z1123,Z1123⟩,⟨(R Z1974 u104 104),(R Z6788 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z3181 62),(R Z7548 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4797 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1372,(R Z5668 u117 117),Z1372,Z1372⟩,⟨Z2259,Z6926,Z2259,Z2259⟩,⟨Z3491,Z7784,Z3491,Z3491⟩⟩,⟨⟨(R u14 Z654 14),(R Z5127 u84 84),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1606,Z6038,Z1606,Z1606⟩,⟨Z2472,Z7086,Z2472,Z2472⟩,Z3707⟩,⟨⟨(R Z889 u26 26),(R (R Z5317 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1768,(R Z6454 u28 28),Z1768,Z1768⟩,⟨(R u62 Z2777 62),(R Z7383 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4444,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5489,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6829 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z7589 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z464 u26 26),Z4842,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1447,Z5710,Z1447,Z1447⟩,⟨Z2325,(R Z6955 u108 108),Z2325,Z2325⟩,Z3545⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5174 u84 84) u117 117),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1655 u128 128),Z6118,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),(R Z7128 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3753⟩,⟨⟨Z938,(R (R Z5338 u26 26) u90 90),Z938,Z938⟩,⟨Z1819,(R Z6566 u28 28),Z1819,Z1819⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7445 u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5366 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1897,Z6718,Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z7489,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4575 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5590,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6865 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3378,Z7654,Z3378,Z3378⟩⟩,⟨⟨Z561,(R Z5059 u84 84),Z561,Z561⟩,⟨(R u126 Z1535 126),(R Z5770 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z7016,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3615⟩,⟨⟨Z801,Z5236,Z801,Z801⟩,⟨Z1723,Z6318,Z1723,Z1723⟩,⟨(R Z2635 u52 52),(R Z7297 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4289 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5397 u26 26) u90 90),Z1103,Z1103⟩,⟨Z1937,Z6766,Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R Z7525 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4773,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5648 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u108 108),Z6895,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3449,(R (R Z7744 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u127 Z1583 127),Z5978,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u107 Z2434 107),Z7069,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3661⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1753,Z6390,Z1753,Z1753⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7328 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3840⟩⟩,⟨⟨⟨Z185,(R Z4356 u117 117),Z185,Z185⟩,⟨Z1127,Z5454,Z1127,Z1127⟩,⟨(R u7 Z1981 7),Z6800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),Z7556,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4805,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u75 Z1381 75),Z5682,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R Z2264 u43 43),Z6933,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3501,(R Z7803 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5136 u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6054,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z7090 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3713⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,(R Z6494 u28 28),Z1788,Z1788⟩,⟨(R u62 Z2790 62),Z7400,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4472,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1165 71),Z5522,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2031,(R Z6834 u104 104),Z2031,Z2031⟩,⟨Z3322,(R (R Z7593 u28 28) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z488 u78 78),Z4849,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u30 30),Z5715,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2342 u125 125),Z6976,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550⟩,⟨⟨(R u71 Z745 71),(R (R Z5193 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6138,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5344 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1825,Z6602,Z1825,Z1825⟩,⟨(R u127 Z2868 127),(R (R Z7449 u28 28) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34846 ok34846)
