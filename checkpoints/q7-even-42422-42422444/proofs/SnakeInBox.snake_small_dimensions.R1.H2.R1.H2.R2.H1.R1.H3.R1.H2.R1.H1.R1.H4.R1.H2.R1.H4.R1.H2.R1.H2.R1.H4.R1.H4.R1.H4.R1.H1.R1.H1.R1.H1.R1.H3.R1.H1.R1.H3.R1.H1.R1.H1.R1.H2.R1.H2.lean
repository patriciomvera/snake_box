import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 1044946177512521798) (lf 90117)) (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 1144037459110920264) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 1044949472692011028) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 9371765739143089799212) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 9372026976508780085344) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7969732114849716273178) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 819272) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 1103512764549021776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682645) (lf 6711509016) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 981884780365283382) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643271) (lf 1044943974596919308) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 8781623050071129653290) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1044957173300052048) (lf 1204359)) (node (lf 10846928735012546469922) (lf 17046683688) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 16107962577) (lf 1144030862041055308) (lf 16107962577) (lf 16107962577)) (node (lf 202317723713616) (lf 828752501456273430) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 1450159) (lf 1053936877918847020) (lf 1450159) (lf 1450159)) (node (lf 66526963769417) (lf 1103496267847827476) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521802424) (lf 6125057710773940551712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830836371475) (lf 94560953106456) (lf 47830836371475) (lf 47830836371475)) (node (lf 16644513974) (lf 14227783764) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018337) (lf 1044916486805815308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 8191246171619522560036) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 1035951066443415576) (lf 10805829783) (lf 10805829783)) (node (lf 13222035588) (lf 9150639002936354357302) (lf 13222035588) (lf 13222035588)) (node (lf 9076870067985174806694) (lf 828747003763834900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 7969930285327948841008) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 9060024344) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 116554944118824) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 1053958868151484500) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367650955440) (lf 891813891356016662) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473613) (lf 105562176553024) (lf 3288473613) (lf 3288473613)) (node (lf 62125695639569) (lf 1080958476085919788) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275482) (lf 1103489671985922086) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 7969786161343779700768) (lf 3187075) (lf 3187075))) (node (node (lf 5972959257) (lf 12214255640) (lf 5972959257) (lf 5972959257)) (node (lf 12953510063) (lf 17046683734) (lf 12953510063) (lf 12953510063)) (node (lf 123709890896033) (lf 7969687071156861091852) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440941) (lf 891813892429758502) (lf 3440941) (lf 3440941))) (node (node (lf 53328528744465) (lf 774704904525938716) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120453701) (lf 8634031095177303195712) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164155175485482) (lf 7231871355800711905300) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3318163) (lf 127556637884486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899282961) (lf 136348502523928) (lf 4899282961) (lf 4899282961)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 139646433263702) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 1035944471856726100) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 12885524544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101305051) (lf 134705074077790) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 1044943975939096608) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 1035933474257109016) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526449) (lf 16107044964) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 1044928581433901068) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 1044949473899970598) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453079184) (lf 864776896133988380) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314768067) (lf 128649974612040) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177901) (lf 999900282278887444) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 8191246189211708604484) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 8781587036667273412678) (lf 155659)) (node (lf 55528357437477) (lf 12885426216) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 1080990361923141704) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 1044957169273520148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 81000834017446539126980612) (lf 12885426187) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 8265006130714777223212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348809) (lf 1103469879031496716) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 882806692369694746) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 1144046255204073483) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 16643981384) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658223678075989245982) (lf 5903624713299868942348) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 1044931881579446308) (lf 3293463) (lf 3293463))) (node (node (lf 990879889489084564) (lf 116554944118808) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 1080963973643829302) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1044957168736649228) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440973) (lf 936849889374634032) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1008911876090232872) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430928) (lf 139646433149004) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192107241) (lf 1044925283570057238) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187975) (lf 16107044875) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 954857684774584364) (lf 16040452267) (lf 16040452267)) (node (lf 103971162662587912732344344) (lf 134702523695130) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1941725) (lf 7969732118148251156512) (lf 1941725) (lf 1941725))) (node (node (lf 10256777044239291965458) (lf 4832165912) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1466523) (lf 126458065109076) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315872) (lf 6493929530858903093260) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162407) (lf 7969930278730879074340) (lf 3162407) (lf 3162407))) (node (node (lf 1302683) (lf 1144040757645852696) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 1008911876090298432) (lf 1630279) (lf 1630279)) (node (lf 16108036326) (lf 828750302298767380) (lf 16108036326) (lf 16108036326)) (node (lf 3490135) (lf 8781623053369664536624) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 100064618266648) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 136347495612456) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531272257522516036) (lf 9150593983432754987092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811091) (lf 999900282413105174) (lf 811091) (lf 811091))) (node (node (lf 663569) (lf 128649974579211) (lf 663569) (lf 663569)) (node (lf 91882494649641645491159056) (lf 12214435894) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610379350219) (lf 134705745018918) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 972878685319921696) (lf 3260675) (lf 3260675))) (node (node (lf 85232590831888008332066826) (lf 14227767320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341535) (lf 128657491050586) (lf 17114341535) (lf 17114341535)) (node (lf 1013431976714698912) (lf 7453205258689818394636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919787536) (lf 10469605404) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436416071) (lf 1053947873035206720) (lf 5436416071) (lf 5436416071)) (node (lf 130307900137643) (lf 6494019607249497178132) (lf 130307900137643) (lf 130307900137643)) (node (lf 3440993) (lf 127556906319946) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989886728896516) (lf 10470121500) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 3288703013) (lf 11543429164) (lf 3288703013) (lf 3288703013)) (node (lf 9002984002601856041108) (lf 1144046255204073558) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 8191291199919214952470) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 123151745466379) (lf 1812127763) (lf 1812127763)) (node (lf 1378131176212152338) (lf 123158187999296) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 15101304989) (lf 1103492972534120516) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 1044949473497317408) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 116553870278680) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115221553312) (lf 131956831289446) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542276) (lf 8191147079233580695564) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162439) (lf 7305703380186586021930) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 1035913683047907356) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173196812426) (lf 1008922871206674504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574827) (lf 7453367392674450538516) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441003) (lf 1044946177378304068) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 1044957172628963398) (lf 548883)) (node (lf 94569074278532) (lf 704552) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750395977) (lf 1144042956669141064) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 828750302432985110) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 702640716170477700) (lf 622603) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1008900880974020652) (lf 3288719403) (lf 3288719403)) (node (lf 48934106505241) (lf 1103490769752735756) (lf 48934106505241) (lf 48934106505241)) (node (lf 206716307161176) (lf 127555698114586) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558702747794) (lf 85767007469592) (lf 116558702747794) (lf 116558702747794)) (node (lf 12282290327) (lf 14630469708) (lf 12282290327) (lf 12282290327)) (node (lf 140202699612319) (lf 6493920523659648335884) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 972878685588357156) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 123151745466392) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8634031089679745056822) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 828744804740546580) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 7674728336952530599984) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 116553870278696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1080987063388209228) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 7969741119849947774998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 17046683659) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 94564711579692) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 1103490771094913056) (lf 136354476007636) (lf 136354476007636)) (node (lf 210015244697710) (lf 7231871362397781671968) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 819742003734659206) (lf 136347495235608) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532525) (lf 139652204838996) (lf 532525) (lf 532525)) (node (lf 123710025212121) (lf 7674521151578461880332) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 1044957170347261988) (lf 3309863) (lf 3309863))) (node (node (lf 1826975) (lf 864776894657396764) (lf 1826975) (lf 1826975)) (node (lf 12027736546106405347394) (lf 1144019866924679232) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 972885284000301124) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 116557292929048) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 1053965465221333032) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510599237843) (lf 119853479051350) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007267) (lf 7674728322658879438870) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 119852807847947) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 123157516910646) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066907) (lf 134705745051690) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 819224) (lf 120407194837147) (lf 120407194837147)) (node (lf 2089135) (lf 15033204832) (lf 2089135) (lf 2089135)) (node (lf 6913040483) (lf 1044925282898968588) (lf 6913040483) (lf 6913040483)) (node (lf 3473719) (lf 7674728331454972461094) (lf 3473719) (lf 3473719))) (node (node (lf 106113677893777) (lf 123155772080156) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973352521) (lf 9150593972437638709312) (lf 5973352521) (lf 5973352521)) (node (lf 129207851638955) (lf 7231916391796985692180) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539297) (lf 1071971072872398928) (lf 3539297) (lf 3539297)))) (node (node (node (lf 106507) (lf 100064618266664) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 126455380754476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775720983) (lf 1144034160576069722) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 8781623039076013375510) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1008926169741606923) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 131954281152576) (lf 1466531) (lf 1466531)) (node (lf 53332690034775) (lf 1103512763743715396) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 1071984265401319456) (lf 3211535) (lf 3211535))) (node (node (lf 10477894764999764770828) (lf 126450682888216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 139653681234026) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 909828289194442764) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 972878685991010346) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 1144000075715493916) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 123151745466440) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574767) (lf 1044942875622146068) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244399) (lf 8781587035567761784900) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8191327257303536304202) (lf 1138821)) (node (lf 30239321546787) (lf 15435874344) (lf 30239321546787) (lf 30239321546787)) (node (lf 101553310987325458780586000) (lf 1035944469373550668) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1144046262788341934) (lf 1044923084546768918) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 253969) (lf 704523) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 954857684640301100) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 134705744805900) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775325369) (lf 1044943975536443418) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 85768618082328) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 15704342604) (lf 136902151184567) (lf 136902151184567)) (node (lf 139653010940062) (lf 7453151215494289850380) (lf 139653010940062) (lf 139653010940062)) (node (lf 3326235) (lf 7969876235535350530084) (lf 3326235) (lf 3326235))) (node (node (lf 2080595991) (lf 139646433148952) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 8486511180285328752694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 7674521155976508391444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7674737344151785357360) (lf 3375445) (lf 3375445)))) (node (node (node (lf 172037) (lf 9060319243) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 123151745384488) (lf 2751782949) (lf 2751782949)) (node (lf 14698586323) (lf 1080990361923141708) (lf 14698586323) (lf 14698586323)) (node (lf 132506789224625) (lf 7231916392896497319958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 783713206245867654) (lf 100064618528822) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 35737416605737) (lf 1008900881242652716) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 1103496268921569316) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783967) (lf 1044926383752790048) (lf 17114783967) (lf 17114783967))) (node (node (lf 48930482233367) (lf 94563100622872) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581239) (lf 15435874390) (lf 1581239) (lf 1581239)) (node (lf 123710025179297) (lf 7231817308207136849932) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195179) (lf 7305703377987562766374) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293663) (lf 7084324429206577840156) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356253318) (lf 1080969471202000960) (lf 13356253318) (lf 13356253318)) (node (lf 1630363545429098570) (lf 828752501322055700) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3490139) (lf 909835988728627270) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 9060515864) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 1080992560946429992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330785941) (lf 123152013983830) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 131948912148491) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607889) (lf 131953610063926) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867162) (lf 134703463465030) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 8191237162221244547104) (lf 3211529) (lf 3211529))) (node (node (lf 14698143899) (lf 16643981336) (lf 14698143899) (lf 14698143899)) (node (lf 1144019870683611294) (lf 136354475212896) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 6913024035) (lf 828755799320117260) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 7969885243834116915238) (lf 3506497) (lf 3506497))) (node (node (lf 864779649745649808) (lf 131951865233436) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829174300739) (lf 1144019866924908608) (lf 58829174300739) (lf 58829174300739)) (node (lf 1062978719843958954) (lf 882806691967041556) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3457381) (lf 130857454469230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1155211) (lf 9060401192) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 139649520484396) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 1144037459110953056) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 7231844337501482516506) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1053965465221333003) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 14227767368) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701911) (lf 134705745281094) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 1044926384021225508) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 139646433034264) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 864791188845625398) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 7305793435686459179020) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490121) (lf 7674737340853250474026) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 9371999917527620468764) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920055308) (lf 139646433149000) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438291503) (lf 1044943975133790228) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375473) (lf 1044957172494745668) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 7969930297422576746566) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035922479140667432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 136347495727176) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 8781587009179482718228) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 42334217805837) (lf 954857684640038923) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 864785691555921964) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603593) (lf 1144042956669141092) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 828753601236353050) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 1144037459110920203) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 15435874376) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418591) (lf 134705745428568) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211543) (lf 7231916400593078714404) (lf 3211543) (lf 3211543))) (node (node (lf 121506840682637) (lf 131948912148504) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 1008906378532159542) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643239) (lf 7969903243938975268876) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342667) (lf 1044957170749915178) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1071984268622544976) (lf 1335431)) (node (lf 10847144907794660253730) (lf 1008906378532012072) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15034097808) (lf 123151745466444) (lf 15034097808) (lf 15034097808)) (node (lf 202317723713584) (lf 7231862349700968775702) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647215) (lf 15704580202) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1080958476085723180) (lf 16040468655) (lf 16040468655)) (node (lf 53332287234073) (lf 134702523662358) (lf 53332287234073) (lf 53332287234073)) (node (lf 1121530463204868280) (lf 6493992592248802672672) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10256632915856673923090) (lf 327704) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136352328261814) (lf 119860995244116) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 1044943976207532068) (lf 3277089) (lf 3277089))) (node (node (lf 1319071) (lf 1080987063388209176) (lf 1319071) (lf 1319071)) (node (lf 116561454579844) (lf 9371999931821271629878) (lf 116561454579844) (lf 116561454579844)) (node (lf 136905372803303) (lf 7231817312605183361044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359063) (lf 8191291214212866113584) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 94567060045848) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 123151745466408) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981901281160872082) (lf 1117009263874195540) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1085497268139327664) (lf 909828289865531414) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957261) (lf 9060319304) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 1144008871808630828) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224209946) (lf 1103490771497566246) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 882806692772347936) (lf 3195139) (lf 3195139))) (node (node (lf 10330573015638421454868) (lf 12885426200) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953510047) (lf 123159932829786) (lf 12953510047) (lf 12953510047)) (node (lf 123709622460577) (lf 828750301761896460) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293657) (lf 100066027552796) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964805) (lf 9150539929242110165056) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407546245347) (lf 7305658332095684329492) (lf 131407546245347) (lf 131407546245347)) (node (lf 3342687) (lf 1071965575314260038) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899282969) (lf 139647037456408) (lf 4899282969) (lf 4899282969)) (node (lf 3020251173) (lf 11543314476) (lf 3020251173) (lf 3020251173)) (node (lf 121510330671253) (lf 1144040757645852758) (lf 121510330671253) (lf 121510330671253)) (node (lf 1108019663920054450) (lf 7969903249436533407766) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 1053958868151468043) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 116561118134336) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832853205) (lf 16443572408) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 7969903254934091546656) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 1080969471201902616) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526433) (lf 16643981412) (lf 12953526433) (lf 12953526433)) (node (lf 15772442819) (lf 828759097855049740) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 8781623047872106397734) (lf 3195205) (lf 3195205))) (node (node (lf 1008911880453062800) (lf 8486367050803601473564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119860392116362) (lf 136347495530568) (lf 119860392116362) (lf 119860392116362)) (node (lf 131957302050988) (lf 127555698065428) (lf 131957302050988) (lf 131957302050988)) (node (lf 3457383) (lf 1044943978355015748) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 8191327255104513048646) (lf 286731)) (node (lf 10773096719422698307588) (lf 589864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449731143) (lf 1144040757645852744) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735727) (lf 7969687076654419230742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293082253) (lf 1105992) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 94563100852268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 1103472078054785036) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 891813891624452122) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 85764591550488) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 17046683720) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862875) (lf 6051198665889813790732) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 882806693040783396) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489084556) (lf 1053958868151468056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336097181763) (lf 1144014369366540342) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805324288199) (lf 5903633724897170210836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457357) (lf 972878686393663536) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 105559827677224) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 123152013983820) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 6494001593950499291158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 1433767) (lf 954857685714108460) (lf 1433767) (lf 1433767)) (node (lf 103972048106303450790821912) (lf 1103472079396962336) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16376496348) (lf 1044925284241145888) (lf 16376496348) (lf 16376496348))) (node (node (lf 819742003734659206) (lf 5100601368) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1400987) (lf 128657088397396) (lf 1400987) (lf 1400987)) (node (lf 1585320401457250336) (lf 7231799293808627335180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 1044949473765752868) (lf 3211559) (lf 3211559))) (node (node (lf 14966579355) (lf 1117021358502264856) (lf 14966579355) (lf 14966579355)) (node (lf 47834058006599) (lf 1035933474257174592) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644907238) (lf 7231844334202947633172) (lf 16644907238) (lf 16644907238)) (node (lf 3539287) (lf 891820490707484740) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074117765) (lf 105562176487448) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 119853479051304) (lf 11745468587) (lf 11745468587)) (node (lf 1531272257522515988) (lf 1117009263874310228) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 811059) (lf 127555698081814) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 128652189450312) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645356941328) (lf 116560447045686) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122610379350171) (lf 134702523826218) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033204142090) (lf 704536) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1499311) (lf 131956025983066) (lf 1499311) (lf 1499311)) (node (lf 1013431976446263456) (lf 7674566187574735667212) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309875) (lf 127555698212902) (lf 3309875) (lf 3309875))) (node (node (lf 106113677910173) (lf 116558702215196) (lf 106113677910173) (lf 106113677910173)) (node (lf 5973286983) (lf 1080969471202082880) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962059) (lf 828755799856988180) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473761) (lf 972891881070067792) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1188989886728962052) (lf 954848888546885643) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 26941055082509) (lf 119858310889516) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 1008926170010091610) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 1044949472826228758) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 126452897726550) (lf 3422773267) (lf 3422773267)) (node (lf 1499315) (lf 12885721152) (lf 1499315) (lf 1499315)) (node (lf 14832803997) (lf 1103496271069052996) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 8191327234213792120864) (lf 3293453) (lf 3293453))) (node (node (lf 2214830101) (lf 5771952152) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 1044931879968833548) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211591) (lf 7969786166841337839658) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 1144000075715411996) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1117009263874179144) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 7674728321559367811092) (lf 69826572574823) (lf 69826572574823)) (node (lf 3457387) (lf 7969930296323065118788) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 1071984267951456326) (lf 548899)) (node (lf 11074289796) (lf 14630469672) (lf 11074289796) (lf 11074289796)) (node (lf 62127843418185) (lf 1144046255204073544) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 7305631311597431685142) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 774698310208405636) (lf 1138764) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 94564711465004) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 1103492968776024076) (lf 66526426882073) (lf 66526426882073)) (node (lf 25233924184) (lf 1044942876024799258) (lf 25233924184) (lf 25233924184))) (node (node (lf 116558232961156) (lf 954848888546885656) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577388711) (lf 15033172044) (lf 16577388711) (lf 16577388711)) (node (lf 139653010940122) (lf 828743704692031500) (lf 139653010940122) (lf 139653010940122)) (node (lf 3244315) (lf 127555698196516) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 6711590936) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 100062269718582) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 7231799298206673846292) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 7969876242132420296752) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 119852807815208) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5839151171) (lf 1144037459110920268) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856721) (lf 6494019608349008805910) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302663) (lf 100064618414134) (lf 1302663) (lf 1302663)) (node (lf 26941189365801) (lf 1053936877918928940) (lf 26941189365801) (lf 26941189365801)) (node (lf 15034163412) (lf 134702523777060) (lf 15034163412) (lf 15034163412)) (node (lf 210015244697694) (lf 7305658338692754096160) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 18143619768341) (lf 11543085080) (lf 18143619768341) (lf 18143619768341)) (node (lf 532509) (lf 14630469718) (lf 532509) (lf 532509)) (node (lf 123710025212113) (lf 7969669056758351577100) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 85766739132444) (lf 1318945) (lf 1318945)) (node (lf 12027736550504451858498) (lf 105558888251456) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 61030076801099) (lf 1044923084412551188) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 999906881764573252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 9060401176) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1144037459110920232) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530437) (lf 1035947767908483158) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007251) (lf 7969876227838769135638) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 123151745384459) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 12214632502) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 1103489672657010736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7453367399271520305184) (lf 3547567) (lf 3547567))) (node (node (lf 10537361555) (lf 15435874328) (lf 10537361555) (lf 10537361555)) (node (lf 2089119) (lf 126458870415456) (lf 2089119) (lf 2089119)) (node (lf 7181475939) (lf 828753600296828940) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7969876236634862157862) (lf 3522871) (lf 3522871))) (node (node (lf 123705863938193) (lf 10469802012) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039095364) (lf 9371954901322555981888) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458690250) (lf 7305703368091958116372) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3375461) (lf 999917876880851032) (lf 3375461) (lf 3375461)))) (node (node (node (lf 221195) (lf 9060286504) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 128654404042796) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 9371981937213971415130) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1044957169407737878) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1053962166686400523) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 136352327729216) (lf 1466515) (lf 1466515)) (node (lf 69825498701915) (lf 1103496271203270726) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 828753601907441700) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 128649974579224) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 136355548954736) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 127555698245674) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 9371927859933582409756) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920104516) (lf 6711590984) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438324327) (lf 7674737328758622568468) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 8191327254005001420868) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1044953874362466378) (lf 1204357)) (node (lf 56628003282983) (lf 15704342568) (lf 56628003282983) (lf 56628003282983)) (node (lf 101553901283135817486237712) (lf 1053958868151468108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144045712696983726) (lf 6125057705276382412822) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 385041) (lf 14630469643) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 94563771973676) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 134702523645972) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 7969930273233320935450) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30238650343447) (lf 1035913683047514136) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417590) (lf 16107044940) (lf 12886417590) (lf 12886417590)) (node (lf 139652943790238) (lf 7674512144379207122956) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440925) (lf 1044942876695887908) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 1008926169741606936) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 8855446061760190873654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 7969669061156398088212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 7969885249331675054128) (lf 3391829) (lf 3391829)))) (node (node (node (lf 303109) (lf 9060401163) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 128649974612008) (lf 3288670247) (lf 3288670247)) (node (lf 14295916739) (lf 1144042956669141068) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919587536) (lf 7305703369191469744150) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 1008906378532012043) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 8486511174787770613804) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 1103500666968145956) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 7305676353091263610912) (lf 17114718431) (lf 17114718431))) (node (node (lf 5972893719) (lf 94563771711512) (lf 5972893719) (lf 5972893719)) (node (lf 1581231) (lf 15704342614) (lf 1581231) (lf 1581231)) (node (lf 123710025113761) (lf 7305604284502109274124) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 774704902915325980) (lf 35736342732825) (lf 35736342732825)) (node (lf 126457193447558) (lf 1144019866924712000) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630363545429098538) (lf 7674584206371291693076) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3211615) (lf 936857586492899398) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2751602693) (lf 126452897726488) (lf 2751602693) (lf 2751602693)) (node (lf 1417261) (lf 1144042956669141032) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1035951066443415638) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 7969885235038023893014) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 136348770959436) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 134703731900490) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 1044942876427452448) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 17046683672) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 7305676342096147333132) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 1044943976341749798) (lf 3522881) (lf 3522881))) (node (node (lf 1008894837821505680) (lf 136349911810076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99739700883462732043010058) (lf 5771984968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 891813891221798932) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506533) (lf 7453376426261984362564) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1269899) (lf 123154362794024) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 819749695013699628) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 8855473106447699329120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7305631313796454940698) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1080987063388209163) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289702) (lf 704584) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690001951) (lf 1103496271471706186) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178773) (lf 828755800930730020) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230805) (lf 116553870311448) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 864791189785149494) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1044942875085275148) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162443) (lf 7969885246033140170794) (lf 3162443) (lf 3162443))) (node (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 1008926169741606984) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 7674755343157132083220) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408241) (lf 7674755370644922777670) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 8191291226307494019142) (lf 286725)) (node (lf 1351717) (lf 1080958476085461032) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 139646433263688) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735787) (lf 1044953870738587668) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 80999653353768227677749252) (lf 12214255627) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 864785692227010604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 1103463281961631756) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 7674611231267590848538) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182728842672787832836) (lf 131948912345099) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639143) (lf 15704342600) (lf 12416639143) (lf 12416639143)) (node (lf 105784551419033653416149022) (lf 5534689831825006821388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7305703376888051138596) (lf 3227927) (lf 3227927))) (node (node (lf 121506572181645) (lf 116554004594712) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1035927976699035702) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 7969930265536739541004) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375437) (lf 882806693846089776) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1044957173836922968) (lf 1597575)) (node (lf 10847144912193109426215) (lf 1035927976698888232) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 16107839632) (lf 128649974693964) (lf 16107839632) (lf 16107839632)) (node (lf 1657386792661942320) (lf 7969732112650693017622) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9961593105864873607178) (lf 15704342539) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11745452199) (lf 1116987273641558060) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 1103489670912180246) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007277) (lf 828752502127362080) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044749778962) (lf 100059182333976) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16644571321) (lf 123159530176596) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 6051207673089068548108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326241) (lf 7969903257133114802212) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 1144037459110920216) (lf 14966595743) (lf 14966595743)) (node (lf 116561454579844) (lf 105558217130048) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355549880550) (lf 7674539170375017906196) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408215) (lf 1044949474571059248) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 1105944) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 126450683002920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 9150566961834990714964) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 936849887629803542) (lf 974947) (lf 974947))) (node (node (lf 270353) (lf 9060401224) (lf 270353) (lf 270353)) (node (lf 91882494582086001678942224) (lf 105565330604086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558295504352788506) (lf 1103496269055787046) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 891813892027105312) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 589848) (lf 1269787) (lf 1269787)) (node (lf 17114341559) (lf 14630551642) (lf 17114341559) (lf 17114341559)) (node (lf 1013431976714764496) (lf 7231844329804901122060) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211569) (lf 936849888703545382) (lf 3211569) (lf 3211569))) (node (node (lf 87045020344130017658339344) (lf 105563585773596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899528773) (lf 9371900858127027437632) (lf 4899528773) (lf 4899528773)) (node (lf 131407546245323) (lf 7674593213570546450452) (lf 131407546245323) (lf 131407546245323)) (node (lf 3375457) (lf 936859785516154954) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1188972293469110276) (lf 10470088732) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 24741897609229) (lf 11543347244) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 1117021358502264918) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 8191264178321450680342) (lf 2040053) (lf 2040053))) (node (node (lf 3422724115) (lf 1053958870366240852) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475564863632) (lf 12885606464) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14832853149) (lf 134706147819630) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 8191264183819008819232) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1144019866924613656) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953460897) (lf 17046683748) (lf 12953460897) (lf 12953460897)) (node (lf 15772442787) (lf 7231916387398939181068) (lf 15772442787) (lf 15772442787)) (node (lf 3227973) (lf 1071984265803972646) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 9371810766343270563868) (lf 1335331) (lf 1335331)) (node (lf 128656485138570) (lf 139646433067080) (lf 128656485138570) (lf 128656485138570)) (node (lf 1957999) (lf 1071957876316946452) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 8781541999571487998020) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 1044953874094030918) (lf 548875)) (node (lf 94569074278532) (lf 622632) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 1080992560946430024) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 6051252714582900473878) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 95118293049477) (lf 589835) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 94563771940908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348761) (lf 134702523580428) (lf 53332287348761) (lf 53332287348761)) (node (lf 206716307161176) (lf 936849887898239002) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85771907383428) (lf 774704900767711256) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388647) (lf 14227767372) (lf 12282388647) (lf 12282388647)) (node (lf 123710025195679) (lf 6124985642184786214924) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 891813892295540772) (lf 3522841) (lf 3522841))) (node (node (lf 990878240020267148) (lf 1117009263874179096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692867) (lf 1008906378532192310) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288167) (lf 6124994653782087483412) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 127555698294832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 1053947873035026472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 1035951066443415628) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 828753600967917590) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8634031084182186917932) (lf 16040452263) (lf 16040452263)) (node (lf 103972048137830297584074776) (lf 134702523744288) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089087) (lf 6494001599448057430048) (lf 2089087) (lf 2089087))) (node (node (lf 86871553228934) (lf 123151745089560) (lf 86871553228934) (lf 86871553228934)) (node (lf 12013887643) (lf 131955623329876) (lf 12013887643) (lf 12013887643)) (node (lf 12986944728738332016672) (lf 7305586270103599759372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227943) (lf 8191327236412815376420) (lf 3227943) (lf 3227943))) (node (node (lf 1302679) (lf 1144042956669141016) (lf 1302679) (lf 1302679)) (node (lf 56630687899719) (lf 1053947873035092032) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880550) (lf 7305631310497920057364) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178841) (lf 909834889216999492) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 9060286488) (lf 13221601413) (lf 13221601413)) (node (lf 129204361732267) (lf 1144034160575987752) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531270608053633044) (lf 1144030862041186388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 7305793441184017317910) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436088337) (lf 131950455947336) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 12214517814) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733373595) (lf 1103489672254357546) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 127555698163744) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 14630469656) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1499295) (lf 136354072559706) (lf 1499295) (lf 1499295)) (node (lf 1013430876934635680) (lf 7969714092754625363980) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 123705863954589) (lf 10469687324) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436416069) (lf 1008911876358930496) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962027) (lf 7969759133148945661972) (lf 131407411962027) (lf 131407411962027)) (node (lf 3490145) (lf 999913478834339920) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188989886728962064) (lf 1105960) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3288702989) (lf 123156845821996) (lf 3288702989) (lf 3288702989)) (node (lf 9003002018649834291348) (lf 8486511200076538052698) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 8191327228716233981974) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 128649974693899) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 126456722931776) (lf 12282388643) (lf 12282388643)) (node (lf 1008927827197329564) (lf 1103500669115629636) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326221) (lf 8781623044573571514400) (lf 3326221) (lf 3326221))) (node (node (lf 2214830093) (lf 123151745351704) (lf 2214830093) (lf 2214830093)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 882806691430170636) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1044931881982099498) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 9150539909450900865052) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 1144030862041055304) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 7969876226739257507860) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506539) (lf 8191291225207982391364) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 9518817198302440800260) (lf 3408249) (lf 8191291228506517274698) (lf 9518817198302440800260)) (node (lf 94569074278532) (lf 15033172008) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192781) (lf 116554004594764) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 7674566193072293806102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907479523466) (lf 14227767307) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449485359) (lf 1080958476085690412) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332425) (lf 1103496267310956556) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456473) (lf 7674737332057157451802) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 954848892909928580) (lf 85767678558232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577388695) (lf 819276) (lf 16577388695) (lf 16577388695)) (node (lf 123160269373598) (lf 7231790286609372577804) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277083) (lf 1071957877390688292) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 128649974693912) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1035927976699150390) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7305586274501646270484) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293521) (lf 8191237171017337569328) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1089541) (lf 9060024331) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 6711476264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 136347495727180) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856689) (lf 7231889371298733047830) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1433735) (lf 100060658843659) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 1080958476085805100) (lf 35737416622121) (lf 35737416622121)) (node (lf 16644776148) (lf 1103489671851704356) (lf 16644776148) (lf 16644776148)) (node (lf 210015244632158) (lf 7674593220167616217120) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1677910037) (lf 864785690750451736) (lf 1677910037) (lf 1677910037)) (node (lf 368669) (lf 15033172054) (lf 368669) (lf 368669)) (node (lf 123710025212065) (lf 6272586616372495335436) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 7969759143044550311974) (lf 3457321) (lf 3457321))) (node (node (lf 35736342749213) (lf 1008892084880736284) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736550504854519879) (lf 1008911876090331200) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 61030076604459) (lf 6272631656766815633428) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 127556503666756) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 123154362794008) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 1053968763756265512) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530389) (lf 1053962166686400598) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007219) (lf 8191237156723686408214) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 6711509003) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607917) (lf 126456051843126) (lf 132504104607917) (lf 132504104607917)) (node (lf 120410684874907) (lf 1103500667773452336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 7674728328156437577760) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 15704342552) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114259631) (lf 128657893703776) (lf 17114259631) (lf 17114259631)) (node (lf 7181492323) (lf 7305658327697637818380) (lf 7181492323) (lf 7181492323)) (node (lf 3309885) (lf 8191237165519779430438) (lf 3309885) (lf 3309885))) (node (node (lf 123708011454621) (lf 126454307012636) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 1053947873035321408) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 7969786154746709934100) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3391845) (lf 1071975470918910040) (lf 3391845) (lf 3391845)))) (node (node (node (lf 352267) (lf 9328721960) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 131952938975276) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 9371999951612480929882) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 6272613645666841002010) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1080983764853276683) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 53332690034719) (lf 1103500669249847366) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260687) (lf 7305658340891777351716) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 131948912115736) (lf 88521223397517) (lf 88521223397517)) (node (lf 97322144410151951708749891) (lf 139654083887216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808365639) (lf 999900281742016524) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408201) (lf 7305793452179133595690) (lf 3408201) (lf 3408201))) (node (node (lf 12013838499) (lf 8486511165991677591580) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104460) (lf 128649974693960) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076833839) (lf 7969885233938512265236) (lf 61030076833839) (lf 61030076833839)) (node (lf 3309935) (lf 1044953873959813188) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 8191327260602071187536) (lf 1335429)) (node (lf 56628540153895) (lf 16107044904) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553901350691461298454544) (lf 1080980466318344268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 6272631657866327261206) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 819211) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 1008900880974053420) (lf 11879702699) (lf 11879702699)) (node (lf 48933972287513) (lf 1103489670777962516) (lf 48933972287513) (lf 48933972287513)) (node (lf 1121531563521933528) (lf 1044949473094664218) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 47830836387863) (lf 1053928081825431576) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 16643981388) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 7969660049559096819724) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7674737337554715590692) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 1144034160575987736) (lf 6375596055) (lf 6375596055)) (node (lf 14228693186) (lf 1144014369366769718) (lf 14228693186) (lf 14228693186)) (node (lf 9076843046387410583718) (lf 1044917586854330388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 1044943977012838448) (lf 3424597) (lf 3424597)))) (node (node (node (lf 565253) (lf 123154362793995) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 136347495530536) (lf 3288670245) (lf 3288670245)) (node (lf 14295916691) (lf 1008922871206690900) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 7969786155846221561878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 139277) (lf 1053942375476805643) (lf 139277) (lf 139277)) (node (lf 62126769446957) (lf 8855446056262632734764) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 134705745002532) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 7231916398394055458848) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214797333) (lf 1008900880973791256) (lf 2214797333) (lf 2214797333)) (node (lf 1581215) (lf 16107044950) (lf 1581215) (lf 1581215)) (node (lf 123709890961617) (lf 7453178237092054122508) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309867) (lf 1044931881713664038) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777241) (lf 7822194192156302082076) (lf 53328528777241) (lf 53328528777241)) (node (lf 15436669062) (lf 954868679890862144) (lf 15436669062) (lf 15436669062)) (node (lf 1630363545428901930) (lf 1044925283435839508) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244383) (lf 972886383511928902) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4899282949) (lf 128651921014808) (lf 4899282949) (lf 4899282949)) (node (lf 26941055131685) (lf 1144046255204073512) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 1080987063388209238) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 936845490254913676) (lf 139646433067019) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1080969475564880044) (lf 139650191573046) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990912328639266970) (lf 134704134553680) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 7674737335355692335136) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 105558888153112) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362477601) (lf 15435874404) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 7453250294686092181516) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 7969930279830390702118) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079196) (lf 139648446742556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99740291179273090748661770) (lf 119852807848008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 936849887495585812) (lf 16175177963) (lf 16175177963)) (node (lf 3359079) (lf 7674737355146901635140) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1400971) (lf 128652189450280) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 819749695282135084) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 9371981940512506298464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7674566195271317061658) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759362289686) (lf 14630469704) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 69825498701903) (lf 1103500669920936016) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 7969759141945038684196) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230797) (lf 5771984920) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 864791190724673590) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 7674737324360576057356) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195211) (lf 1044943976610185258) (lf 3195211) (lf 3195211))) (node (node (lf 15235080355) (lf 94563100622888) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 1144034160575987784) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 7969903248337021779988) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3441009) (lf 7969903275824812474438) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 1044949476047454278) (lf 548869)) (node (lf 55528088969251) (lf 12214255656) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449731147) (lf 1053968763756265544) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090799) (lf 8781623037976501747732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000833945388945089052676) (lf 12886007872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 8043645201829859950636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106603545) (lf 1103466580496564236) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783927) (lf 8191120065332397817882) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980732527781374738436) (lf 1080992560946429963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639127) (lf 16107044936) (lf 12416639127) (lf 12416639127)) (node (lf 105785658228184424664121374) (lf 5682263784414951669772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 1008922871206674456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 1053942375476953142) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 8781623033578455236620) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 891813893100847152) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109418018) (lf 1116992771199516712) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131956429430928) (lf 131948912230476) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723467824) (lf 8191093041535610290198) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187979) (lf 15704612970) (lf 1187979) (lf 1187979)) (node (lf 1433771) (lf 1144008871808434220) (lf 1433771) (lf 1433771)) (node (lf 66526426767385) (lf 1103490770423824406) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007261) (lf 7305649331493499338784) (lf 2007261) (lf 2007261))) (node (node (lf 10256777044239291973655) (lf 105557411561496) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1466539) (lf 14227898452) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 6272568601973985820684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 8191264186018032074788) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 139646433263640) (lf 10671579287) (lf 10671579287)) (node (lf 14228693124) (lf 954868679756546112) (lf 14228693124) (lf 14228693124)) (node (lf 136355549880550) (lf 7969687075554907602964) (lf 136355549880550) (lf 136355549880550)) (node (lf 3424599) (lf 8191327243009885143088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 1138712) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783114616842) (lf 128649974693928) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 48933972254741) (lf 1008922871475208276) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 972878684648833046) (lf 974931) (lf 974931))) (node (node (lf 401425) (lf 123154362794056) (lf 401425) (lf 401425)) (node (lf 91882494649641645491191824) (lf 12214403126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610379350227) (lf 1103500667102363686) (lf 122610379350227) (lf 122610379350227)) (node (lf 3252619) (lf 936849888300892192) (lf 3252619) (lf 3252619))) (node (node (lf 10404098780955983101962) (lf 622616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114341551) (lf 126458467762266) (lf 17114341551) (lf 17114341551)) (node (lf 1013431976714764448) (lf 7305631306099873546252) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 972878685722574886) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 10469572636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852103) (lf 105559827857472) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245291) (lf 7969741118750436147220) (lf 131407546245291) (lf 131407546245291)) (node (lf 3408225) (lf 972888582535184458) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989885655154692) (lf 10469212171) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 3020251149) (lf 116559775957036) (lf 3020251149) (lf 3020251149)) (node (lf 9003002018649834406036) (lf 1144042956669141078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007253) (lf 7969930271034297679894) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 123154362794070) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 119859653066816) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 1103490773510832196) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 7969930276531855818784) (lf 3244301) (lf 3244301))) (node (node (lf 1946378253) (lf 5100863512) (lf 1946378253) (lf 1946378253)) (node (lf 106115288670369) (lf 128658296356966) (lf 106115288670369) (lf 106115288670369)) (node (lf 1053968771877191842) (lf 7305703363693911605260) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3342661) (lf 828759099868315690) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 1144000075715379228) (lf 2617548835) (lf 2617548835)) (node (lf 128657491845258) (lf 116554004594760) (lf 128657491845258) (lf 128657491845258)) (node (lf 62129856929895) (lf 7305793440084505690132) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391851) (lf 7674755369545411149892) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 8781623065464292442182) (lf 286739)) (node (lf 11544076450) (lf 14227767336) (lf 11544076450) (lf 11544076450)) (node (lf 1712209) (lf 1117021358502264904) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 6125039690877872898070) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6346382602072256233604) (lf 1138760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 981879282807144492) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 1103489670241091596) (lf 66526426882121) (lf 66526426882121)) (node (lf 25233924214) (lf 972878684917268506) (lf 25233924214) (lf 25233924214))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388631) (lf 704588) (lf 12282388631) (lf 12282388631)) (node (lf 140202833862815) (lf 6272559594774731063308) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162395) (lf 936849888569327652) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489035404) (lf 119852807929880) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55530505150531) (lf 1080963973643862070) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 6272568606372032331796) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 7305793455477668479024) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 5100863528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 1053965465221333068) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 7305658333195195957270) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 1958063) (lf 9371900847131911159852) (lf 1958063) (lf 1958063)) (node (lf 136904298930389) (lf 1103489671583268896) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884563640414) (lf 828753601639006240) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100066162565254) (lf 131948911853592) (lf 100066162565254) (lf 100066162565254)) (node (lf 11946770586) (lf 136353669906516) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401054597152) (lf 7453160222693544607756) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 8781623046772594769956) (lf 3260711) (lf 3260711))) (node (node (lf 14966579351) (lf 10469310492) (lf 14966579351) (lf 14966579351)) (node (lf 12027664488512367419458) (lf 1116998268757803072) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16644964585) (lf 7674566191972782178324) (lf 16644964585) (lf 16644964585)) (node (lf 3277145) (lf 936856486981271620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 9060319256) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 123152013983784) (lf 11611234467) (lf 11611234467)) (node (lf 1531272257522401300) (lf 9371999948313946046548) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 7453367393773962166294) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 136348502523976) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 119858981978166) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066955) (lf 1103496269324222506) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 1071957877122252832) (lf 3482023) (lf 3482023))) (node (node (lf 10671595675) (lf 15033171992) (lf 10671595675) (lf 10671595675)) (node (lf 2089143) (lf 139652607492186) (lf 2089143) (lf 2089143)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 7305793449980110340134) (lf 3424567) (lf 3424567))) (node (node (lf 123708011454623) (lf 119857237147676) (lf 123708011454623) (lf 123708011454623)) (node (lf 5973286981) (lf 8486511185782886891584) (lf 5973286981) (lf 5973286981)) (node (lf 131407411765419) (lf 828759098391920660) (lf 131407411765419) (lf 131407411765419)) (node (lf 3514795) (lf 127557308973136) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 327691) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 11543543852) (lf 3020201997) (lf 3020201997)) (node (lf 52232775721031) (lf 9371954915616207143002) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 1044953870872805398) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 139646433148939) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 128655746220096) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 134705745264708) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1044957170078826528) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 6711476248) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 136355146301546) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 891813890684928012) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 882806693443436586) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 1008892084881113116) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 119852807929928) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 8191237155624174780436) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162479) (lf 1044949475913236548) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1044949476315889738) (lf 1106053)) (node (lf 11544076420) (lf 819240) (lf 11544076420) (lf 11544076420)) (node (lf 62128917192777) (lf 1008922871206674508) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374702) (lf 7969714098252183502870) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 774704907278172292) (lf 14228217940) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 1144008871808401452) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1103503963892465676) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 7969885237237047148570) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558702747780) (lf 1008892084880637976) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 15435874380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479582) (lf 7305577262904345001996) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293467) (lf 7305793448880598712356) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 136347495612440) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 1116992771199778870) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 7453160227091591118868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342673) (lf 1044942877501194288) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106501) (lf 9060286475) (lf 106501) (lf 106501)) (node (lf 26940786663461) (lf 128649974579240) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107586579) (lf 139646433263692) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 7969759134248457289750) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 954863182198259723) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 981879283478380588) (lf 62125695688745) (lf 62125695688745)) (node (lf 16644833497) (lf 1103490771363348516) (lf 16644833497) (lf 16644833497)) (node (lf 17114783983) (lf 7969741125347505913888) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214797335) (lf 94562832187416) (lf 2214797335) (lf 2214797335)) (node (lf 173727132516380) (lf 819286) (lf 173727132516380) (lf 173727132516380)) (node (lf 123710025179345) (lf 828747003226963980) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411))) (node (node (lf 53328528793625) (lf 94568469331996) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736550504854511682) (lf 1053947873035124800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 58830516477995) (lf 6493992585651732906004) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473755) (lf 1071964475802632260) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 123151744958475) (lf 1368199) (lf 1368199)) (node (lf 15771984035) (lf 1080990361923141672) (lf 15771984035) (lf 15771984035)) (node (lf 121510330785989) (lf 1117012562409111638) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 1044942875756363798) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 128649974611979) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 128655075131446) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253867210) (lf 134703329247300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 7969876233336327274528) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 16107044888) (lf 14698127515) (lf 14698127515)) (node (lf 17114259615) (lf 131956428636256) (lf 17114259615) (lf 17114259615)) (node (lf 6913024067) (lf 8191102043237306908684) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 128653330300956) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979623499) (lf 1080969471202197568) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458493610) (lf 1044931880505704468) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3424613) (lf 127558248497246) (lf 3424613) (lf 3424613)))) (node (node (node (lf 614411) (lf 9060319272) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 1053965465221365856) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 828750302701420570) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1144034160575987723) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 622664) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 1103503967784779846) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293455) (lf 7969741127546529169444) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682651) (lf 136347495497752) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 127555697999884) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 7453367404769078444074) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 9371954881531346681884) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 136347495612488) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438291535) (lf 8191246162823429537812) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342703) (lf 8781623064364780814404) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1044953874765119568) (lf 1597573)) (node (lf 56628540203047) (lf 16643981352) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353681) (lf 1117009263874179148) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 6493992586751244533782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385055) (lf 1138788) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 94564711497772) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 1121531563521933496) (lf 1044953871141240858) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 47832447000599) (lf 1144000075715018776) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 17046683724) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 7969885242734605287460) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 123152013983768) (lf 10805829787) (lf 10805829787)) (node (lf 116561454579844) (lf 9371981917422762115126) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 8781325800401094754324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 7969903263730184568880) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409392645) (lf 85770966892568) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 1008922871206674472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698569923) (lf 116554944135252) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 882806692101259286) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731789) (lf 1080963973643681803) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 9371954890327439704108) (lf 62126769446953) (lf 62126769446953)) (node (lf 1558297154224275530) (lf 134702523793446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 1080958476085461016) (lf 5972893717) (lf 5972893717)) (node (lf 2089153) (lf 16643981398) (lf 2089153) (lf 2089153)) (node (lf 123709890961569) (lf 7674539165976971395084) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326251) (lf 882806693175001126) (lf 3326251) (lf 3326251))) (node (node (lf 53330676293661) (lf 8264916049926136627228) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457193447558) (lf 8265096213702441074752) (lf 126457193447558) (lf 126457193447558)) (node (lf 1630361895557480490) (lf 828753600833699860) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3277151) (lf 999907981276201030) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4899151889) (lf 131950455947288) (lf 4899151889) (lf 4899151889)) (node (lf 3288703019) (lf 100067101294636) (lf 3288703019) (lf 3288703019)) (node (lf 121510599237781) (lf 1117015860944044118) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 1044943975268007958) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 116557292945492) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 12885491776) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999919527894007962) (lf 134704671424600) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 7969885240535582031904) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 105559827677208) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 15704342628) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363)) (node (lf 3457347) (lf 8191291208715307974694) (lf 3457347) (lf 3457347))) (node (node (lf 8265006124671624773776) (lf 864776895194464284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99740291233317385788735498) (lf 123151745384520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 972878684514615316) (lf 15906726061) (lf 15906726061)) (node (lf 3408231) (lf 7969885260326791331908) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1663115) (lf 136348502523944) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 9371999954911015813216) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 7969714100451206758426) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639155) (lf 15033172040) (lf 12416639155) (lf 12416639155)) (node (lf 69825498701855) (lf 134705745363024) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227925) (lf 1044928583044513828) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 123151745384472) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 100060658991158) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777123) (lf 7969885229540465754124) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 7969903260431649685546) (lf 3244363) (lf 3244363))) (node (node (lf 12013887651) (lf 94563771711528) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 1117015860944044104) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 7969930269934786052116) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3457393) (lf 8191264204709729747014) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p37594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc12251a78282071a86ec05521b9469603980e302c2051a8d1c5630065443e063910ea2fb1774321473d81a2024603c8090825701540d0812a8e73091439c873d10461f043a286eb058602141ad917ca1f743ec39c51a18a76078a8cfc62d0a8610a28cec1a50a72076a1dfc059077d466e2ef8288a333036421247838eae1e0a8cbc6e30e1f2084387519580e2030413580410109464e07081330245464603d81ab230d463e0b581c6a31b068405c518b80620e9237ac2a90c35029637a80a4a3130d9c18d518781b602e2366c6cd011146161e491838c3e106a8c0c7690dad45fe03b86cb22d545f60af81d8a2f7015c2c783bca1eb43d405250c9852e43228bcc76b0efb208c3be517780fa0a7405c43e780fe0f9a377c0a50dde208436b8069000a455a87bc2d70171297606b81da94b3029487b812487d301fc1f44a5794ae29642f98a5ca2eb015c14f80b8a2e70f3420c51718a3a10728b7c037011145b636d873aa2d70fec1b8916987920ec2379c6f30149459e3c7841aa2cb18b42ce46f38de6458e36d80688df31be4052516188c212ca8afc4610971457609b8124a09b148c826515b8db61e4a8acc6ef0149455e10b8222a2ab1a6c18f4809904a202432651538c720b8a8a8c04f021943fe11c803b00c9436e36d87468e1304dc062823b05261c22398c52308391c2638487c10e620884007800521b51c2636f870921fd43d687a8224a29f18e416f514d84b60b6a8a5c7c10e79452602a81af02591d964088764a28f07cc14447738eae1dca8a2c17f20c91b3636680a4a287012c8a0c277227f07cc10646f18de20292826c0a5083a413437750e983e243a289ec055035a04aa89dc0bd010a019c89cc6db0dcd44de21884f1098144d62788c78a17b015c85e5133885e1122121c075048544c63828720a25f0b54106512d8f2e1d5c376512b8e7a1f04375512981a609f416d510b80f2034c13e910aa24f2554595810313ad449614f822c8e6b200439a46d18da21e8285ec29f2179448e335868ea24320ac3d9c8250f65447e29490770d21205e40c88168def1bdc05250618f521f3c418479b904a1e6a39bc73720c20b0a88ec67509f21aca860c0d12181209e414882721591bf637e88230db1432e02a81ad2195446e4108736a23307ac2bb82268e5b204439651178e421b6e40886daa21f08ec8875115826e0712889c0a521ee04a2888c0d90a860782887c03900c91b9641186e4a18b4314162510da06a1f4a885c04b011d44264118738a1eb43d439650f183aa0da2394c19302c6029404386cd8dde208437146cb8ee6029436686f88d831ca439886c10d961b5c3b890f08edb1bcc05246c7814a1bbc37986c10d8e1b5c3b690f1a1e201a2883c8110ed9441639887c10ee1440e0f58222a2030dc423b83b6a1ff01940018122a1fb021416186e521f7208c3a250f980fe02e2879d0f301491c164088704a1ef1c1487ac8110de543ce37a905f02451d263658748a1e3001c1d850ef8be629c2860c07902fe4302380c8210e0143b601d80c5026e43ae03290c3814a430c36b50e98556015c182822c8e2b1fcc38a50d7a1ae1ca2873c1990245439641087288e23208c388476990421da2871c71d038d438606581c5014a430c38e50df81560b6a86ec0ed02551c1e38387f30e5d436e091806521b31c0486bc8210dad435638f90d390461bf2868c6cb0e61433e2dc90cd90561f9e41287e6a1970c1c09542178e62029436586f6841f083c00e8216a19307ac11050c78586431605287432187208437750c18092023a85fc057055642f60f8822ca177118408947ff905e188c367c6cf0ffd42e62778548a16f19ac36a86b0a16b007c018820ca07319ac81c47538942105c83d46d38da61d4a0fec1fb03fa198a859c7a10d221b46368881c8dab1b5441350b1837a14a2857c66d0d1942b633586b28dab1b544098690a15719e41d6847aa1531a0c33283190d41424e3329092a14f19ac34850a5857e188a851d05b006542863ce844aa13f012c108509d8cee1aca3a6c8290e99426e293879b104a1f1a84cc42f0895202e405864c8f3b20643ce509786c20d8c31f86410d521a6c2a650958f321ec641487b0a127168c34e509183aa1532847c47b211b1e643d1c8290f45422e843866285b30b6416880b8a11318a43555087805a00bc2b3508584020aa412c50838cfa1234840c11f08f941fe1528258a0fb209c41487f8a0f71a3483cc52720ef205c40c87c8a0eb19dc17d5073890641c62168448a0df006c017839ea0db07d40f9832ea0d70cbc03e81f3054e0962834c4e70346076a833c37f07c54196076810ca0c704340168212a0c320843a1505f8fe61c1a1ddc3bb20bb16042c58662a0b707d40fb8662877301641dc50598d3612e282bc0f30885078e0d2851483bb078c05581dc8d47199435150558cca19fc35050538a7610a2828c0d706ce0b8a827c4190ed24136410878ea0970a8c30c43e380fe0f8a824c5410d55411e29986aaa08b01fc1bc83e2a08701641bb83baa08319c42528690a07f1a3c2b5903d902a1f5641287d4a0770f5c26250398d1e1ac481bc813206b20a441350338cde124c34840fd81fa0572818c6710d2140be21d843d006540b615e8626a05707e41528234a05313c421884bea04f122420883ad07a5) (ReplayFast.packedGroup 6 0x4aee3c583f6a573138c21c8466a56f1e6c3ea85690c92112295ac39707ed4ace21c846aa563055c0c652af8f0e1f1a956d2a30b794aae3ce8448a55313bc85652a784a60cba2dec5e90b794a9632a86aaa5471f0c3c252a18f3613e494fc7c70a4d130e27984c2a14301cc03b9275085e42843da529d902a1a4294dc4e52533055c26c5297838614ba94ac43909ad43de16790f6a527193c355460b8c1602e49479291883e1522947c1d3039a02e2946d26d0a914a2e12985d4a5131e2c3db528785aa18fa942c1f304b14a0e03b807107e94a0603b807524ed0fd620a83f4a4ff44dc93ec7b524f7205c3485279883e02e293bc5530b7d49d621784c4a4e71dc488390d124e31db40058222a4df01dc20387cea4db01e406880b8a4d701340485269809e084a933c3b1230201a2932c1a524c7036405c5261807e02fc92f88010e021b8a92fc169010949762ae85d2a4b703041f780430111496606083ef00861b3292bc4e9031d495601e83c50762494e8c08066a4a33b4c7cd83cf1f1d3b4e1e283cb1f2535266a483f11da5493e150836122a5493600d8090a497134407e52498aba185a8fec08523fa071a8f0c29703d647828d8c29703d646c28d1c0c300860fc404450158a7a1aaa7ffc5652345164e2c983ff08123fea2c9d01507fa3ffa2c8c5910b26198a923c5670cc5491602480909bfb199c3554d979b2e04d409f8e629b2f365c09d8dfca48701e40c6524189d61aaa91fc1a303b148f61c183810cc548ee0c18090a473150c21052378502024a913c0d3244d435e0f390ff21ae08828a9c0db22a548d61ff87cea4670ddc1dc523180aa06b405c522f8a760782916c037079a0fc4915c067245344e4043522784fa012c0495225835e04c2911c61d0bf548862ee921f8c0a175a8c6c0552319487631b86aaa43709fc355521985321db290bc0d70846109431b9048a0b3150c82c521586b2484e175832ea4231784145520f867a02e2906c2a10362461a8d5c1b12355482e30c86170aba1762904c36d075d481e3ab8732a40b014c1cf5203835a01548d55201825a47fe01783b8a3fb1b9438f474b862a0c3c331437586ea1d2a8fdc55d0b3947e62ee85d8a3ef456c20c51f5a22e071a8e9c6bb23a547ce3878148a35f1b6c37f8705235e019a8f8c037017a46c28f7c61d0b5147b61f88086a3d700c410951e9824a417c00a51e7a3ca034421251e58c661aaa8f1c0310741477e3e786f90dae1dcc8ef51e1a21e1b5c88d825f0489477e03491dd800e0eba8edd17f0d55476633286aaa263148423881c7226204928ebc7010df5475623b8128a1c71f3c87151678f9e459a8e9c2af0c3147462238106a39f057c08a45fd8f5e17f28e6c0230419472e0f5911b04911ce6063829100ea098401b8738a3930a0c35551c7a0b608528b4c0c707a245a28e2c2f50635470e1b683b0a3830d8c18d51bf8bbe0a1a8dec78f083146ee35d82af06b11ea63d4864ca3731ec425f51b786ee0e828dac0d5012546ce1bb83a2a363021489582448e6f01d412e81e90e6d46be08384830249464e06c81daa30b060c355437b86fa0dec331517f80960a0c049517383361f3a8b7c06521b2439a8b4c61f0802106a8aec7cd0a4d45661498237220144ee08984eb03154406060804104d6209287ec0d9084543b62178391089141a609b90e6a0c71a6c2d6473d809205fc39e4829a20a0ec239bc2910e6d209603890fc8d9b01c43664729817e1ca21ddc0590775208e06791849043100c8bf4819832a43b2408c0c922e51cc61ff8730901f1014880480d80e244ea405c4eb20d1201e0279062900306548c947f780b2461a3fac19522b91c260ca87088fe70ff48b447ef80e245ba3f5c04f0419051e0398146811301c4044424580ea09120a4c07302910536039814c810b01c404243dd80ee0f720a5c07302950f6e03b83da810f01c4043424980ea09221efc07707bd091e03a82468fcb206440547e190321f823d3c8190f4d1d3e40c874e8faf20643eb4787904a1e1a362c8110d891bfe40886fe8f9f20848ac46bf90421afa3bdc8210fdd1d76410877a8eb71d743ad470d8eba1c323e6c7cf0f991ee63e787b88f531f3c3d447a18f9e1e823c6c7cf0f191de63e7877886eb20041ba47e390021faa3eec8010fc51e2e400878a8eef20043bb47d990021f62364c8290d911f0e41487e48f8320a43ee47578eae1fda3dfc7570f851e5e3ab87968ecf1d5c3b343378f820cda174c7c105d11ebe3e087f48ec71fcc3df475f8fe61eba391c7f30e451b0e41186c28eab208c3b1472790461c9a326c80f0c991d2e406864c8d93201c32643758ebe0dd219bc755066d0ba63a582e8802b1b2400a46c58d8a0052361c6c300291afe35f8014a1cf03a487351a583264692892c0572249421603e9084a0ff01f483f505381b2414a04bc079012d024e03c8092845b015c11643e580fe0f9211ac057046908c602b8230845f015c117423380ae08ca12cc07d04b11a76332869c88cf199c233412f80aa04ba098c0550261023e03c808e812b01e404a412d80aa04b2236c66708d911a6333846888cb199c232446b8cce11aa34fc6650d3d1a8633286a081fb01ec07e415d80f605721dec0590779424e3409092a35b0dfc1dc502b80ae40aa8d5c2af017146a639081c48e6f)) (q (ReplayFast.packedGroup 6 0x18242cf47d19f121a6c23f80550fa20c6490d940910e239aaa08c31910e1486e7c4869b24353e9600b80231f49486e00b802328123e96109921a90b7087442d47d18cca02a443687d1282a504442a81bf107e108c42680b50152016402b8025002e486c7b0900704760f147d28fef05b609fc355941389d60e7aa08c1c328251f4605980a903c250443e894159182018c4255411a82621523e8c52d0fa21d6ca08541380c6231aa08c0571d7208ec1af540f84e60b6aa06c4e50d55486e02b8f6104723caa7c4d40d0cfe1a7c33280a92436168c2118f88a81721cca02d4072815500602c80551c8204dc7624f89816602a402c8fbb1f120784a00912f90b621341d688529f13015c7a280551c8a005c011834510e208ec11c8f89225e3c3a90dc0b5016602a402b805508523f347228f45280a14541a284e310e208ec11c8f891e1e486c16f4871908221e408f8870a81b016402b8025002e008c1d1821328123eec7a28faf1e1e0f1411c8872a817015c79b823d1de550260548422a80f08ec11c8f00a80b015c7a280b5016602a40f082e328023e24a01c23b1081500602a8e45026e3b1a9ffc05904723c329fec0170046084a9d7d3af253d4fee3d187c4a71702a49c553f9899a0f8a9fbc6dd0ede0f241d7800700cd4fd614991568d831b0411153f38cba198410153f1834e04b29f7c36d07860eba9f6c29b04454fae2758464a7d310648b1d1630f254f9e00f8025005600c48178468a7cb0fec1f583db07321d943bf53e38b1e4d2a9f0c0ad0d76186a9efc29501821db29eec1fd04594f6e1ee85fb0f5e1e029ecc4bd029944ae148912aa7af067437b53d5870e198a9e9c0a9014e0de40288032a7a3134c83353cf852e089a9e6c5cb27970e1c1f253c9a51e4eda9e3c95113a6040c59353c580ae08bc01480b8a78720543ea8568a78318249dfc6850d794ef634185a90d394eee1ca93b98aa615a29dbc4e90a914ed61c98568a767068c98652f789e64bdc3248647276316e486686aea5ef13cc97b93a0a75f12549d6c395256d4eae3fd8626a7531aa40c581890092024a9d3c5510ad20fcc9d2c78d0fb54e8e2a992c7a58e16e29d0c4f3097d4e7e2f385550b714e7602680969f870ac43114fb79f6e0f147e1539b9e7e0f147a053999e663d0c2da8f4ca72f08142b553958fae1ff29c9c7a308f935661358d58a72308242b8538f88261882698c07f00f6139426d4d2ba71e34c41f58d2aa71f0fb41f78e50a71b1a0434f538b8c5a10a29c4d0350d61207e2ee881ea70f0e5c326c64d270b1e84224538380f2009c00c807b2703044c0c6537f8bca1ac26d0cda91b42058c689537589c24dd29bec079003201f40149360a6f701e403e82d526bd4de63548288a6e701e403d9372a6ef154c2b5537580fe01ec28584daa6e713a40ea818aa6e30f5c25f536f80fe01ec2719368912f21a44238103112d4db633e811f090e040c23e908d08954dae1eb85bea27701e4013801900f644ec0c35369887213729b3c6a903154d9601b8064a6c715fc331536184260a2a9afc5e105114d7605880a705c5487e00c80290425207e03f807d243d0bf633882fc8da709fc16f42fd85fa1a44369881ea6b700dc03391390fdd4d660b481611a7d35360b28d4ca6af0a940fc822ea6ab0a7c9a55353809a024a9a8c6450c9211ea100c66304020cba9a7c7b30f8e14a29a6c07505221bda9a5c1f1045d4d260558426a2f3100c1b883b722f20f7a9a3c5390a314d1606d8426a687079c35f534181ae0d9c16d533f880e0dc42bb83b6a67b15dc1da533b81d22962772c077080a1f3a771cee52032148c7714ee58a3e1494772533981a609d404953378b62096299ac6730d614cce06b9331834602e2997c0d7265b069405c532b8c721092413c82710254ca62a9903ea4a740f4347456f8aa615ba7f3d30d017201ec1974e7187da0fac68a4e0787260f5c7f34dcd8c46367e367881a9b2f494c1d74d8f9b2e363c09a813f1ce216d471b4d8f9b9a04ec6c785b51b3d37366e685b51c0d4c9e68e813b1a09448689084c0a64b0f8c2ed532386361a82990c0d901a2346a98fc25d04854c7601b83ed010d4c6e25e83daa2570984895531987a20f34729473f8eae1cfa98bc04f02254c560f5912b810a44ac1215313833203a40a3531185420b6a987d1390109474602291d0a61b01f415380b8a6170aac11646fd879e111c37e8066a61303840748d068dfb1bf4083516da2da090a983c261260b07ac121530380a6084a980c05300654bfe2af86890cc54bf605686bb0c2d43ee14882c321f6090a97dc29103d2097412252f9834e03d409852f78f7220c43db87e30bd216e497ac6450d5d4bce1949214a5e30a04069809285cb1aa40c4853909b10b7617280ad05b94bb69768368a5d34ba427c879925df40d435752eda41a1532975c5510ad54ba6216848108954b9e3e087d2a5bb10b496e52e58faa15aa971c48125c313e488e92df8a521f3441852dd8902447422592db8f3a20b296cc4e70d55045e27384648223045c00d8110a5af17a435852d5854e0d62969c43908c94b4625792b8a59f177435552cd81aa109a965c37f077d4b262f085a8a58f15a4962c7d70fd14b0e2ef86aaa58301441d043a7a5460fda1cec39d003e0e9a95fc053074d4af60268379073d) (q (ReplayFast.packedGroup 6 0x1a3440981ed03de0a4ca23d24f1f2951167f6944388c250baa1ed1f521fd509601080172176016402a943d07923f847268539284950f6a1e8fed1ca214e409b8ed4a87b14dc2a18e55026e3b6285bcfaf0a6e3eca704c0b3015201640ed81e102be05fc1ad91591afd218e93488631ba5380e02c80571eb237de1e88f569ba73c7c1e88f1c9b8b401c1e8900c918b167c6e2447988f201646e98df3109e23126e9c05908f2327c6fb80a91c12374c299943e9ba7167c23c8e0900b2015c6e180a9085218e47018dd29c1301646fc447981520f241e584791c0a38047048dbb8a6e108a23cc59f08f250246dd4e03847621ea6ddc3c91b75371642a806310f536ee6dd80571b8a218e11c887a88f30f141e583c90b3e0154a1e94431bba37fc34d85391b5e031490d80571b8a377402a8d9910a620cc43083ad08ea11e41d5868d102607b40f7829b1c0642dc43154438166016402b80550a6614dc29d8ded1b3636c409b912f285e4ae4233851b0cb2197435d85a0a88302a4a1fd1e5084950f64278deea877134c82241ef832a029437b872321a2065411382f5023e0c8c1ad81c883db07bc0f686c8a8231a348afc6c91025167e28e859ea0f31dbc883905f0eda00240924ecf8d5621fe31a85ae8e5301cc394459f9d9e509c8af83cb20f2457c1e5943d284e1a5405480570046167c2148f5d24d23ca411c887e9dcf015c7ae82930472015473380b3015204dc77381db03c2057c0bf835b220236122cfd15f0796167ca1e94270d2a015c011926910fe504411c823d1eba18e479d54119dee3ca411d86391e0d457e34a94110b3e509c34a80a900b2015c8018f59085218e4a1d8f9a8b3f509c2cf80592812401a2cfd42701520f142cf84231fdd218e35d88628b3f0f2c34a943d22be02a4a138423203d166e2cf86570b3550f6a1380a900b250f42118df2a87708eca1d543da84e0f2ca04943d1b774ff46dd543d80ae371411c8695287721fc83cd0790d2550e601280170cce0e8c64e54379c7e04dc76154359f6a0f147e054339f7650c61e28faea85f009400b83a29cf750bc73d81651a8d50be0b481611a7550b634986d120e5509e1e683d107921a5402c84b7109e3f7aa12c1371da136b602c80551c2604d46d654238cd61abaa0dc2391081504625084a310c150062b985aca67b0d8c0f0533b8d2a12e27c4c6851f113b3e34a84b69d97009436548c786e20f6a460c199267522ce27186aa909f009400b83a0909320740d987d18f9a14a2365c5dd07c91a5605980a90fa2212442794110d2a07841e4869b00b2015c7a0940110824ff49ff4695918e2124a0886950d36015c02a86cb106f0bac18b46cb8166213c05481e11092504434d87d100b2015c02a8837118222cc7628eaf1c223b2c1fe80c90236047c8dd8ecf05361b2c99e5411a822222a933c013000a499aa08c0b3109e02a446381e10fa2016402a83c91cbe04dc77048c78fa2231c42648b98cfe1a7a427c8b9109a22e442a884f0fa1502e2a885689f4b0b541b448cd879a3932463c855109f104442748b9867222e2462c05907920f346f348c380aa1c1a45cc84911721a6c3e88fa511860f241e6805900aa39047d5813508c2376a461c8491f4a22e434d87d10cca02cc02a80170046231c45988c5023e392428a84e30d56230c20a88cd0c6a084ca054fa58966212279cc3c9079a3eaa734c68306321a7a45cc7d1111622e41e4805900aa018ca088e5e91731f4434f8e690792506a439c3c91f7d2126424884d10e63ce4a128057002e008ca1182131f4a22e477b8367047a3cea7d2c239047650b41b38f0690e721244394f3990925094439884d016602a40f08017004622e411c821328592126a1287d128623e9479c90a906c6212279cc0b30152016402b8017004607841e4942f1eb2210411c8f389093016402b83c9285e3d64a139093109150c602c83c9201550be02c80550792396c09b8edea84f215420b885ea4ab43fc36b821f0f9d3ce61098f1e9c3711cc70d4ef586da4952473cef5047a3ce2436c86d09021254462486d918e120c473485ba1b60b123e8c84510b602cc05481e10fa2005c0118213284e5094a16823910d950b602a942b9c4a04dc7545429847604fc6db5427a84e22e602b805510e338c409b8eb690b722e43e8805700aa005c011831910b650947188213108a3bdc09b8eb706ce3cec11e887090b7216ca12d425284f509c47384a31189509e2468491118d509642a884d0912214a734c0b31cd1216e45c87d1281201547338319002e008c438823904263ca2424c84110b62122924c59d2492167a475c13b10a522e63e88fa500aa016402b8fd31f7e39247a484730d421a0434188eb1172087443c4fa581663e92a11c0b300aa508c09d8fa51c91508e0598fd31f4b1a84734c67f0a311f463e88fa51cd11c1e3838137027a3642383cda9026a3842094c2270e0e04a2a0fc021002e044a7d2c0b30a3139ce09a8e449cd302cc0548055283e1a6c73981e1063250247348fa510e139ce422941f0d3639ca777c45f0d5539ce7778e72a84304dc765541fa8123f32777c1371ddd39ce02a8e72a83b392409a8de0a5df4bbc3e2541b80b23efaa0cc6830d3d505e359915d10615056272815703112306463884d0386230290dc137027a36627c4c05900ae) (ReplayFast.packedGroup 6 0x1ce40f681eb03ce374423a8f791c063c726e8c059002e008c7be8f2304f2085239cc0591be611d46fc46d391d60f3442780a900b250cc0f7943483db23ac1e6862508f2016402a81ed1cbe401c6ca8ee1026e02d40548059108208ec11c8f9d1e4618dc36941ed88f223ac1e6862503da016434d887f08ea3e646e8823b0e7216ba6e8c6a909de152425b4dc184d602226cac54328111ce605a80b30152016400b80230c6617742f086291d9609640498ffb20123de439c8d7c91d71894427847903da016402a8fab1bce339c726819d11d63f7406483ff1fc61a6c6ca8dc11da214fc3558e0900b2015c7a7887f1f1e08ec1498dd31ba250041114e0980b2015c7a7802303d6079c7ba8f171c0709e43f54dd380b2015c7a782930e5a43443b6934d00e23dd46bc827b2181374602c80571e9e02d405980a9002e008c31a85dd0bc218a47658f8f04b2024c7f28fdb1eea35e40f587398b6a1ce26e0c0591f563f8c34d8de709de06cc25a845f0a91365602c8fe30d3612da475d409109e189402c80551c9a11e42a18ed1026e103c7d5847f1fc60f4c34d877710c2206c349462587920f14427847903da02a402a88eb1b2a18946e0869b096a117c6e8885308ee374a6e8c1ed08f2213c1e283c911d636546e0869b096a117c31280a900aa37446e9d43f1ca13746031945303d937061e483c5109e11e4054805900aa50cc71f8dc1084604dc2a18ec29b2b01546c984771b29370647583c9078a213c0f680a900b2015c02a94331c7e3cfc212883b0c723e126cac4090152015c02a94391bd6364c6e09409084a06742a1853d0c7250946d58dd11a2a04dc038945a91d70f241e281ed109e11e405480551fde395c21184770a863b6c09b885291bf05d4048486d8bd615e2431c5eb266920f622e839e88f311e40128021002e20f427484e7073e21b408a886290f319bc348486d8042005c08a805907960f3c6f3483da81220f2431c0591bea0f146f6483d88f207b402c802328ae20f447588791c0621b48018edf0a46218a436c05900aa21b41e783d11fba3964231847111bd21e61e5805700aa008c1e48f5d1cce49a423b8f29047221e2475c0b3015206040ed483d8042005c27484e7021d11e60f6847911d6515c02c80551cde380c41e83d11cb23e642388d94907b016470184ef00aa008c8018f9b1cb60ffc11d829324d2374c2a28e091dbe148c41e88189cdf13bc02b805500460f2c1e48f5d1cce3e84934883b1e52151477348eb8152015447583c507965134928943f1cdd49460f688eb08f20f141e5925108ee213c6ca8ed2a4a3015c4278f5291d7016402b88eb1eb20f3c4278f4e91d702a402c805511d6329ca1f8e5e91d711e402c88eb109e4942475c23b03da23ac02c8cf50d56213ca258633201920ee204819d08ee20eca2dc0c704760a4c3e78a590dae000c0324d95847621e2475c47110f111e623c88eb078a0f2c4278dec91d707b402c80551b2a23ac6fa545988e2214aa2bc05928ae37d41e88df2a8af0f2ca2ac3c91bfd514e23b887888f307b423c805900aa514c7de8e4111d711c44755453878a0f2c4278fb0a8a351441e583c91f9551467de83d11f7511e623c81eca01b3f8c1e7900c88f3189423c521799ea0f3c6734ffd878a0f2c7fa4e5599e60f34673447989de016435584790a8e50241b0885f0c6a23166e2859f87960f2480f4479816602a41b381e1242e15120f6c479118a07b42cf83c9078a0f2c72a8ffca89f02a49958ff49cab39547f985331fd53ff62cf81ed1ff9506e0f591569ffb0f141e5944d28363ff2a26cff119d9506e1e583c50152213ca1f8ff49ffb0f2c1e283c9004a005c1d08fea8b3f11e40f6805900aa008c2cf8e031ffa0f4472c92690276403ea0d8f1c9ffb0164012801720060f341d08fde8b3f07b402c944d0b3e403267bc2972205167e0f6805500b2513472d88c508f233dc29d8edf026e031402b8f590b3e008c7fe90ff24d23c7a7fec05500b2396c29d8edf032a04dc06280571eb202d405980250dae1b7439181c906b6454c7cd82930e120bd41ac91bb0a16403c93783e31ff951361e78059289a213c7f150d78472435aa26c3cf118a11e40f68cf70a66512c02c944d19ce4792a26cff123c9512e054842499ef02a402c900b19ee0f3c1e88fe12022401472a943ea893209c891544384d64312a12c017236a507e2f086aaa6a319fc34e4ff1804a005c33383a29cab009400b8463073d217e05a80a905c5189601080170c49211601080171bfa044a312c667022507b6462847900b201540f683cd078a507c33384e70c4a401472c85391dba04dc422462580b214dca20901088eb02a40f7c633084907b6462859f08f2395429b805903da510c79c8fae83db11e4462859f1caa14dc29c94490a62509423f941f0cce12bc23088530d5621843378833018a016402b805526a23f747288f51075a0eac23a8fef0d1a206c40986cf03da07bc14d82931fe21894314885ea6a319bc1e4868d102a204c3ea87a326a215a442c544980b2510c76a50bb9d8e0f247624ed59da20f2476a4e559caa42ec1e49443288b3fb42a18ed8a1770164a218fe09cab016401080171caa42ec7f04e55818a509423f805700aa0f24a22941f095e1184429883310c23fe472a8fb31eaa0eb41d5866f08ea)))) (q (q (ReplayFast.packedGroup 6 0xf246ca8e7285f30be4030884085f3003c1e4805705f20e347a290ff27fa3c3a1c6c1ed00720be4032838d07b24ff4a0243d981524caa1c6c2f9001e07b4054805900ae3d2c8878f8d084a18c42cd912e85f3016417c884f28690be642782f8871711dc42942fd833a11dc09242f98dae1c0400783c9078a0f2c0f680551f623ebc71f80e105f2150c85b8ec308ee1fd217cc00f078a015c79f83c91f5e1b7c3a486d70ef6439405a80a900b2008c214938b0c3a18e47db8f85081615dc14a823b058a440c2fd825b266e3dba007c0a900b2003c17c838b109e3ce417e8fba871707b402a805905f2390409a800f28a23ef4a04853b28b23efa17cc84f05f10dd6135808485f3003c02c82f9201a365417b42f9801e016417c808f0d3612dc02c800f05f2023c72a853f0d56003c1b1800f00b207b417c808f0a7e1a6c1ba813510c2038423f8039020202cc05481d902be212c349881307161e8c428810708d61bec21588530e0219bc23d819d02460bd48aa438b8d2620543ea838b0662210a1c5c5df10b24eec42e437580b201544668e5885f302a40f794090a82016417c86aa85fb150c21142f98cce416490b42f79fc60f34803408f811e0f441e78fdc811f3f7c1e69002801f07b402c8057001e3b14759808f1d7e0bdc17c828104fa3a9c11c80a9002e024402c8cb10d5621dc274842310f6104476e42f98152005c04942f780b2015470980e100ae3acc0808dad0072009400b8d4700e202f417b82f90dce0214043825b1d963a9c87f81e70db21b0c869838b020e3b44222839e85f30bdc02c80551c2603840808dad00721bfc08384451dc250bc9278ed1079a3b7217bc0591a8e015470980e1007239ec05a80a900b20d841958ebb229a015c02c8eb303d60a5c05e8071004a005c121873b22961b1437587ef07160e84768408f83da016400780571d6604046d6910f05261b5c88d82f7011e351c73d832b260e3aea047c1ed001e016417b815f020236b402b8eb3221e1b7c3a482930476031c0548017011e096c19982c285ef016402a8e1301c204046d680571d66443c36b86d921a61b940638039020e1114a178ed107220e340438dc31a8e3aec8a18ea710724d0a007c1ed0072016402b8055027a11d417b837505f2027c0ca8e411c5e396471d83cd07a2443c11d8e4d1cb6397c36b86d90d364394869942f088a041c00780e504420bf443042f983da04f4062803900b2015c02a83d91eae39647cc80e1221e08ec14986d71ba21c0428e87f5108a400c41a82f887b307b409e80c50072016402b8055079a13dc0e387210db61bfc219910f1c5e0f647a7443380b201547c78e3b07b350bc0708445020d0dd617b80c503da00e402c81010152015c02a83d906ea13dc2198cd91e82390431281951ba213a492b91db27fd10ce1ba84f707a20f341ec82f703da04f40628433032a0d840e387210e0a471440044f78a3a374a219c05900aa009400b8ca71c9a396c72f869b28263b3a1bac3d905ee11d40f680591f760d8402c84331d2a13dc02c80b501520b6c17185e1200e015c02c8f5719e618bc355900902fa0a6c6be807106e913de02c8cf3004a005c6e2885f200618d41e786ab28263f72219c05900ae3d5c09e8101016a05140c39129201d0f6617b81ed027a20fa1bac05500b2396402b8f57027a031401c801700460be487f8f1d041a096c13e82731afa4c547bc42f9832a038409e80c500721b5c36c86dd0e021f3c86987230fea041c0e384450a3a13dc99d42f788ea07b409e80c50152016402b801702be05a40b082f71eae35f474a808f04b60be488582751e3a3de487f81e7052e45b217cc05900ae3d5c7cc8e09221e1b5c88d832b260a3de217bc1ed02d2057c02c80a900aa005c17b80911a590bde0af81ed02d201640548057002e0bdc0488d5485ef06540f680e102be0f3442a83d102d204f4062803900b2380c6b78d791b0232446bf869b107a3b3c6b38e09221e1c2436b86d905f20bdc380832b0fea356c03a91e11b861f3c21983d90ab60dd241ec025002e20f2704c05905260a5c1958f6890ab057c02c80a9002e024473d46d3a21e0a4c861462588ea07b409e80591f76374c42a44758c4a065402a8059032e397465381ed027a0404a04853308ea1b4c0c7883e8c4b02a43128422998708e4782462583da39bc3908ee71c121b6c09e80c50072016402b80550c4a38bc66180e1235e3c5c7ac46259c1204f406280a921fe3bbc41f84e90c493c5e29e86d29ddf016400b8023042632da773c1ed027a040492b8475107d3b2e00b91cc9cdf14740f6813d018a071c23ac0b302be008402c81ed1c1239ec0ae84e102d239bc4278d79079e35fc6c0853708e939be02c8c910d5538260af8e038152005c0484dd38a46509a64fc169193d370e03a81eb0d85327e05f808691fb00fc0b2810691d7009400b84e7073d21162388489091e1a5447e47398c6a4142369c0a90c4b509421244758d5211d42a444799b3e18820f6c47900b2015c31288eb079a07b47a08dc31eae330c7ad869b0e7251020f6c62508f207b43698dd30a7a01644228c9f0d55374ea0486d383da23ac1e68625109e11e402c8df31caa1b4a6e8c13723ea019239cc021002e117c08784e909711b4e01080171dde044a0f6c8eb079a189402c80230da6) (ReplayFast.packedGroup 6 0x1882916c4170c41485e33985eb0d5d47b673491eca3fb4bac31182370af547b6116859aa3c3036c17151db8d02165a8e6cde50c3e3772604c5e90be630228e2c5e90be62da28ddc42f274146be7cc91a789062cd2861c55321864eea84ac42f24ea4254224516d8aa6430c2b44c5b8a02316a8b2c395229f4adc40a513189e65122897d035213944ae06791668f8b14b43d887c4a233007c10950b3a166113a887c2d30519440e05b81e0a0ef41dc34950c3a58a16fa860c8270d2115e61d685788b8315542f985c08deb459437a50b7a14e1a34842c66f168130361ca907290ab2154606507fa06a218a82cc4d90ca61aaa828c9d906662bc2807c5bd0bd21f8c41786b082d72d544eb8b2b16e22cec96e816b25c540364ee833315e9402640b9122a007067c0ec4ffd833e02e27fdc815214d222e007888a9fe719ac81f4ff1938e0ccc56f4649a53a1e6c3f384490c9216fa7f2c2a90c813f7e5758fdd8666274a7edc9cb06662b8a7dbc9d706662bba7ccc49509022bea7c8c1c3121d3e3e0cf81de9efb4aac3f44f798552185a7bac66b0ce22b727b7d0a720622b72443c49709322562432c8650666221a7b4c0c927d13d6e20393da9eaf014c1d04f51817e47f27a7c19722612096060882483db032c0f64f178d4a4d82436c67310d93bbe06493f69dcf0dbc9f24edd818244aa76ac07127bd3b4e1c993a69da303148d34ecf8cea4ba2411c4011045208606488209817035c60542f7881e0bda1bac5df06e923f607188fc9b8301046e04ebf9ffa403275ec5e925ed3aee0cd93d89d67030c8f64eb181b64caa753c2a1266539fe216936c9cf706949a34e7381b6453a737c03f24bd3976061922c8e6303343984e3b85324462406c0371019356e2728d5a90df138c4374c9183f63242422c053108920f61fd883c886706ac2194e2f83561b4a64fc03f193d384e0d0812c9c1303d49f84e03836246ea6e9c0d5246d3746068923a8fdf02f43f741ef8b0607ba6e2c1ab249536b62e690849b0335046b380929af70f9c1f2843906f211aa6bcc3e71adf0f941c292989acf007c1f24d658aee1b02262c6490989356e0ab84da9aab1aa46a6c15709b219841974d41815a096401883e491e7105429348ed80ee23b481488f2914b07549db486f82ae210a1d3c4af0d4109c66a088a904e221bc446807700e2177c44e88a511220e4c1d3928090df220415d886e9a8f49f48144d4180ee01c42ee88a51122227494087ed0f1a35041fb4d2d8f1a200a3a0c6590d3909c64378d2d114a177c1388881113a22443a082090fae35042b84d2d9a5a1fa43eb889d1122154c2b48d4187262232138c07100ea177c440889d041209c2696d2811139330e10492ea99630a7c1194ca7805a006c1094ca5803600bc1d04c91860208c2605c36703bd301e0f882309383189c6cf8692937b031c36049bb8cc20c5a475c36d0765239e06a8094919b0aa42e786148d83499c36048c383d64f3a43fc04f022921ee7e48fd90b6a3dca43bc3970add218619a8a7688eb11d46a68e7e90bb139c23342f787920bda42cc8551816179c60848558bd617a46034853865e09cc8354851872e0e54517477b806e1dea425c9bb13820e5c4de484584e644fa421c43909b12106331837b107f158401946d58cd61b5241ec36f07d60f6a41dc587077d20e62e783e4906707e483f480180a6084413c901508411dee05e930f00c9156e473823b198510ce269851687b326bc4db820913a50eae06b81d903c20b6c171838b89d2507a1bac253050d0be62f586b1105a1d3c3f082fb0c9615ea0f7c6570ca219740fe829f045d02d6243848d09263122059c66d0aa24f0c34740178aee4fb2007c0b3002e003c02a83cb078a213c72940b3802e02d40079409016507b60b48374816b005c00780b5078a07b429e805501521aac42781ef1cad07b602a8ff1194902d600780170167213c02a83c50792394200bc00f00b202cc42783c50792005c05a81ed1daa14e41c5944483db02d405982f9001e0f141e4884f002e3fbc34d83d900ae3d440f6813507560e2c7c88fed10fe14c435540b58166003c0f681350ef5005e0598d950152108c0f681351066003c1e2884f0166038417c80b500ae147429b855b018a0e2c7aa83ab002e10ca1c5c1ed026a0e2c007455b80ae3b647588edb033a102423b855b28b63af23bdc4b707161a5236ac6d50d5d1d6634d85ae8e7312ec28a46d389a60572312c195019629622cfc24322964d322adc69b09ef18e42d74433832a038421987050e42071c0e4816906b635ec8a98d64802f14740ca80c50152005c42784330e0a1c840e3815f012110ce17e94471ff10eae0ca80c501c2443c11d82930dae1b6c38090e50fea0eb41d5927087b33fc467540b38166003c1e483cb078a10cc7f588eb0b3e51340f682f9016a153427b83d91f4113de02b8f5d026a500a219c1ed026a214c0f68135001e10cc41983c50796015c1d5884f1ea6513c76b8ed3018a0654369447582d205846a04433909e02cc29d81ed026a003c1e283cb00ae3d4c7f9944f10763b4a059c0a90846003c1e483cb078a3fac0f68101016610cc23b901d0a2a4ae4a17443383da04d442943d98e721aaa1c6c7cd0eb10be60f682f9026a0e3400780550796391a1c6c1ed02020be4461800f00aa)) (q (ReplayFast.packedGroup 6 0x50961ca93bb270b4e143ed4c57885a315a7fdcffb2849009601283e6a8bb2bb41988a70a8b308b42d04be1872e0e545f0545786c23c2a93ec241065d2ba693e8ae8a8a717cc33986aea8971a4440a87d527762a3aa23c397256d50e62a990a7102a1f543f3856b04c649da9ffc209207d4ff658f93e9872e4f569ff879f08914a361988a76a4fb0cc4536516d95ce0cc453550ef94f20cc457a4d79893e253a6b3c4970cd649f45a249d78206256a012c0250bc2359c4eb8d5594ce0cd44e549d7804a17841ea90ef278235e46aa93e913ad355601290ef251a35526bcc6a91af13556354833f0d4a4ff49e085e107aa45b46aa833115e53556a0493d506621e344e29277048235529eac9c927aa355440a8241287150261988aeaa2db45b453b53fd8cfe1af41f293cd070a13641948662a74b090493b528d804a43bc2f093fca1df00942f08d6721de275c2f0928ca3db4e943ed50ef804a17846b383d521de5134a0483970f1a49dc133826323d91e361cb878ca8130cd44e452c786622b82877c0250bc2359c9ed83d514de299453c92c7136e154c1cb82f521de512ca238a77212611fc4998103089e1e7c3c587e307e616e420785e5281219042cd85612249511e01285e114de154c2f08a6f14ca0e5ca23545189f21aba6b3c6a91ace3552a27c33513a9513619a89d2a58f178435283d514de299453c8a5f0aa60e5c17590ef0d12512c96393cd07ca0e14331544b872e168c53b944794c6126c9f252c78d124f6c9e58596a1df1784537855321de4b1aa22c5510cda40faa20c49716a550e63f392768af315542f98578a8670824507542f85d61a2418b44d589aa198aa13c33115dd504e1988a62a80b0cc453750efa1de29e2430c67f0d7900960128861280a504c19f9425936e0cc44e2541389ca35e2a02c02527fa21829ffc7d927714ff619f8ffaa7d32c645398b5f16ce0e5c041855127fa0fda9eacb1726c319b4347516d94de29948ed8a7090c345b46a6886113962184012936090c345b46a6802510c226dc1ea89d71392274c1cb855327d2430e2b48267218535362728d4c90c30094430928ca7030e149ea50cf890a125c62c4861a2da4f6c01283d527fe5014266832f0cbe0bac9c08553066a218453c8a5f0cee433ca04c5e50be646bc5385405a7fe00948ec8860a807036c16d53ff804a4ffc27093810aa647ac1cb833514f229b424b93e4a7ff00941ea8ffb0d564e042a991eb072e0cd453c866b27fa0fdc1f9816d081e4ffc867d0cf0d614ffe2f2863f06ca0e7465753fd8f121f5c2b45381866a29ba8f5c33514c93fee19991ea9acf3fec6b38d81270145b68b693fd004a3fec6b38d81139613949c0c15727014ff6012916d26c30cd4533516d804a09041ea916d20b2275c82c89c9136e274c1cb92770f1b1fa43f687d70f1a21dc13783f6a2db009412083d522da4a3619a8a72a2db0cd4537916d14c947ae19a8a609ff700bc1f2416b80960242012c07f20b205ac7fd91d9099a0cbc17891eb07ca009400f90f704260a1a8f5c0ab07ca007c04893609ff73fec82c816b23d63f6a7fdc16b20b2500c9fe8353251a4ffc9e08ffb13b54a3603f84e107ca009405c90f7083e4a3414453ffa7fa0cfc9e0833315e62ba45758ae115da125c1cb914f215d4ff69fe905902d647ac7db53fda0b24ffc4ed93fd090a27329ffc16b23d60ccc57993ff090a2b92a01c0ad059e0f94144801f012147ae16a828705120f9402591eaa7fb274c4ee93fd1391500606a8090a7ff2bd45758ae127fb154c1cb93e58ad240f485353a58f42113a8f6c87721874e941fb4ffb93a627248ed89d49efb4adc7fd46f593920ccc570464989c21aaa2e0c44102b613620b5cf7d067e3df42e0816b07aa090459592770fd21f5c2a98b0d276a2be20b5d0590c92275c5b88b190dea2dbc8ec84e102d51bd61cb866b0dea121459d46f587aa4a743c3879b27c9192616a824107aa49dc3f487ed0fae1e34324839710ee0fdc10280810519192612083d521862bda2e0c3d51efa0b54127824b27b62c545938b650c922d8c8ec84e116a217045ae85a30d0247b47348643279a08b437a45c196be09042f985c10ce61f8c41786af09f22cda324cb6516be09041ea866b1602126c1c88648a7ef4ee41cb8ae0a3b70e5c05951af8b46476a7bec24120b20f547ed8f7d23b213848d753f188220fca8d7cfb71fbe49dc3f4879d27e246bc7f853f1a7e20ccc57093ed15c94fc64e489cd27db0e5c8384f7d87aa41641208fdb24a23edc9f6833315c22bac7be8ae4a7db27244e989cd1efb0e5c93b842d090a3df29f4c9c913a645b61cb916ca7cb113c0b783f6a7bf0bac97f53db86fe0f9282cc4e502ae41629ecc15d24294f3e0d4815ca78718b435e53a78d0216829c5c07f205e11942338379021200ca9b6c501097d41064ad904115b94d3625084a512dd1d4e278875298a313e46285343803e0de49a153478cd649ea9a1c46b267703bc08648cf801e233a94fc7b3253d4cde0a2818aa6670c9465953158cee1ac2987c6710d1d4c1e0179305803e044a97bc6450d194ba606c818aa58b103c31052ab8f421f6a94cc6850b4149f693e91baa4e327541998aeca01340244165267834e03d40ae525f81b210a2928c9db06662bca925c8150d2548ee3f392378ff6) (q (ReplayFast.packedGroup 6 0x533c01294a9041229a45328a5f295624caa54ca0d298252a2793c3392aba13ccaad8025041e3c9caaf83d7161d4b7e96f86b2aabf389c79383d71592047c4a3555da5f244f401682f328fd54ae5b88b41163e10c41eb951b2a55533ea6785e914ea082450e54cfaa8e13cc357882b105a1f9c3d38bd904c629a452f94cf1265556e27983392a8e083c7139559167a2b6408f8956aab317a4357910d26ed53064918a07023e2842a29d47514f13cc6a3f8363005a54ba62ac4892aae144c5a794c1169231545a58a6b1e622d1ca29882b0faa330c5094f3194d6168c1078a1304123cc262acb4f298217a462a882f0d9e48b457e5557891255560ab84e52a8a198421c9553a9f251faaa8cb3b16564b76971949525b955265ec90cd0d694bd697a85baa9c31224a709553258e5544aa4555395ea2b84aa8d45f298e0f5c81487b910624472a70d4e122d9553e246934f2051553641586b4aa9704d471e4c55a23a31542f486b4aa930cc453c52efa5de14a25c9c6750cee2e4aaa3c6750cee2b324c7c4f309f2263a5ecc5530b752b0e5ec83311585538624494e084030804a3f54e1a9c2551694d954383621462aa0ca7925ba29a2a70c43929c154fe1048922aa7b0e54899553ba72a189a9d7c417275d52162aa867b0bce4abe10e857a9da7523423e44438062110a244c33f09112f061ca849514d62c4420885270f8e1f543c3887704de0fe2244d52728be2f0476994c9255e4b1c1c98411066245b4533815709ca10e44378489298d4da6275815726d1122626e84ef09114abe5718ae715c213ac21c886f02ae10441c984dd09de2b94244c3d509124aba769ced32a764b1c208839307ae0fcc3c287b106625212a9dd4131da73b4c56f54ef87ae0fca769c66515c62b84275841107260f5c3558ed307e6178c576878b21264f043e594eeaa4f501457554eb885a4f525e0c445178245b4a9392c728be53aca095539872a2bdaa93d52715dd4e961eb8397226642543cf81450fc64e9419753058cfe4c8a5e0c15709ca5384a7c929b09ba51fc28882f307ca4c14a534aad97820cc4556548f886213c4a479136aa6f48f41df5535872e44cca99d2ab0ae139965ad8ad1166a253c08f85011cc953e600e802d29f154c620983f2a5774aec3db552f8312062ca96c049022554ae5a0895b15ba530c8415529855a4f72a93cadf29d62b82a92c42d0c995436a868be7091a25a28d3d1a717e2121c4b65523a10624ca93fc66f24fd548624e8afea9df11fca77551f8bca13bc43049c1857e2702a8ec0f922795416a828526976f2a841988bb6aa3752348145519894a545aa87c6232a1e1fe2a8bc4152a2b0aec4e04dcd8bd23732a89c3d524e9519e40b9466aa23434c3b5550fa06a527aa86c48909462612950c495254241caa85c4b30d45542600e802d02252a5620a8a94a137426c89955078f6a1e7489955058f9a200aa70c15709ca5382a81d4e52a0301340c654ff886213c484154fd8bd24c52a7dc3e5003e53e608994e4a5ab4b5419754f784ca0fdaa70c661088251fc00e94e0a9eb0af415d8a28a9e717a433b86aea9e30e4483954ef89de149aa76c1e90d8a1cec12147618d7e1d841cd54eb885e0f5c24a8391082211241f9878b0f3d53a638a8014a9cf4a241f954e5831206340688092a07710bc81d54e3882a462e2f486209af300748c54bbf892e35e217cc67705f12e9e5d38bbea9c3044ca5c54df8cda2db2a6eca6718930cc45714bff910e128457c4ba789422e9a5cbd11d213a2e5a426c00f109902d65ff8887296e263405a8c4297ff31246bc8bfe989330f4624848f17d1317e03d802928fd2ffe5ff848318bd536e33586710cda2e7aa6cc415082e2bdaa6bcb7109e62d22a6acb4d09162ccaa69c411253d53461988a5ea99f10c484152c7a58e2992a66d4bd16b22cfc2468958a99719c43378acca993298c1988adea98f29a41988ae4a98b53144a2848d15f5531625184891295530ea608b4f09e22d02a60c4f909e62cca23cc41308f152fe504833113f552f6a5b94aea97729d41988af0a973529c0d181888ea719bc3a94e63823e398aa5bc4a5296b122c250896aa967029c05781e1227552c60a9947ea95f52bc24984a717e152be4b6848f132152b617882f30065490e03d924296f719c43378b7aa957047ca54c3d71cc940b620b902ca94f06240c680d103c1529614e8258a1ab041c86a81c6a9470de41f254a18bd2508a94fc4f1253e40a254ac4111529527e2f99334a55f0fcc9578526a93b12942508972a9371964229869ca933051481d4dcd9b9a448aa4bc3b90b3936062728d810319525608081b30311524e01982f11081524627c90b090db0eb4436548f8f6a1e9c841447b88f652363d387b4a68719ac3388ba2a4f749eca334025804a0f9a628c4f318a1009601284e310de10e426c934307c9522e8418958a9134a3457954878ac2198aa42d02914d1520ea278a70a8f7197432c947aa90351fc32d85a105565162a3fc32f054e0962a3ec4110a4d51ee11485a0a8f3140462c547787125182a3ac209144151ce81e868ca8e30de4960546f84122852a36c6670bc222caa35c4e3087251a6029804f08d5519e279882d2159519633282eb0d06198aa31c43115514a1e2f09286a8c3494c9dc4d478916351aa2fd42714e5) (ReplayFast.packedGroup 6 0x1126424844914e61e9453393a5284a2a2a224cb55089210bc2188c4088932cac5f0844906621e7c51687d927212d565aa842f08620cc45de4b5598924e94198942517492bbe947854c909316dc8b64827872a2f72404c4e90c161af23d2c42f28c51e362178431188516de17485b389d2142c6b78d5a891313ac23342e985d22d441748b5f0f1a1e94173866109120ba493d833f269a2d145b28b370cd631443488431102a204c3d987e7101240d481485b70b664bd23d2c7a50f1a40f424482e9269a2d1459b866f067e13c48608b648f4b0ba4413848915de1e945b28c51268d209e1748aef02ae13945b28b2725ba2cda3d2d0cf091630fa3c6c2e92a4d1226aad82e985d22d543c6848905d252ba3c6c78d09120ba4536906116b51e36174833f15d112262448b5905d312243d282e9293a26ac2518c0e85d31e942448b6f104e2dc417494d7268d0ba617487a5104e2dc42448b6f0f1a13ac330815709ba0f5485388150f0e2c1458c839327e1209e3d28a73067e509a3c6c7a50f1a209c24b8b2a904f0ba4175878d0f4a2bbc5b8884929ae209c7b7484985d21e943c68aef16e219840ab84e5253613bc179952f1092429a820cb0b276a2c7a579c2d906d11e961748af30cc249ec3d2855305d60b9ca65904114d629a452f94b70862457a820c2e90cc22bcc93d833f29860bac3d294cb09124574a5b90c120822b728aed4cb29aa42bea588a1297ff10bca084af395e61e9417482eb17fe29ac534848b22b92ffe57987a505d20bac5ff955695e70ba417586612a8a1e94a6594bd05d219840ab929b09ca13741ea84ef0f4a0bac178865f27b61aeca40945d215e52ac40a881d0fce1f3493b852904c629840e189328f4b122417482e705d6154c579866124f62b6c59f867d169a13c421888090f4a522a93dc33f2a8920fe2af883ea0c319aca3750098a02209a174c2e909125332174c2e916aa40241748a6d166a19bca37500985d253e25cbd06108f9221e80494a085d32e5ca5b8887172e0ba4335927a85d30ba419c82e927fe0cfc56e53ff972e0ba444393ff067e41065a0895b208210c4a5454098cce178c35553ff89760cfca6153f78aa64ffa174cb9705d212944998b9705d212949f2c33112850ba6174945ea68f19ac860527f95c61f549fb42e9910e2e5c93f834f05ea154c25d94c321de19aca63843102be448488e8145105620b4a3f88090f4e0794075847d05d21c5c989527f910e2e5c5ff915d94d2297c27884312062204c3d1952297ff532c19894e115c92f0658893b515f9221e93f8b970912221c81e94d5067e530c5a78b490aa629ac5889439214e4f9440e83eb22b9221e577888729862d245e08b22910f2e5c443815717fe0cba856d11d268e20b25ffc157048212245ff84e50cd65544348881510261f9c81a9277215a0f5427784daa4ff49fca045393a726204aa04d40922da1ab45cb815709ca51d45348a6709164b84a4a9540a8eb055c2728331298e4b745715409910e49fe81e916c972f2bcc19c927f091250245cb814522422cfa5cbc4f3065e09045cb882b0fce2dbc2a995550b7d50265798489067e2dda93fc78d09122d3481ec1570cce10e443795450d7208025e2c48b24fd2abe02991c6910f1e34577888716e229e424b94752079221e5778b308fcb2f141988aae8f1b556c2448b59091229dca678aef110e0bac173866109122ddc2448b6f15b6154c33b878d169a10bc27987e50f6a555425f478d89122dbc2a9815709ca13741ea878d1639221e57994cf15de360419c848916ee122456d8b4d09e64274415879b110e54f45844d8182ae3604a3f4af389122bcc53b4aef867e2bbc5378aef2811556e2448b62aab344b420c555786622b9a579c33115e555561eb8b1caa5718249e0863d241a18ea861c75d0dc51e361cb878d218616fa81ed03d0d25167e148859eaa4b033c30f8295218951bea3794aaa9f312245ac4aef867e2bbaa67c489165d2bbe5778ae8a2bf457c818528d8cfa1932577d4dd15de533c94654e19a8e0f5c96354cf892e0d3c1988a5f14d240c421688150f3611241cb92c6a51b2bbc244928ca9630824a554aefa9ba2bcc24b8aef15ca2b8421693e895e7122457954ab8d1a40f681e9376a953420c3d188129da719f47695389872602ca96fc6810b461a7a769c11f1da521de955887697bf0e5c5ef4ed39da613025efc39517bd46e68dc87d29c4f19f4a9244898912389c5a850cda7121fe2713c4891c4e2d52793c5010981399605287630a09389e86684891c4e0cfc2898b5b16863c9c012833916260f5caae8e649e4f0ce45a18a6d166a2d5ca5485010bd2098c79392dea9532cd45ab95470a025562890c6750862140489086b2a75f00b4a584c239846140461953a18a02308a96fcad116b653cc5ab50cd9c4e0cfcaaa4f31863622e2793d0cd17b1389e2448ae89b031394a7c4c55892a4eba5e0cbc115f91de63bc87da891353842448c5516ca36046288b4506722cdc5af8ad312a210c484187a50f664e841eb8b149b03538419c8b930912551432c8661087211040ab947f003a0cbc272952f1e62044c0d986a11b0211fc6ad84ef25bd3156a7083390912555c2898c552a563c9c19c955d09e62cec5398ad712aa047c1078a1b0412389a793c3392a560ce4aae84f31e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x26ae2ef898d89d21aaa4aac08b05a60a22224c43f07c90b9622482e5093a121c5fb493b894e2be249bc49b094e2612455c8ab151a129c49d48ab891e124c49b4449988626342488bea85cb25dc2418996842b0854224866705d213a417286ab0bc60ce445548cf92aa2c140318a1a915722ac19f94cb119e1a4440a88130faa1e8c4d5855315ae291c5a449aba9962f044d58ac9276a2b1a4d5c9ab276a2c3c3d28946919f2dc42a99473208122ae19f82e909d2199c35581d50872055c43788cf132a06249d484ef03620bc417993db27a6107c09694cb21822d0456e895b16162c7c08f83931155291e4aa87a5167526ae4a287a515f522ae72883c91c990b9617484e90892199c10a86ab0bc622ac19c82e491570ba49b981d509d215342a3841f03620cec2b7c88b01710b9610a82e909d2112433386ab0bc60cfc9b981d5095e55745b78a7711562cfc4ac8adb16122c745bb811f072615bc5a6843902ae21bc17288cf132a4ea40c581b108c20bc416c8d41213e388c71c825d1c6915be33e843107ae14043d2948d097d085610a856f2992517c85b88150faa154c82093b50cd62994a588a0c8adf0d3c2b7498b95be16de2a993b48adf517ca65868d102a1f542a992c7276a532210ac44905d213a42b785b70cc2196c17882eb08ce042c9918215063e3c44455898b27163f1c4ca8b6f07ae2d324cac15709b916dea4482e90b6e15bc4ca84490cce233c59193af039a04b40e984e90d56057c4d5885d08da2ccc32c843b29364d4c350932307d218a431a820f06560c14a2f8a47159e2b9c2da8f351ed6357c11c8d8f04d61dea4d5d0930cce0ba44678b23275e13a435589ab02e6384c341906b28fe0cbc34e86a1060a00c412091e50c5218d41f483bf0a8a13bc5aa8b2b143608245394b559dee3cbc7928f291d0238947838f1f052615dc0cc8820965743bca2e85f32a912c8e17484e90a8e06c428d4995932a5222467c2e90872055ca3f8031119d26ae0e6817325a9265617484e90bc64762467c4e911470f9426e42e582ae0b92427c0ad01560d622dbc4490ade2c8c33382e909d21aac1a78353260a16dc330865b05e60c9c4ca8b2b0262380c1f389aa8b6f0d4c1a882e909d2199c62f88cf0b6e119c45181730a9a213c93c48a386a60d4417484e928fe080401186b9114615122dbc8cf05d213a41a78353275e04c42db8667260a1aac32c843b08b62cac1f48e0316660cac4d5c31f1c8e3f547e38f710b6a2e84632811f13552cce17484e928fe0074a7248cf85d213a41a78353275e04c42db8c5f06a21194236865908760fa4991831f1c8e3f1c7d8807706de2ccc0b9854d119e49e2599c15f20d651fc7478f1103ca4c4c074804729d12cae2a2862b0d792c8e17484e928121122573cf631f523e046c3803b03ce3b72567cf9f1efe360c01d81e91db9291e77e8f250b6a3cba4c5c98b1549228e20f8fe68c9b154c2dc456f85d2112425794888893112419c88a30ade193459593430d1a20545f092b68f4b14043d248a38aa60ba4224856f11460b9c17982eb067e291c5738acf14f219ac5ff944a959f2ccc2178553159e10bc2a98add16462c7a573c33f15ce299a567c66b2821228e224856f1b020cfc4518a790cd6299c567944a91470cfc6c08ae71666228c33594b1274a2832451cd81067e2b9c4518b33969e19ac8574ae7966219aca588a0e914710bc9fe464d867e1126a2f94dd08920bac173856f1146154c57392c7072e0cc45358a5f085e19c43264ae795ce2b14570842f164719c49c34b19823e391a224d45f29ba36042248a6b159f4e945324449866215bc22490ef0cd61a4493f881495530a841ac47a5886242022b7c2e90f4a0b9c17982eb0ade522419f8b2f148e2aa2559c39716a92aa658e8b6f15b62d345bb83970aa610bc33b864c948f075427481572a5d28f68cb9312914f0c6c34f456f85d213a4179856f03aa209a2b7d45f05d213a48ec85e3073a15bc45182eb05ce154ca6e916d085e229caa3864d145b0e5ca9c48a7963e2d0456e83972519228e179866105d213a40ab94fb09b915be17582f30cb60b9c33082e909d20c9c4ca83e70ade2c6459d88a71656228c56b8397085a19f4326855116ce424c5168827865254ba2b7c661132a0bac17385530ade209c21793e92a724f52516c1cd0a722022413cb33159e209c713456f8aa62c345908acb14ce2c8c57c867d07ae10c41c986c91eee1f4c3c2856e932b142c94d498b841228f22b7d4f70add25ce3ea92368fcb17a485247a58f4a1f9419c8ba5028a055c554898b085e28b45f08b7112e644cc3cc87b1098214044ca8063148d28b69d28b1f161e10bc2808a2c9317262c5908b310a0210c455984c10f6a1f5c2b7943314cd2ace586839315f12aa65918aa916912ab634d8f1a95532ccc41394ea8fcb2e940a281570fca2d245568b7115522f241988ab2955310bc28084c10f6a1e748998397176d262e4c58c4e8fcb2e940ab916d0fca2f745de833115511f965d2814522421f925eed3a5258d1f963f293a517760cc45534ba585d213a4aa94b918cea2e5c357497397ea2e1c5ee8972931731045c88ba513152f762808ed2974b14045afc4311da52d561ca8be2945b13043da879d22660e545bf8ed312cd21261c99390904f0e5c41347a5867e) (ReplayFast.packedGroup 6 0x65486a556f89c213a40ae542989d650a2ab6c04b236941960289064a37310bc2a983970ad20f5c8dc556ba776126ca39555f80a21192847d071085a423a747c43126e1135626a832e9cef15747474d37aabe39dc69b47278c5e2332105c72b0e4e082aab4c0ef01e61362ab3c4eb08d55596301925caac701f41549262aac31a9c0c4555f82d234da6b2c40b1ac947ee05e80689cf3151406c85469b5712bc34e4d459b5605940b08d449b5734e40b48e789b4f185c8fd86189b4734746d381631b61350e6d181631b5534de6a181611a6d39de0b28e76aabb08245b14d9f9b3e189aaadcad30412297a465c5b5119553a601d94e8aaaf00ec0335555855e185aaa9c141026e391a93fc14124fd554611d872e861708cc117830b03f95526016810caa8f00ac1d05541806e0212a9ec0e9024954be599810caa47139c6fe550d81d20522a83c1af29f703b409654f99c020f246fc5117832a04dc88b4e0587963812a7bc4bb02b953ae1be83a0a1b7436c16154e9847a0192a70c0db0849537e23984a8a9af0dc420183b0a9ab00dc03354cf81561092a66c339064143ee0d7812e9a6b01d40398d34a18f07a412e90fa93eb01d4148825d218d1d9e3b386ec93c7177c59d491b93ea246c0e189e2a96f253c4a584f912b50a960fc82a5045952c63408233016e04baa57d4a7295306840c454a1801a004c8ab49e58bd6218c15f87fe93c313e448ac9e1038606fc48a49e192ba06f44f0491f923e2f4c4b281bd13c9247e48f89f70376269248fc1c3037e247aa4ec40d0802149aa4ac40d0c01522e2f08286a903138428584d88bdf17bc27e86aea8ff03b489e5475855a08ca43cc1ad025d216e063885b00d11b463688878a8df18242cb546387f6106a856c48b2159113e081844ea79719749e584dca89713948ec47bb8a0a052438887baa87b104c1c98621272a15a2a1cc5e928c21934a19c3eb0c4150a68178464a84f1f74417542187c2135a886c863221a4baaa08c0cf07fe431a8aec5530fb21f8c8ae856aa81317a481c523ba47616e2a03c0531b054ffe2bb8fc0937b0a4c4de53fd833e01ec9315183819e460a00ac36f008e00529f8c17902b94fbe0fe8230a7d300e40718161018a4ebe0a48f6300cd324664883bf2a6e00c41858230a75310249f753a587fa11cc9f7539380fa0a9405c538b88060dc41d7538781c6064c0a4522b879e0fbc915534d8a42065c768534381ea38ba97ac8e70122007c025837507c91bf601c86fca3ab06748ea4f798b9e3de296ec0d50122007c1f152d38c0a18f2946c6050ba9210e2718842a5171e6c3ba527f826e389293dc0c700d148de2ae9102a42b196435c929a886b038421a847c9c935084724520f87aa174a8fed41f05d1472e9c98878a22f03140e2911700cd46ee1e28feea23f125c88f51978c46367e6cf868ea2db016402b8f4108ee3d228afc7d50fce4bac8aecbd9040a0904143510f8bc20b5431e51058aa220ac416882f0faa1f8436791fca207177c94550df8b2a2f020f6c03f03d941d609990749d1f1774747499589ca26526e0c0c11b8139be05f8e6e959f139456750cf89c64b4a860c0ed1c2542de14b91caa15f0314a1e509f847250a2840c577267e441411248298aee20a400b5075832a3602777c3cd007a019a397c72f0dba365e032800504451fd609b8eef0792417c3fa80110006365a835c98d05d1418616982cd01713e062708f808abf157c1dc50418cfe0abc35e503d896a337a7f3d06f16913f563ea85709f8f01441cf4fa98a1e15227cfc2a3265d0d261a4834701713e0628585489eff377c09a8e469eef13cc84e4f718116443a7b7c0ad0c2d3dae03d807f09b93d9e32c865b01fd2eb603d807d015e02c490a4bab975617cc5d64f638e221b627adc49f093625aa79ac1d524ad30ce2758c3300653cbe05691029e4b063c0c580ef262d3bf60d181868c8302b421186409df7541c8dd4c17894a305a76ec6070ba93b4e50983d714193ace5078a0b07222832747c6030ba93a0603d807d065d35667b38d591df5360e03f8d829ca306c428b4e4d847a1dea71cd1ad0b352b3e0aa8ace9c6b146426d4e27853a0a8c2ea4e238156108a6c7c0b721bd361e0218eb29b070de40194d5f9abe36c409b8d9a9b0303840924d6f85aa0a326afc135027a385a6a0c3211f4931be2da824498cb0e141f14c5f862e315e0d6812c98933e2c11d8f46988b02ac28d4c43855e186a460c477118130fe272844102aa228a3c6c78d18ae31120a8c15109b130ce08481532971303e211864297ff1a245e4866297ef00e40334bf58b6a3d6a5aacb55280e3bca5f1c31717c303e43314bc985da2f225eec04d23692f46056861a96ab08f45aa4bc985de00ca5e1c61b0c812f06156822e977b2ef44b484a517d12ef624f849712d92ede0e18bae960b2c14a534baf882214ba5d4cc3307ae31ba5d3c68306352e967c68ba184763d2a5bbc4eb205e00cc08484669337266c5d78bc3092a2f424cdcba70936125c5d4498f931e266c280899096e33e64a864b6f933a2d9e278899896ab501c79b4b4980a2044a59dc4e923b12cce07880f30cc52cae2ef91d89647069428c4b05834a0622573c21d20e92b5e34d8fae959f110426c4a8d8d1e448ca6f4a7385460b8a523cb1b08222c1a50dc33b241d)) (q (ReplayFast.packedGroup 6 0x323466f8545132e4cbc1fe805919b1323629c8ce107fe325c36b8c8c992f33840ce80750e021f3c6c0829722da3a9a647c17f190d21366478b5901fe1a9c33382cf05aa54b46568c9b027a5584ad2854d0a8e21348c84c8f96b203fc332866705aa54b464d848b891612e466f4c8d8cce3bbc1ce8cd696b30b546468b59192e0b5c16a825b101a057c3328667064a04446478c9a992f325c064840f16b217841d28205051600ec332866705ae0b5412d8325191a327404286e7220e1b6c034823919c632fc31795cd03f2437c672857319b210047ad83b5092640f264ec665064a199c0af95bd0222326c0b48135195a06846514c978cca0b5419295d319b9324e20687ce991f05a40b28cad200632a25acc66505aa572c31c8c9d0cca199c16a83d1064a40f21d2c6650bc2324c64b83a5081e2d64ae583cd0c5e323c2d54b5999260b5464683a51926325c1398f17243e2d6407f82d7059e0b5412d933319560fc43328cae99570324332866726b60c9498b8c9b026a463465143a59926325c13985e12b9e0e92644c0bd26b50e966448c9704e6324c33285e10c3a572c2d586390c5e15cc73b8c8f192a333c68083c505320e946794c899926322464a86391931322616a80ff16b2325c655825b017a32249ad4cab8cca199c19293171936337409f813519be57246514c8999260b546448c8d8cca0c946464c899926325c1398f170cca0b5464483e519560fbc657c32519ad32ae332832519b532761928cdc991309cc32885e10baa18bc3188cfe990f012408a4bf587d633ec2da87910efa0f725acc2cf05aa2d6406280bd195644a46444b598cca17845ac8bf5190e572c31785ab193a09f465a8cb9236632da64ec667191e0e7465a4c8f8ca2096c13995c10baa33ac6668cf107920a6467395bf0b1e4f6c3718cc119d2446c0f58c6e990f2fd407f866705aa096c6498c8728c632bc64795ad101a057c0b4887f1939518e1398f172667199c9024ca185ea38ea64bc2d5190d2fd65fa8c9385aa09f4643c66526652fd616a8b5917ea00f407f86a70cce18746508c9519160f3413995ad1e2e019c37087970e62325c67d8c9307c612ec2698c870316064c9f4887f190933ee1f59462994303fc33282d504b6187465095cb079a0f142d5862f19723404679857304e6333c73b8299074b4f6c1d28cfa99431994999803d0cce56b4033880d0db2057c0b486e510fe468c65055ad8cce04f498b8c9a97eb19941928cac874b0dbc1f78bf481ff199416a83250042009c87b80ff01da328c0778ca90332329c65980df005e006c01080270d4e199c32981b11d4e338426c8111195201cc353866702be062c13a8ccb074a0f8c0f48cd719b6005425e8715029103fe01080270caa194c16b82cf2baa56b407f55d5abaa199416a8325193603d4ab081a12bad55866548cad2ac2058448755d78042009c87b55d585aa19941928c9b004e0b5c1678135027a328c8c68cac96b30b543328b58aba718e467155c98342444286fd0df0b1e18ea7adc6651611326e332832519352d6631c95c8932f03241e8841d22b6019a245c9970cca199c5ac848109162cba5acc6651eb612145ac55d1a25a106aae7c66705163c5c90255cda6ae4d5414555cb8cca0b54ae4c32519c5571e18e8ce29e2f00c400f8f16ab8b46cc25a8cecab870e7464751b3809a46caae0c667073956fe6478ce727b61fbc1f68ce8ab7b199c08881d9064a32b409e8c9aab77296483c946f80220eba514cf1304723d2a4ebc1a9065d24b64eb89dc921724b448549b58cbe173419749b1840a0dd2496c92d038606f44d8492d945206ec4da490b925a249c0df890a9c6b145c71a80b8a5b74b6c89954338992411234ac5dd26a2207c302943310c218ec27785370d294df62f0937c9b47197432c946e91cb105429748e180fa239473b88e0889710b4242844a88eb11d46d1521180f201f49084e35815e01fc03d8e349b6f09941308db6ab73196c32f8596a417482c2eb4825806e2092adbd0150c8556d628c84e109b9484e03e807b242556ce0b181c6ab6317848ec54878d0a521aa39c66f28e64ee2ad7c27505420cbcad6c1a9017156ae12983750516034c048432d865a198aad4c52106bd569e1cb93b8ab47568c67f4cb7879232daad2c6650cce12d2ad1c3c919f1568626981e2ab3f28545a8820914d934b669683f8ab3b1da43d64f5b8cce2c924cbc13f0cca3d6c4cb559b9292126c4a24f5b8cce3d6c4c255998bca440a4bdc39312f5565e8c0938aab2b0354212559383aa151aac8c2930445563e36b8064ab1b1474213540781923bba76ec1f3280d1a9632886a51db946ce33391b296df03542a6498f931e2dbc4d2558b8bbe15742ea52af8cf64abaa19c5dd0c0a18ecab8863c94bb067c52e539f8bce50cc9cf558981de38baac3c08b05195616158915ca483199c920558385564f721c2c385099e0fa25f1c317035a2f8c0964ad795ae3faaac0d2b7253955fe1878130aaf7198c2d081fd2af555f6127832e9e3b0f2c78e51e3803a478aabdc2ab061a08b2abcc2ab060a4f72abbc60d10c154eea9d85709efb0e447be4f3d9e7a08ec11c8f089e7b3be411e8f3caaeb031c14880a4aae707c493448b38cce22caab8d20d10c1508e2799422972f10b433a911d09f212045cb50d581c2) (q (ReplayFast.packedGroup 6 0x34340c8876d0dde1b6c11d8eef1a22344cae4862f20c5048e9848d1b019256f468b81271a1a0644adf829b0eda1b6c77780671a2a00d48db40098ae656f468b93091a36064409183bf25960ddc68c8d1500ee39c400491670c3a5752091c1271a1a087c10d95bf21b21b0a004d5c92612346c0938d0d032200f477791710dae087438087cf00e600246838123034e3412aded5cb2b79575668987591a41574e1e09208ab97574c23b95caaba74c2468d81a31a120ff406687f4ab9f18e4a6755c18812570468b5309824e34340c88d21034606a40d895bf1a12341c68f80c500e64c2468b95c11a26493c9198d111a2a0a4c11d803d21d5570620684051a46573468c53098352341c03981a31a1203140d88d1f035a341498495bf1a42049c6868191016e102423b82fd28b6230482f8d11052e1b7468790ff2b82342aae6c37f107557061398e72a1b3436403653e3a46634528b8d5c9032243ac894c0732b9941a606394e88d87068c0d681a91a121b0c6824127824e02dc9f18d129033163c1174127ab82341409380c5026e2064691912903e2342c01d80650dae1c040c881a922e24c240924819826e206401d90691a152066adf8127018a20648b795cd8352341a093d5bf016e049c671cce10465049eade8d210b12348c2c78d170816338c09395cb8362347a671cd21015602dc11681f11a1608f46888d1319c60b8c2d1831c99c7344c11e83611a21049e68b84771a4615cc0c882f5024e1c2c3b99325076e0184006801121e60a646715129816e44a411748eb91d63452ae4cd1d264e05040d08d08ab7f56fcae0c1a31a1156fe09b95bd835a3412adac4e708d5521e68b941b8ae60ef29f1c30928350dce205840706e6345a992c4770769206617a82a51a1e0a6403a80b7045a07c4685823310323484205858f1a2d41a669080c5016e07c49f1934b1a2e15cc2c48d2308163bd49818d148d8741a468341fb85ea08b2090c0c90de5008e0fc8d0f00ea07c46858d052b6a0aac23b8d1f036207942b98c8522e2348c205802303f634640908d1b2642036c6848d11047a20620fdc1f903f6158401886c3290e3114269832e8d87133c9928384804700a401180b882430dc401d916b10421dac09086c2a2e344a40fc8d0f03e2342c018802900460efc68b847708e6347c68e91ab0d7606c48b88e7b1c220372adac1f91a1e07c468580310052008c14c8d232b5a46ac68f84771a2e16541df55ad8532348c1488d11225245c2671cce31a1d558606d9174a8c70a94687541b845a00b489e5363853e4d541198dc31a154d6e06b918ca6670fec094c36f07b9002e004800b025144ae30f912aa63f48f40e44be181ee2f828b8c0db1a364ccc05d80db1a36035c684931f1a1a02b48b88d17074a08ba8b8c0d71a1204dc0ca807501b6346c05d80ab07921fd423b95571a3e1b5c37087cf0f2e0a6469191d30d7618748b88518a6670fec1fe8d192596345a98fc075026e0a5c11c90d710320bd41ff84011a26347c691930186c2380a91ec1371a49481e148931ea2db11dc692516399c240ac894c5891a4141361ff904ca22b06c435d85cf2b6a146a874cd1321d2342a86fc5730c3240f63178d20a007187416e4f5b87920f2c68d85371a393c5e1fe83fb0802345c68c8d231c7716fc9654e118d7614dc28c4dfba47a0ee26e1c2391a260c246864da186f64c026c5cd130612341269bc0f5025920a60ce819b1052341212fc25f083934a61b08d129a4b04c46824d0180620ee2678c1a3075533a6064806899cb0aa42e788cd07ca0f9c01884cd283e096239fc25d046e0b12188c3091a25097e1e4840b0fe645ac1da825f1a3213ec1888d1e8bf70a64122873f0bf5338e1528ce1860a344a660c07528351ae60298c850322065c0ca81931a3e3414683853700aa01ec07a85190a2a4be435c84d1061e416c6604cdd819e0a6c11d8cdb8792359266ccd210c5a109266bc07500e6333e6878cb78656341a3f8d1ad1a2d16fe2c38d2086e746b468c431187fa0c443f8910707620dac009836d06e63452188c191052a187c06783fd0bf617fc2d886ad0b7e0ec48838793083a14741f28433005e341c0cc8d05062204c22dfc36b07c90dce14a861f07fa41141f284d30b62341c7ab81991a1634141b98d0d0aee08dc2fd920704450dce1888cb684bf0db468a800d06d60a5430f80cf07fa1be437b91670eae452c12f85fb0ae615dc6868f571a164bec9ab8d0e84bf0dc41b683730026033c1fe83f70f0a1f0c2df825f0b3d332e20593cd1a4520a697c8d0680b7102c2bb81eb00ea0a6c41483b10ed61dc488390d11c760bd402d8cb70ed933061bd803280b7031402d8d091b86037c0954cb7832204ba657c57706da102c1db427d84fa2f72656c58526c532ae045818e977f0f141e48fea977b2ef45df84a70942261a623c49f094a311a654cd371b41328e764813b1c2132768188b9c993704ec09f81411b15322e65c8cb507e2322a64bc0c52229323e647826504ba34a2647cd2504c2387a646c933136e040c533415189ca05425acce711bd521364268dfb07de346a426c3f107d63462245c0c922c633ea1d2c031077d03fe33282d5064a2d6413a8079074a03fc3328667059e0b544268c8f1936332c7098ca309161874ae9851d026a00ec3538cdd0192) (ReplayFast.packedGroup 6 0x47fc68b84770e32037c09b8a58918315dc11d814c8c03031c1848d05033a47fc68b8477002e341c38c802f047605342bb8d231a421804429c07500ee343c68c85cf02b60fa2300c3091a0a1c640ce8d1323fe345c23b80df14b2444c09b932705ea34241b19154829b49cca5083b6802f47fc68b83091a0a1c64039819924fa34344608d1110a6031c2b980171a3e11dc20486f90ee60edc009823b22ad005e01388c10042214c00b8d2324fa0c240a28f6723fe345c017801b0d76053420183fd1a32346c665859d0c5a3de48b8414d802e348c35d80271182344430080210012031c05c83091a0a0664039871901be1bc4388814d09763112460c0171a460c24682819900e647fc68b871901be0084013800905464bf405c80d701b6342468d813707fa344c46090f31a3e0bd49804853828a00bc00d8021004e45c48ff8d17061234140048145002e348c6888601222a347c23b8027004202e406381990e3201cc93d86f90f7e1bc438880df005e214c3568509097612f468c85cf07d1214e5e885cf10a544560138021017200bc00d93e1295a4454197527b8c02005c691814523fe345c017801b0042009c0048409080602e468f8d1927c2173c8b8d4ad065d18061dd8017a4fa34341848d05033247fc68b87190aee102c8b88021004e002493d91ff1a2e102c93e8d0d0aee0c24682819900e61c6437b86f921a21dccae586011a2208ec00b8013000a0edc08f90ea8c030c24682927d1a1a344c8ff8d170816066438c80730df21dcc37b87af0de21c44ae4857701be00bc004836106b21ab42ff8601029a18742d884bb23c2346c1f4916b1a31572e8ff8d1708160c2468281990e3201cc37c87730dee434493e8d0d0aee037c87995bfab7e43d2ae4d1ff1a2e102c93e8d0d0aee0c24682819900e61c6406f82f525fa1bdc37c90f321ea43443b995bf844e004c03183b0a6c714dc28a527d805a0aac8fbcce10459475635d8c44a2e30a841538d111a1e031c11d8cc0a2cf4c3468750ff8042009c90650798c3a187c8e98d22891700f424593d11a313aee1958d0e936b08ec3938005044116462df8d2286230784684430986220c241ddc2af1a450c26188830905423442184c3bb1a1a344c18491f6877708ec01790ff018e0eec07a8d0700e61c6401780090772345c2bb90f505ea04ba1ddc311015a03d468380f901ee1c640178021004e02640cd81931a3e34248d58ea70556348c6888d0d04760eec68b8d6519ba3d6c2118d1a877732141dd8d20862300bc8b885911a46459c0138021001202e405d83111a1a03d468387190aee102c4da8d09032649f24dac0bb19b64c822c8c0f501f203dc64295bf0b2226d4331472b8e5644241244591a0f2164430c861d001203d407b95bf2b9234648b38027004202e405d8d070e32037c18a832f06b20d6c16c8d1105921d143888ebb23a9164664280f501ee03e4adf95c91a3215cc2c893631a2d57262e7832eab7f41e407c80f7005e321462185730b22345c9b183e51a314d8e8b380270042002405c80bb0622343407a8d070e32100c93e81931a124c841e486c0a4fb01cc87a82f510f141e60138021001202e405d80f51a0e01cc07c80f70e32037c0178c850d6e1aec3318d1f033641e468c840526c5459e07c80f7005e321469091670776345a8b3c0270042002405c80bb0622343407a8d0700e61c6406f802f22ce348c2bb823b0816344475380db1a12346c0c98d13014a1bdc410830706c21c543d78d19109e053435684bb0c0216c41f451678622343469080f901ee3214656927d1a1e459c30c862f2b7b08ec688516781ee03e4656802f005a1adc8b39246a4fb03d407b927ca6c70294984c7151d75493e689924f1a414bf60108027001249ee05d80b8a1ff102c8b84311862243fa8fbc009025d1c6638c828f005a08b46708718a1ff00b411648539d76346238cc09b051e037c017801b0042009c01680091a1a0a6c14982971a4634446878ea701723424a56832b1a0e1c6412c885321ee342c97e86151a3e47dc07c84411a0a0fa409b8d1921fe3d8c75d51f7990a32b469047199a1a0a5c687832b0536348c004871923ab347c88ac6bb222a110428d47199a1a0a5c687829b1a46173c68c85b10656341c05180df005e12f475d87190f060f7c1b891718772345a8b3c6b70b9a198a894c6bd0cae174a86cc861064541e62e583e4a09b00240964dc3825a3412650c19720991fde200840b080e346c68b8d1900fe1fda637cd210b1e0efa393c23b24f51bbe1fe80c91dea04dc6898d05060e43ea361c0c50282019a1d5c6c3032e342469482a1001232141d546c387920324205829900ea02943e786f920be1b5c3b986c30dde15dc68693551962342c17a803b00d24d8c682847728de4752377c0750532102c36180c90dee434437c87730792002436393251a0a4d8c6868ca1025d1b0e06486f90ee60f2400485730d8e4c94682812d025e370c6538d0a843f0a646374127a0f20eba004c0092612346cade8d1702470f349f14009a612346c00483fb1a3256f43f84009a25234840d18d092612346c06495bd1a2e049c68681231a46161c8218d1500120a5c1498d0f1a2206c4adf87271a3e3bbc426852323ed086e3cb8418801356f468b81231a46161c8218d152612346c0648009024e)))) (q (q (ReplayFast.packedGroup 6 0x345c68d83c91a4200241d58d0d03de0c248ba85db1196348a1d5c2d122d61dac8848d2103d6214c691821f0542453202dc05b1a520a8417143118012217c8bb405b801201fc8ba8d0d1a36345c690862f1a460a6c46182391a16016c16a8ecb05b1016e690862f1a46346c31a8c850d560a6c46182391a1623ac68783ab1a3e0ff41e480c905a20024a198d1506da3bd402d93270a621bbc18848eb853a503a461c0c919b520a63d785fe874b0f2467442d19a4223ac69082d110a6348c4148d0d0aee345c02c800922ee032469082d110a6348c4148d0d0aee345c2b992cb1a32343c1d28407079a0dbc8f78bf490a718bc53942d1905234342b98d21118618bc1688d230aee345c004885291d73ac468d48c38ae616a4690485380b202e401583be905315cc004829f278920660fe822e8eb3362c8b64127852a1db2006c3fd032a04e41e38473024e0034add412782720f1c093472fa292347a093c19508e6049a38cc3fd0782470a384c8290b2b06746c543bb868e34821d2d0431a290d1e1d28818848704dc6c542199a4218b4689870904321d6468e42199a42161c68b857319b2086468882430b2a343411d82931a12031c0a083bb00da1cbc4de86d70dbe1c8c05095c121ca1d241a38d1f044a0d6c17a8e028e13336410c8d111a4218b468982430b2a343411d8d090e12418c68e814112511c261dd85ad0d3634722cac0ad0b12338a1a3c2c3066a0712121c00901b2090c11d8d0d06130ab42c493c48487189468e80d9018e18b418485951a1e1b5c88d83471a1a0ab4121462581b2467a2cac00b001211fc1dd806d025a4c9a1ddc3cf079634541138d16868f439467b8573055e18542d890b686130364316800900fa0aa4ab1918d00b2003c6828d171b2a3474993847300da46049c58d19119a173c2b994a311d5090e00480570b124e4c9a586151a1e342c2d892fa844f0ddc41d42199a42085e31694e082ab002c826414d853e47da00bc1971dc9004e6848017002600869278d10802f00840048017013b0a8c8c34021805601fc68c8d21080620ec68b4013826e0274050800b0012015c68687090476003c17a806d1c061b741ad8723263e147400940179a22342400b8d0d00120abc35d85191a1204dc004853724f234748e985950b12345c702847312d5005e1578137013a0284051800b00121c2417a8e0306b6004c28e9279263e474c39185732aa1004e35d8518801700bc8ff8d17002e341c00584090806089c68f400b802e341c1848d050e32037c01080270012002c68f801302aa053469188530172085c68d93212322342468881370c49085e10c82171a11086610c8155029a348c429800b1a3e4bf4009927d1a1a47fc68b83091a0a1c6401080271f3e0f2468891df04861dc43b990d10dc226d408d806c848747fc68b83c90016347c00980171a0e00bc9c5822783f6346210cc14d1a4649f4686800b1a3e008401382171a123e7cade421782aa4bf400991ff1a2e0c243fa8d04829b002c68f815525fa004c00b8d0723fe345c1848d050042053468891911a36085c3fa8d08842f05540058d1f004205346888027265d05368ff8d1724fa34342bb800b1a3e055497e80130612341438c8021004e08ec0a681951a12499466e8d1a82ab004c93e8d0d23fe345c0aa82af1a4615dc15082a71a22343c11d8cf70e661dcc99f8caf1a32411468a41558776005c683800b1a3e134c68c84bb002649f468691ff1a2e15dc8bc85b5054e343a009c00b1a3e004c06480c71a3643fc6884013a3fe345c1848d0508e6347493e8d0d0016347c00b8d070042009c00981951a121804691815524ca346c66e932f1a21055629c80ad1cf6078c1a381551f1d004e93e8d0d23fe345c00982a1054e0abc6888d0f1a4601d40f5857704764fd2009c01310a6230c69140138612341493e8d0d0026344c08f82f523fe345c0058d1f002e341c38c80090eda1be437886db0eae442410b8227043208ec688930106c2348c19583591a1e1ab412185ff04b6400a113d27d1a1a005c683871919823aea10bc21d075a01b2009d1ff1a2e0c2468284731a3a002c68f8021004e002410b80131a46214c70886010d7646ac11390df01b9089e1848d050e32037c879876d0e5a441c93e8d0d23fe56fc68b4013842e49f4686800b1a3e005c68391ff1a2e1c64010857711861db487a91070e5a08ec1138d11002646441d883c91a35230e8ff8d1724fa34342bb85e50016347c00b8d07005e0084013800900ea01dc4508d0f1a32134c1f480b9188a174494c4217a4fa34340058d1f002e341c8ff8d17005e002410b807500ee343c68c82a909a60fa4691851b0ba215dc94c88a0842f085c688927d1a1a1c643b6872d1186348c1548d0f04764322461d1ff1a2e1c642bb823b0449085e93e8d0d23fe345c38c82a3053a348c687857700ea085c46146018d7639ea0fdc4d307c5002e016800b1a1a0aac0fd800b1a1a0aac1848d05033a47fc68b8477002e341c38c80df25fa444c03a8eba80173d9c3008d1123fe345c6658d230aee0a841848d05033a11dc38c80df25fa002c8894f678c02344466582a109de002417a8d1306c243641ac4ccb8c02344400b8d070012214c6658d0906ca035c0a981d890a7005c683802f10a5332e3008d1105464bf41848d05033a) (q (ReplayFast.packedGroup 6 0x1fd2001c0051a1a05546828003026e344c68483052381000e00180590dae446c0aa8d050332341c0028d0d19ae07bc688832b1a1e43a40f49206800700146868cd702aa341400780bb21d6000c01d90f31a160bd402a4005800a342c0f3800f0176001c00586d721ca088402b911b043234449038d0f044605546828cd7065649540cc8d0680af001468581e7000e002c36b90e50442003c05d811b19ae1f3a005c0051a1600ec00381551a0a003c05d8065026e34249908211074a015c68a4005800e0554682800f0152002c09181371a124c8411286d70422345400287330e5a1dcc121807500ee343c76e8d188487003c0aa8d05026e342499082111a2a02ec3b6825f2466345c1e491dd07490016003800f02aa341409181371a124c8411286d70422345402980051a260d8c993822105ea455469040058422345400780a9014e002c0f2800500660e941bb8d16844b05546828123000e003c05d90e519ae1f3c08d81992192333a091c00702aa341400780bb04323444091835b044a1b7436f82430e461d2468482c3032a0cd464b4225800e003c05d806500b20004112424386c6344a091c2191a22001c0aa8d05001e335c1128199033a06546838d1f1a124c8402c86d721ca048c68b8cdd1a46380c17a90c91d75048e00781551a0a06546849321033a347c0cc8d07000e02a4053800b0246090c68a848b0c3e164483c424380a60ddc01981e5044615cc8214123801e055468281951a12048c9904059801e055468281951a124c8405d8eef00b1089610c8d11000e0554682800f01761f3c3b690eb28b61b5c396800500da088c1d694868433001c66b81ef82aa341400780d71a12065406d8d1b01761f3c87586d7007a016602c806c800f0554682800f017608ec68880db01ae346c6848137032a335c3e7876d0dae441c77781ef1a2a001c00190f3043a1fcc02b41ef801e02ec777806700b334541e48057a466345a02ac1f1001e02b411640218a725682007c00f1a2e008402b8d0d047601540aa8d0500120664683807b00b2067468f91ab1a4607bc68d861f261a343c14980c704321b5c36f90e50e9233dc162873f0ae6096c68590b5077d08660f78d1b001e345c01080571a1a08ec9f18211807a0f3467441ef8432003c68b941b04223464691800f1a2e002402c930d1a1e16d402b8d0d03d60084149823b0e5633da02ac00f1a2e015402c802100ae3434149823b018e00240f7800f290d084600787f080ab0dcc691800f1a2e16fc1de400f8016002402a80a1001d01560058009044a0bd469282430042015c686823b0526015468d8211018e1b04004819d032a347c6848d131eb64cf208dc2f50016002408d8d24844b090c02a8d1b0042031c02b8d0d052608ec10882191a461b041e28d15044a1ccc3ab824904be420468c94a3084a16c4911425f8016002408e8dc28493015c68680551a360844010823b0526089439987570486031c10c8d230d820f1468a83cb1a3a002c00490d71a161ae4684812d1a0a067468f90531cf6187435685fe8487002c004800f825a003a108c57700b5003e02a8d1b001e016e10c8d22801f016c2b9802100ae3434149823b018e00246b2840b001e07be660916680b7341401080571a1a0a4c11d80c700b6348c2bb840b118222848ab90f50f9e001408f958e80b7015410c8d1a80ab008402b8d0d052608ec063800919ba0f241fe8d230d8215cc690805b1a1e01f415480b900aa34140f788350f9e1db437991df0dae1cb4002806d023e088202dc0571a1a008411d829307fa031c1e486c11a4215cc66e8d2300160abc02d81ef1a0a48c403d8d0703361cba0f7c00b001232140cc819d032a341c68f8d0923a618a435581770996057202dc0571a1a07ac03a83fd07920084149823b018e002c00487cf0eda477c36b872d00da088408f8dc280af0aac02b8021001243e468c81ef1a2e097c02d41ef80ae002405c802b18dd016e02d8d1b00ae00241ea81ef1a3e4e4c05c8d0f0432348c2da821108523d6c43a42118432348431985d710f907be02d8d1b0042002c00482110796086468e8d2303de0a541b8840300ee031c00580090eda441c121880f0eb20eda121c295018e49bc3a186d7001600242b9934b1a1653a41248d09048648f2124c2950a8644441ad82c90c3a1082108c40300ee016c68d8021018e086469182950e121b1c379857300764d2c68541ef8b2a0674692405b9a42008402d8d1703de15cc2c48d23052a187c124821104bf08f48744211818e0e9401a800700761fcc685877103e21d24108825b0589092630f83fd0792031c36b86e10ed21e5c12f41ef80124f1202dc58f068d00866888d2100b60084686829f0b1e0eea010c0211a36344402d8059001207bc20083fb1a46346415190f883df344c6888d2103de348c1b0885283df344402d8059001207bc68c807f054202e20f7c1ef1a1e0a5c0108d1b01920b4403a86f7229607ac2da824885a307bc68781eb1a26344402d805905a2348400480a105420d8405c885305c60b6c03f8d230c3a096c68c85b50bf507be688805b00b200248bb405b9a424cac68b82d11a42002468d80c907920ff402d8d1922d6441c3c981ef1a1e01f48ba8d0d1a520c4430e862f0836348c738829b1186211411c8d0a83df34a4120805b1a32) (ReplayFast.packedGroup 6 0x10c423d8e8e987b064c61e4d0981b200d2054c4eb01511b1e0c986c69a0f06c47084d0588124c92006c0cd001933de34194b0992f065464b4ce380ea55d2670c1a5245d337606a92f499b710048c148c78806231a66cc3eb266526d627389b499af0ff4ae9400781b6001a667c0bd29a9332e16a948a998300dc8fd4cb788de4ea2657c161270d328e2ee928c991f17846b74c8589c64a52184c173061132062ee956498ff01c469a4c7581aa49aa400c1f31001182e274860a98df1004a9247a58cea1e92636cf892a550b963fa82e497fb16c40124bfb86ee0e042354bef97de2ff427c8bfa98cf083c10981f326f13176068926a91bf034446f414d89a60532629c04f214530f605f95b2987704340888051219d2fd60cc953c97cf0984aa04bc181da315a5dfc04d06f20e82060c0c128852ea60d4930c974f0aa42e79284827304e47a749bb8cb226ea047c08f07962efa5d1cf391f752e4627384af0a892c660858109107d2afe1cb84972b0129ce252907721611f26250947d0f8e1f243ea881725ee4ed2535c72b0519294e8a786928ef31de48134a4d9c9a189a4fcc4e523f927ce27c94168ec31784920467d8cfa0eb42a8821d0af915662a885590ec127c62f082d50e5635ba293c42d0cde125c348911f102a204c40e879b0f461f34225907108fa10d42938045032a04cc08280cd0dfe46a24f3cee90d363b1a4dec5eb220a485a4dac4af08cd2176257812d01da03e442e49ad867204ba4d3c4e925d926762749090930f047c2438d9a92e701444b5c219074124de274959291d71a8c465cba70d39230e24d90ec91831544957487d89262c623d5c63906d11c3638687aa90eb0e5c9f692ab0ad1217e24d8f7c90a7142c43048459cf210942a2420b83ee49a2020c23703ce09ac020820a906b065c9a3480f8bd225cc9dc47f7a19a18823fac7f5091e24da3fac7f50926127c5f347f592d212144b547f196e2469c5f48987092230f23e8c54321f917ee2fd8c8f1a4d1f1606b81e08f130aac119420384ae080a1d1c05108c20e8a3b8c317055620623b3ceaf026e38b23acd07f0fa51d5e25786a28e7f1544110473380860e643b380868e5f153c322937f0ba91cae10782130bc2451a384cfff23f11ad635a907d1f851bf60ab851a8ddf06540e346c7827a4fa2360c58928e91ae66958e4e87474c1c1d145fb8102323c70e826b1c6516fe04082611ab116d6580859595ee16461cb8af88a632754594810312a514b6068809489bf17a45ec44cb8812148423783af2b3a12a2260c0e30df9122e202931a8777062c02481888757013c025818c86e7051427784bd09be25320efc0a7015e077a1a3c0ef02b90c460249400861303bc0cf815c81532d0458f84e709c60c4418480a917fa0f5c600897909e206f4aa740a986220c2427184e708fe02a41a38b4f06e613c40318a5286e710c474787b50f661e9c3e390ab18fa10440de852c868f11fc4ce898f135210c4747948d215502a6188830908ba138c2738347134a10444ce898f134e0e4c054434788fe12dc1a38ba918f20e4c1b983f307ee103c20980810106320455f85a3044a07741f3891f1a910dce2a987890fae4ed21a3c411037a0d1c0318a4c868f0f5c27887c520510c46184845d09c6139c23f8c7f187631d460889ad0a26319c20881bd09e210c429687c90f4e420c5d18339190607741c98ed8861327e44f584e313e60f5c27389f708fe279ca6989f085c313cc97742db89e64d3c26041518a1a0542168c5a32a550b26164823d04723ab2164cea304763a82151c67528a22e44767883102661f42139c5df04a60a2a12fc4150c4109265a28a1314d6330c5a342438c0648da112c5e105aa190a111c607017108861cb8568843300bc00f810c84232cb408189d8841b01fc996400b801635ac6a8825d1ac107e672281351bb907be2798c5c82ab314c27c8c6c829b06ac28a41279efe04ec09f8d9082472f042ea411b8bc21092054c3d729ce3a3a051c5dd29d6174a02dd553194501661528e3880af177cac582870bca3f0a02ac5df04a6176201ac2af2661008e0888706802703bc9f8400f8196049a005c00b1eda0994784400b84d6098477f400983523bf2003c2a30c620b82002c0cd2469000e00382f5001234340aa8d050006003c00290bd1a1656b4a314005800a000c005800e800f0014001800f000e002e68880dd052a016a003c0091a1a000c0aa8d05001e001c68795ad1a1607c40a640078012343400381551a0a00146848137001e02ec0fc832b1a0e45bc01a803b1a1609cc10640099a26055468280051a1204dc00780bb0012342c01d8003052634441b082971a1e001c18d82f522de32da004c003052634441b082971a1e0a6c6918273207a0b72003c003000e3434149829b052e08e46888d231a1e34846858d1306c218bc13982dc800f000c0518006800b000c00780d71a220a4468782951a460a4c8b18d0c8007003c00180051e2e4c82002c0030012003c06e80051a32002c3f8400582aa3414203840500090026001800b1a2e003c056800901b61fdc68d8d2307f638ec68c400b82aa341400783fd0816102468d9321000b348c0098d1e800700146868003000f33840aa8d05001e02ec056822d046642fc685823d1a22348406d80d70b1e346c6848d170046))) (q (ReplayFast.packedGroup 6 0x13a41c592cf04291d6e86486d1160213a49c1875b100625dc4b391db12e1200e5808b09093e2c0c33690b715ed1d6e44584e927820d44287927915dd14ae20a82bf0c4e2014401875b0f9a2394ad4852a8da32be456f86d12191434608189448da32c1c36890d116022bdc86c8f9915fd436655f8afea1a343443684d4d8a16353286bc39712cd43465808af72826278c46790790b662bf2866cfff2205432619989c695df12d44458aee8da32bec58082e515ee2c2436893ec8893142ca40844909b5328e30286bd0cb2195c26c832b19453b9e7738620a17b0c1c43c4abf872e4adc3e387fb11e6547c12f4647872e2afc3228647270a15a285bd447253942c624f8fe8a1471b3cac28622a123034c0c55083a442400c65150818aba320483383e30062516283fc3d7274541f644585dd0c0a18ec7fe881f241a44a283cc39707ae46e4a8f93a2a0ef222c9df85e5055e4b149e44443805a110a7f4d44724953bfe2d488b89d273fe47f484bd1d25025e04b939d009211aa4cac66113292fae77f92b895672fac5598c028ea3222c3a894210065172e270850b0cba195c26b85cb206d41ce27086050bba4a4c81b4d4d9ab641642e48d4ca0c719fc27184af20993ffe4458ffea09b222c285937505ce40da732c4771cc940f63069236a06f142c35e5027a88e1fea801c56307c53ff62ee92d29f87142c2a34f9f9116353494d824f0ea13e3e30693be9f130c141524cf186ca33c223cc4790d192f865f0812c9eff0db41cc4f7d89de24da17cc21d05f13de696782e89edb177c2ea4f67893e040c6e14f6389c24b3a7adc4e325653756aa58dd4859305041644f4f847238aa75cceab04723ae21c6c4bb07c50d7e1c6835e9e2f02640334f15832e071a77fc53928293bc6218847c9ddf11845a44ee58d021a82738cf0d1de615dc78a455989ce15122abc5570ab1398612b832e9c4f0144a804e038bbe4a949534d4fa89a29ba07ec43901f90bde17b91bb200d167632f865b0cc21674a9495b89a970f5481442cf8aa20b3a69ec4eb08d9179e2f38d2f8b721882695ca6d1a53125c5334cdd87da1fba5a1cb4302ca058c6d74b43800605846a54b3580f63ff2573c5b5164e0e4458a4a5ba9862cd45a149d38d4e151212ec25d1a9d273e03880771a79133e2678c649363148c738486987f60fb420c912d01112196273846c8ffb179c52d4751888210fc01946b99a561ae469783f11cc11d3e200861f083915b67788ee10aee3ae2264c54d034a1512173c5471a121512167c7d90fba15b411c857c817321a47fd886504a602e4167865f0cae157495389d70992414491086050d7a38bc87b8ca706e90b3e05c8ffb04a6440c651860d0ea102e67fd8253201a02e44e18677059e440c2f286b1105a1d3c4d889d705ce1ff412189d515ce26ba3fecffb059e440c3fe9051139e18624d8cffb059e440c3fe80b906b11ff630786070ea3132482842cf81723fec12985df0cbe15744eb84c906b2414415782cf0bae3ab466e863e81733fec4348865069a0d2c05c8ffb201a1ff48818ee50bca1d423fecffb069a21a443285650aba132482890f71d5a19ee0258212899327547fd825310d2219430e867b0cbe275c4e984c924a21ff42f5900d06a2511410280b986ea09cc06980b88ffb49447fd866d232e1fe6a2287e1856226c2264c9c50c3a275433d85630ca2153c4d782bf0992188c3fe87f90fc240d4957933513860d3c80644c99ff6094c2ef85e50bd6175c80688610d5613241f1467b938a3fec88185e513aa177c828886910ca274c33d86230ff61f54975820506ea09cc713904b01a60d4c05c467b9ff6015443282b11d5a0dd40258205288a4944777867b07c252b24e7cffb246e183480685e5139e0bac4e19315105e1b3c4e28d290c45273e7fd92370c1a40342f2855d1dde1d4681c92508cf73fec77782e706663b944e191030bca015412985df1c06273cabb8ca313aa414433d89af043a0afc17d86230d9e1d4277ec3e300a9273e19989cf13860f54806931510561ecc77e89d12052273277ec333139e0f548ec84e71fb610bc9b689cc9ddf3b94332910300aa094c2ef92a713ae0abc3558359099a19fc07e86629dcb199402a825328ca1a0c175834d09aa03f49534edd883e18fa76cc46102213b3e6578f6300c93b2e2ef856504a2175275dc53708413ab6129919a9d4701cc8b94ea188e22fd2738c3fb019a005c8de4b3596b6140459a4e4fa8f231e2726c4f309e22fe22dcc3eb0b7138ee8189037262938e60128c849c67082453c4e1d9fb24ffc7a54e198a164efa108c21112ad3846200912a9b6f36dc00140658072031409e80649c0b01d4148876c9b870e5c8f682209b67196c32f85989b2b120c839928b07a5362e2a893b48b4337ec2d046b38ce613cc3594d6f9ade54845924d6f8946126457c4d6b882a189a6b0c4972131354600c95469a9308ec7594d3580f20a12496c92d166134a615f89ae9a4f283c59689e516513496017801f0229348669087209a470b3c31f49bb855626ea690c70517e9347e05e93649a3b39e40ec85469a3703440ec49db92b2276c0818b2e9a3302fc0444d1785c60a1268ac5eb04bd344e6d981351c31305e24f8c169a232d444e981bf15d5343e9e684d69a1b03dc89e4d0b8cbe196c186859888f7) (q (ReplayFast.packedGroup 6 0x38e45f65235811615ba918c12f25f251fca544ddf90fa04bca3f81a11bbd41de3ea8ad30b6e2b227cfc38108c934c605e90768e9f34c47cf4647892e191a067c0cf0e9d26f633989bc97cf02f45f351ed88b647b2686c4e52561338606c8ce0987f00bc61f4c059c7230124e7c073139d0c3e1878d0ca457060422f811086e70f541b94e11852a3842895c079225541de021922a8f77066c3dd45bf856216fa260c13f098100160cb80049fef177cad54d65891e51ca14dc29b1ac9005603b80149f2316dcab58b0c9de30854a934893a9962c6c7fb8893161e16cc83b811f162213bc77849d186663e444e84e3b93b238ec4ee522fa652233a7fbcb1b159238ec58f495d894e25722d0c6590b413fae7f58f930c3e3fda911c661065252024bdc39512f54886331837b08b63f1a4aec48f12b9030603880c09c7717a471d490782ae4b52482c90725022412826c685209934ae50a8497141d272e69583351396125c4e84db395a2125c5654c6b8cc2196c9ee8db298a331446354c5b804a136a2cec6550b392e563368b9482ab05542798c5aa42f10bc9b84ec9a8822ca2623c9af066a27ea4cfcc47133d2e5633786711729343e2708d0e850f3b241434d0f8cae343a906d41f14f5481e0688288a3ff0f5c57e4dfd89ce17846fe51fd8cd61ac28fdc1110005343e32e850b1a1e40da8fbc04b009e063a8f7cb1b119e0f5c5a551ed81e62d228efc0ad08514776270850d0a91048e9ab81229fcb096414e8fe49ef338247bc51db923606ec0df89a09d9305ac1444ddf9bbe04f4764510fa21e3424112429f853e0c2a4cfc99f092e2622635ce4f18d5470e0558518a38301340c751bd81aa303a8ddc6670cc546e633384390cc546ae2ee86030c7546a61aa856ea34f0d2c1a6856ea33f14640d584dca32313ac32e8b1908cd463609b8e44a30f15bcab792908abf166c2af8598a3070a1c33d8288a30303fc6c75177aabe119a8bac6a90a9941ee33584f320f52fe62538bf8a2e706c42b7452789f2149a826c4e120993de60768474862f03b418b4beb868615ba53dca7b160d2ef623f8f7c94f738e45c28f7910261e8c81a88150f0e2fac5808a7b177a44b43358a63158e2bdc8b98aff082a367c13683f507aa4da47bb8afca2e73df423f894515f61e9457e886f1fd313bca244a8f89e621bc5474bbda25a45cc5de8fe8a2e73df423f8fe995ee3fa457c4beb960e2fac5c28e391ef2204c81a88cf0cd64b5a5f5cb8521aa2e145808e391ef22fac58150d5a46e179481c4beb90361b3c40a87d50bd64bac3f086229713177c9204a7b970a29ec56f8b072246204c81a93150bca19c443192d71712504a5c5c13321a92e265818b87a46e233a5c2ce3916152de65f5886e94f72e2471c8b8b16f20cc453d90390bca17ac2f48b85246e2e1a851d0fb1c8d2fc65f784f30a022fc284bc5e92145269e0ea9373134e24da7becf7d28913de634791230ce22e2a307c60f0add18a633f866709ce12bc6d5905523b2479431490969c730cfc2954bd98ec2199c2758f788a572b7c199852a93bf41cc2858e388da3181431d452b93be1b4429587612991277e86489de8a570cfc29547c38fa61f0c5ec4def9bde119a8b8c6a905190b9e17386bca2df55a461d452b95be14ac864516d9c96458e0d0812e8a570cfc2954e0d831e01349784d71a4fe3aa409d8e0c946f08245804a35946a28dc1f683eb1ad928de7d683f11ae128d66b98fc507de3eba519ca35145e28dc83f8a328bcf0c84878452b95be2c1c2f38af715fe25140e1852b1415179e8b185e6a2cf0d3c18d51638da240ce257834f2609179e56f85e72825300e4a2849315f52fce601896f09262fca2f3cadf0bce2c1a5edc49317b5179e3688b010bce2c244a28aff094a070c349881d0f9a239457b45e789d6199c35585df1612223c4a28afb15ee233c33790330aa6518440a881b0f661f9c36785e7160641dc277850b1d1e2bf28abc2e710c1455602683a0a29f0a1c14580d305c5453670494ae8b43197433085a08da30cfc368512d938e0cd45314b35896a340a368caf90da22b7a3adc2e91ff51b468648b350cca1d6c368912d289617744fc512d8da21d6c59a8b01282625dc57b8afd20f2233a6f3c11f1ca52cd63ad80b51bcd222e4458b3485cf222c1734c539116314a58cc88b163134264458d089753222c5d449a79116269a384c88b0e110836445820c907f222c41f42d191160b42111c88b044543e644590f89b43222c6d0409d9116027201ac88b006944ae44595ae97ff222c5ff4e35911638d2894c88b2ae1447e4459428a0c3222c830434991160d2288ac88b24c5444e44593fc9867222c6194d839116360a50dc88b14352dde4458b769013222c4044bc991162f22579c88b15e5441644594aca1ff222ca4948419116210287bc88b276543d64459176a1e7222c99750ed91164c32753c88b1d4d43a644590f6a1cb222c93650df91164a3a305c88b0c15436644591aaa05f222c90642d991160b62019c88b006537be445902e9bcf2c243ad8b0115fe191c57b4aef84a6420a4bbc6052206094c32f865724420cbc0a686bc8eb71d6c56f48059bce37bc23b8d928eb71b443ad8805219125c63ef92ae900b19fc3328805100611fc1a79322900b19941c5833115251d6e3ad8ade9007) (ReplayFast.packedGroup 6 0x49f46a752118faa484293ec7d5281615c41ec833514e14846a0592b71651483e24d942ca167185435e4869818621a25fcd38f2a621794907499989c6056c90844939332124c247897893332fe44cc4bdba166233a528c211191a0aec623497d92fa129c5ed4a3b94a2105451d527ba9b25452859cb2d28122cc2225d415020242cc225839115f53e2e1908b5495a312845684f118826536457f42239e2208f47c541d783ae088a93cd273093e3552939c933066a243a936cb1309422bda927cff7009a09ca85cc40f2171491e24f90b69ecf3d9c24f8645216d29ce2798a72a4771234a4851cb81164ba28d4c2f71c71457e75f862d011d44d633791ca8537242c14d4d1780fa01e405380b11a2d435e1ab91a897e32fc471c451581561452525c9fd140a097c5004a41948244cc52547c38f864dda80fd05b248d0eae1d594e4a00718442b74eed854a38c2721c5e11c853aae1eb923a92e3154c8af8970949f3aac09b8e28947f293c51c90b7147d361606d84229a8b410430a4c1f9b0a38e24dfc4e7137e1562559cc1f1565350e6a28d4300053b069e185489d6f175480185d692ff3fdc024827292cf25fc4b343a580760e926dacdb71b6937a601983e10e112fce345924f17e526fe6228de88dab070c36a457b8aa215ea36ac1bb137d13f6a4e84fd0da90a6e7608eed1d6e3b7c76b80c7078a0a6a7d0c1510add3d764eb83588d73213409a86b88bf704d42fd4e7792d2435c4b74de9899207642a64d9da5f243ec4214127a27a049a614cfff185201f47944c7d82ae139421f83e109b9312e973856a986b02b430c4c298c263ffc2e685c3016231f20aac1551851307e60f8c4b07220e5461a4c1f87260e5460f4961a3b62582638d13518e131f630c8f288b93172419745db8ac6176a639c51909b1318e76681371c9505560aa8c7309e2318a614c15518f92fa62788c28918b410c4624bdf97be2fa26c2c5a51f8111e633884789307260c6c24d13a43a1082438d42b047221c25accd13027a04dc6ce484d909a2d646f44a27944e0f3c1e88fee9caf3b6c09b8e569aff4c647334a499f420f247cd4a279fea0f3480f49a389d60e7202cc6031902016473b497592622924513496792ea259c20a896c93070f441e48d7e92ff260c4d1841312fd39067ae8fa490b304d472042df85420b7a42ac85910a9260e2088417130535ce7a3813b1c59048609086f3017a35ca7d3cf4107923d1279dc6190ba93ca62ea85d700fe3ffa77bcef7047208ec7834ef79e7608f477b4f1f9e520f2478f4dd59e5a08f47d34dc79b8e08ec6ea4dc79b8e04d47185265873a023a887c39d17453d769bd910e9eb33c341e48f0e9bef0f2c6fb4f399eb20f247ae4d979f0e0f147c24c01815a02dc0ed472d818e0a4c16187470db61cb46cb4bf18772023a5f7cbf117de39346004c09807200dc001485990b230223fbc5e90fed2e8e5d18f3928613f067e783c91f81292608f8a4898271f043cc444989c21122604cc091825498ea82862690e721cc7e65255a7f653fa4dec4f9137930461ca95331819215642a8c109b2b104c6ca4dc38aa2370a6cac391075a3652927c4a7091e264a91ec687206d484621c88a306f21372906d2ff107e2ffa870c66b12b53f0e2708fc2a0ef105412f88e511e6189ca4e8295032e4382242c485216d414624d90b69d1f01f403c828a8aab15542f992ae9c87484487495870add38ee940864d24ee0a64a764a85a446198a49dc5e9271d228e21c88a288fb233c23e893b128111f623e893b094e2b1a49dca851276356e4c58942950b11f42538c0292fb25f4247896692772a1449d89c0950b11f42538ff1127711f4345831f12762a14acd4ac59292125c4a74a858ce22a144a8868f102a1ecc23f9461071234f408b90cf28fe252c21d894d07d2251c74783d708e2390a542d4b5129d24ee23e8a85093e24ea542c47d09d6199c253920c88fb233c542847d156b53445624a85950a2ad423e924e956b11f455a8693102a41dc53d4ab588fa1d845698693102a2b2ca238ac8950b11f456249d5837a2a224c5c3311265227e15c8ab491270aec542447d91262704449847d113e19c4346898b10361b3c3ee868b0646202415f94850666188c4ea8e3b139a17949df811f21f628ae2d78e4a9317262c504489f912611f482848939126254423e889f112613a434583230b5e48c4725811f166d224e338868d102a1f5423e88931ab6251a449ca2b0ce21a3440d87dd08fa227c40a87d5247a521440987a30d9e29ec2db8893162d48f6338868d102a1f54778cb1b1ab716dc53d4a2b8ce21a3440a87d524c527067c88942913f11f444f89c114f6018c51589c19246255c4a789c1082a251a515c6710d1a20743e68a15143a070c4728a0c913f11f444f89431317018c53d489f8ce21a3440a87d5131628aa404c333135d16d689e870688fb16d47ef85b524aa3bc4a028b270ce21a3440987a3166e178444f8951085a047c23e84ef004a356c5a287a529fe2d945a8898d0c9e0d4c40445b5a4aa16d4338868d247a2052778c7611de1498e50685b714153e46199890e8b6b19c4931868d102a1f549dc8f910b69498e3b08214a4ab19c434688150faa2bac4c5c98b15c12986504820914c1493e19989c2a497105c54e523d8faa43242db86f497db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f542cf88cf2b4e2f6a2cfd37309d2075433585df1356194427e89e91efa11fc85b8a0f0a4f149c15891971b3e179420785d5114a09d40c581ab20c1149e34590f1060a16bc66444fd9356194432a85df1ee24dcc34585e7059a177c129910313ae183c79d43438446212c160834302be0d6c3b084fd161a2c4c2938b0e89fb088c42582c10ec20d0c891881d0f9a206c3bb88150f0e1f54335844b0c8e0fcc57c444b964a491c4a743439996112c15383431c850b068918813206a206c36788150fce1f54335825b139613f42cf88cf26ee267c5208a0d16262c6c103888709be37342f782c094831f5446793b90aa61f9c502c5b714be2c1a4cfd123102a1f9c3ea881b0bc20b54665946d22ba09042f292770c7e103c4cf8b13162249b483d499f8b6e47fa2cfc4fd1396267c50283390b3d2816891881b0d9e19ac58d837504a60ac4502459fa246204c81a881b0d9e0dd4927897f05623d6c2cf8d6b15b23ddc5a5459f86ea0ac4129912310361b3c3358b57232e015c52044fd8672272c891881d0f9a206c36788150fce1f5412d868b14da233c9dc937714e2280c5068b0d16262c6c103849709fa221c26f8dcd058313fc160859e9407569c50194e3164929c616a8ccb054a02d475984b91ded29b64cf8a3fa246206c367866b06ea094c1588a3f06ea0ac4129912310361b3c3358a03232e015c6b58a418bd62d4a501cb570c8e2cb24e5c9cb1406199c42488cf0672290252fc5e91a5d290689188150faa50247784a038672272c89188150faa280c46794091636569c5964a039396448c40d86cf0cd60dd4129924f0562280c51fcb1b140b015c8cb85eb162d280e1ba82b104a6448c40d86cf0cd61a2c19089e900ae465c2d385eb04923ed24f4cb2d248e255a4e5c5e12a460ce466582d5224620543ea868b054a267c46793b91f163aca4cfc2d506e9212e50b8b0100c62542424c5df25b1112e0ea868b1a810fce6c583f284932c5c1cb8b2884470ce42258249044615cc42588491442448c40a881b103a1f543c387770f9a283450a83f314152126124844b1096199c4248e3313962d6c502881b1eea2c7c19a86cf27ee27744cf88cf09d64b3c5ba49cb95022a9c338868f102a3f541c98a9690930924225884b0cce19ac4e593f7119e21245898335139213ac936927b259e2c6a424c84b224620543ea881b0d9e212457f899f225a2f6458349cb939629921f9c4a128fa10441c985b709e613e41f9917907a5272e124844b1096272c34589e917b20c842d78421152a3f3a4f4c9cb224620743e688150f0e1f5493984a5225a10445d783930ae24a3c1fc49cba24620543ea959f0ae20e4c548484b942e2d9458a912310361b3c4258d4f16a2267c5ec8b609097448c40e87cd1572353c42589cb1525212e27784f310de2ada225c2490896285c5068a150c8e283a225c24908962d943eecb31163e191c5ad444b8492088c89188150fba212c104844a933f0aec6b5484ba246212c40a47dd8fba267c5378b1505d22d44593951716c232042ee83d513d2359a3eec7dd14dd09261248a3f14421a2c1908a03188d28fe5109123102a311c50b8a0f141a2ef4a234249849228fc53c8f7509261a3440a8b1f0faa21245c24a3f84922d92502cf750d1d16461cb839317d9112e3ea844b0ae10926124868b0b220c84501c9a721e211fc50145918b2219ac3458d4f04124fdc46783211e261a2c2738667259e16ba2c8c68b0b2222ac19090f114074d1c2779241114a20d631b94e08b2349cc031912c8493448c40a87d5106a09249c8844b889654e4586444b90921642124c24903aa448c40a879b0cd62c545938b0109360e442259133168920d68918815109620d24dbc3970ae1212e533884b1516126c9d6484b90be298a41ad123102a1e6c5558a9f152653c45584249a24620543ea866b0fba29bc12491eb1aaa49e485b47dda24620543ea8d4f27220cd46aa8397139109261ec884b0ae1088e11188350492199c5109123142e311c40d84eb0d9e1f7450c8a0d142a511417482691ad64b3c50e47dd97b2280a124ca41106a088ca6d912310361f74333868b064228fc12489b727ee08244678f13259e169a4dbca7114be155446088cf0bd64b3c53a4249a24620543ea84eb09c649cc5029123102a1f544db824914e629b251fd12310361f743338a3f16a225445ae8a6f15a62c54a8c855516c2292e96788ce94832d94719944516d928fe2758d4e940b330ca2749cb894251f241ac835144220d4345832116ca38cc5024835939614743458321188e057c0ea89a70b563b3423f878910f23c4c41a8f4b18c642ba502c5ab1e25272e34583210b561e245144223a422536c1119253133e28144e58d2a940b4bac76449cbab3e08246944223a422272ca6d868d102a206c3678223147e28841748a41143a286468a8a0c9407281450185eb149529062ee8a4113d33fa482c4223844632c41ce868b06424a2a111d2110d160c8425c82229397272ca6d868d102a1f5493e8d4f1aaa0e5c8f583d925d627a2908c39d0d160c8490890f119621a2c945c5ab1f6a28a475952118d160e74190928a999332f411c8cc894831e6c759921114814a46646833507b14a3e0b683d8a51b01ec03f84daa51704442d58f131bc63ed49e38c8d04123aca93ec68d102a) (ReplayFast.packedGroup 6 0x199c27592ce8d6740d4359496392c631446304d65877e3afa6afd2a70cbe01526aac393271e4e542b842a3890213e421682a29a9f55b414190469a8b478c981471987e2413c38c4d418b0e0ef269ac3fb07d6204200ad309002934be380876908ee1024a3782fc98e300f40339407018a3ad21d5d1c90755258e6288c708573258c15c89348ab734bc2ad823d0476386a64dc13f213e04ec6c64a93816e2a4a49fcc9b1abd0ae615f82b9127d241e483851a92c70aec15c89629a5f156c2398f4f1c3d2f2e48a8990952702ac17142c985923bda44fd13d2a3a006c0178a929127227c4498bca9a5704fc1e8813b1b3134a66fd808e9a2b0b7406d811a980b18c489446c199621b0431f4be58a2a108a14dcef70535164671c8c050b222f925dec18f177a0632678c7c5016e3322521d38107c5288e511811f1485332606b82e28e831d042344cc3815a108a44fc2bf113d0b9e670854105cd32866d781351c2931f634186a098e73a341e48e8a982f376c1e28dd8979347346e74317843204345e4831695472a8c208841315792a8e9258aa297f70bbc8454bed89ca31ca405c80b06d12a9e32c8aa6924f3d042048f48924324bc49082bd124d2f8e6a2886096872d0c73e8b4326b236925edd0e505192f4e10c93e6850f481c1434bbd833e1f121d3c683074d2ec6846909893df06ec4f74443845e110c40c4baf8bba548a16dc42f05b508261048a6296f30e4c5fc42cf981a0b3c3cf4b47800636dc1358dc8968354fc4994b1384322fea3ffc7ff26692b465f0908702592b16275810b1c4e559a55bce0918e52aae25790a8954f19743308be2952b0e54586487790ee11323acc75928151de61c987791b15194621c865095270e842344a85873a0bda540c42d0906509224ac4950ce60eb427c908e94f310449504a7389c610e46394a718bca4972536c2eb241928168e288ce940700d4794495584a2112a30dc0b70c351d4603e8d348a4f054c197444b89ca2b3c3a843438a4e33d20fbc33f03ee088c1028a531eea40fc2a988cf068613f4a5e4343844608141a18f75207e154c46781f708fe294c24f844b0bbe13a40ea899d23ee084c0f989550849183e018911883ef088c1a181f70d160c843078b1b162610842d794d91f9d183e1028a0514f507de111849f03aa13a48fb821303e607dc0189373040a294c7ba868f288a52ac40a88cf0faa177c4d584fd1d9615c42ec89550ca60924307815107c5112e6d98ac50ce2112a2e4cb7902ae31f49b4810b220a17221a1c33f093e0d0c2f3c66709d6507c52943438686088c10285e714061f724f8d377119d179e3458a5305aa179c24f4343893e294c2f082d50d16088c1a18a3f13e216ac60749f18bc2094c4aa4343994e4df427481d5071647dc329821313e200c476582510116181c384834307c5294e10782229483094c7ae49f78bca48da4f9cbd3066627da0ebc7af2929073e0e781d6893f127c564867113920b04102868f102a204c3ea8335206a4ddc53288cf0bbe27cc81f8253207a1cbc58f49f3893e0b041028ac90ce21a3c40a87d525d62c5a24fc49f058208144f98b85140b0e4c2b887d910361a3c349867115a127ce1608205288a532c81f868f0aa6205446787d50ae20e5c4f98249166240f46aa449f8582081424f8a038cd648ba24fc66b058208148919445207e2054409854f0faa40d42b883970726280c24f8a7b058217744598a05147f180c91b820e940b2d4c5a394832b32508a24fd12310361b3c6aa8b29164a090c881849f1659280e16089f31aaa177c129872e93e713f4107420385e2080a160c2c11fba27ca2f7c3750bde03fc7b145ef8bde3fdc32f801f1df927ce1118aeb0583088c37a89f30666273416090c893e7088c57282c11fe1121633784848583088c7fd83931aca483c7db82c11fb514ae2958bb0889b0e5c22645ef84e617bc1ba49898cce10e46878a84930313bc7c7444b982e1294225486d8aa221b24b7c98113120e444b7497b92f639da4f4c46712d745dc4b584648407159410148a389c6228a4ebc07b230d272e3019080933f13842a6497f819a3282452c35b23b5221e1508cf08ea34a343a848498cea27ca328c34f2a8917be069912a8b3f138c8b792b88a4f0f14676449f8bca097a111c33f04450d0e9b98fa085833fdc927897f0036007c7ad8efd0cbe4f3c953422385822d9458f82230b3e233a111c34305822d9458f82230bbe4904598839712b6127c529434385822d9458f822313ba149c5ad895b094a06f4349881b103a1f34472852f06862dd420788cf0bc20b5494385e522b9149e1608b1f0446149c4678b650b3f2e145a083931ac9149e4ee8b1f16ca256c7b38b3109fb199c424434385822884111868b06720dd41298ff71eea0c8415882d5003a2dd4892919714521794ac585a68583212c891881510361f543f386cf068613f416088cf27724ddc0238527088a167c5898b1b110e17a4279922d1dce19322cfd123102a1f549dc87e70aa6206c3678a048a4f448c40a87d5102640d440d86cf0cd6280c96b8b1a858313f41a1822310960b045c48a3e89fb0d0c111884b0582448c40a87d509fa167c3338849119e16dca048b0689fb088c42582c126e613a40ea83430cd6283458d9409119e177c4d584fd0ca2149a2cfd123102a)) (q (ReplayFast.packedGroup 6 0x3d224e9cf41081a06d47a680ab0dae341c7a48d2f29f638b2206c0d903773abc0558d7c836b03546a9803701b23abc05d89d303763d240da939b081a019c394c767027a541c6df440d836a3d0420581bb1e92036c79b829501aa354c03880d91d5e02ec36b8bd10f9e064c74141b5836a3d1c0dd8f490a6e274c79f80db1e6e0a5406a8d53006e036475780ab077a36941dc9363235a470c2b9836b09763d0c356840707de1ca41ed8e830f021e0c5e887af0dda347c2ff82bb24b506ee06c8eaf032e03546a9840d0176036c79b829513a63cfc76a86db015636649cd81bb077246b47a1925904b642d26d2c0d9015648043b34d999d5e36366678d7d8ece35d609e8a32836b274c79f80db1e6e0a5406a8d53006e01c406c8eaf01760f3c36186d7036a3d2420681970f9d06d605d80db01aa354c06c8eaf13a63cfc01b83cf0d8606d436c86e51e6e2f44741816317ce02142608f3304b636fc027913e97a31b6437286d713a63cfc06d8f37052a03546a9803700e2036475780bb17a21f3c0ca8e2d1afa0fbc7a1934302be2f9c6ba4d7d811209846bac32b1e652f4620584071e8207b69e88f42836b1b7c3a486d90dca1b6c79b829516aa3bcc0f68dc1232a09ac6df83ef02be058c1618f431d0606d40778ed51c5e10347a449d381b63cdc14a80d51aa600dc03880d91d5e02ec9198f410816274c7a383cb0d861b5c4c187ce93a748cc7a0840b01b63cdc14a80d51aa601c406c8eaf0176274c37886e5146206ea5a6c767146753ec6df4a3180a60e8485a825b1cde1d0e1d18dbe837701c43e787430de21b9401b8f3716aa3bcc0dd90ea93a703647578983832606544b0ce831c1238b24aaceaf0ece04f486e8dbe918b184c7ec48af82ae380a452c69b1f3521de34d87f11ded21362ef828d237e02344aa4805835e1462360c02f194a3d6c1f1462f8d0212d230dc8a512c1105e20b929e82b7056c6f44559a5b63dda2a5d045084a10848f1839d194a4f4c968444d818a438a221d2651c71073e4628a2680071514274854b039e0b0411b8443089a186c2ac80030c5e37b46ff83f115ed15662a284e90ab20442317c1cf0d161564172461b8ab20e72221c559088511362ac854509d210ba0e7c54509d2156422181cf085f271c143d0d115f1073e0e7842f0a9615642a286a908861134274828715ed11362a286a90c36152a221c39d08850a1e317839d194e183c107828710fe450c41c884c8887289c6a0915e885f2d8c0e782050a8a13842ac8b4d163a2cbc5848443085e113443b879f119e1f643018d8b16d5110e2ac854509d2276a0e7c44316c6152c2ac854509d2110c55984e10bca22bc5a68b1d20fe233c0e783251305110e2a286a90a96110c30dc6430d3a1a8c3419188888735d457d862f13a6152c2a28d411aea424c2ac839d09c213a43548d7d0222186c30384430ab63acc4d98a3121a22012221c6c10d06110a30dce390bca186c5e88a3303b242a4a3a855b8ab63bda519ceb3146535f60d0812f21523fc26bacd410ab24992695c4912155122e1b783ef0916430c0434b5385ea047c5a9869b077a2d1c8b1947f1dbe04f46fa4b53877a2d1c8b1947f1dc204f46fc4b479cbe1a6c72d4aed95da254c0e18b528bf717ec5a38db498a30074aa44a8780ea486253bcdf71e7129262fa83dc937f12ec289498382220e741608ab313b637620e8c1d10add23f61078cbd1127287caae8a76911706c4876424f849e0ba2384c6a10d0216a2111c2050445171e2ee825305aa332c7569183194e183c025906d27f21c222cbc55d190246b48d742ad87922f0a0efcf1f07a23c72057c1df0b460b9c05781dd233212bc32c86a1087a10e422289bf172238e48a48dc506360bd41568d2b0b2e04d472d83c91ccd165ea2a8df4855b165c2e382ad13060f2c6be45c79d2a0f2c74d42ad8b8e0f2c72c82ad1be5171e73382ad1bfd165e1e883c913063a5c72d8df5055b23f48eb90e6815f077c17385a3087a10e40af84eb015e11b42578e130d36497c0f18ba31c722fbc6ba8fcd283a39747d940af815e3a9c173843b055a0e82173c43b07710ab60ef845300a60e2427580af0872197432c842b0cce0ab4142832b03190ab62d194c90ae60ab40d1930520aa2f8417385971236262c6958a49130601041828f388b2f53242cb8f1f0b8e34ac49142e785ce10822e3c06305710ab61569527297e43bca5d818d14c205142b887d30f62165c15d88931e4e2a1a2cbcf0507963c1a156d4bf00c6262a0efc6590d3a19646d581dd09d602bc21d86610cba199c22994971bf6165c8ec82ad0cb236ac33086671bf60774275869f031a067c4458bd9222a0bdc71c8f6f0b8e0c147ae40af815e52cc0ef40af815e029c273924303b1302612993d8979f0c6c341832497873024033406d818a01b211bc0d102d5079e03b84030ed906ee065826b232a06ec161404183ce010411b95909237298457548a5923622940de8bce8bcf45f45e140598b460162114c761045231446b38667041e088c3ad945f10060d3c23f90ef1a7a19aca3b42298212042c6288d670cce08a422d8a6c845331446b3868b1b1a179c2758465087619840858667064a2a9c1148e8116ed36363338c511ace042c084845514db484c5364b199632559a6b3c1f708f931861048a0a98a3) (q (ReplayFast.packedGroup 6 0x6d47a28f490a463abc8728d53006e035c79b840d00d23d0c133841507e21c6479f8f4d06f20a541da885b1eae2d521dacf4507e23cfc79b82b784b609ac1308ef31e66014c89f426780d23d0c05580ad036a3d142918eaf21ca354c03880d71e6e0ffc206826704b609ac1308ef31e662e9c9428f4d0b620a5430f8e11104613fc2fe879484cf02ac05681b51e8a148c75790e51aa600dc06b8f3707fe103405d87ef0dce1bb488386db0f2e2e84660841b0c3a0adc36684fb076a15cc2d44069836a3d142918eaf01ae3cdc05580ad21ca354c1ff840d06e20fb40348cdd0dce1b8c883875d271613c41ed4069836a3d141f6840d017602b412d826b04c23bcc79992850b620f743bf875d0db61e3c66082bb083500160da8f451e920ffc20680691e8216146a982671d5e035c79b8037000a3d0c1f68de910d20acc7b44005806e035c79b8005036a3d141ff840d01761c6420c8f690f222d5437287ef04b60984517471981ae3cdc03881b51e8a0ffc05d80ab07e217c479f8f3306f20a441f285b10e3244248a586f127ae066c7168d371d051c661bc92fb1eae3bca2f8c3f110720de479f4267800a06d47a283ff081a02ec01b85070dce1e4c20c83ed07e23d0c79f837910723ccc133816d0109141e0d9840d015617c2002c1b51e8a0ffc20680bb1e9a1fcc79b80d71d5e00147a1837107da10644d887930f2220843be8a48800b3d343f98f3701ae3abc20681b51e8a02ac00285070e621e4c2f8c6db1b19141e3f98f3701ae3abc0cb81b51e8a0ffc20680bb0bda17c438c8f3f10421ef428388cd89764112410c40d0156441c36d8d05199e35d471640059d5e01c40da8f45081a02ac00286d71b311fce03881b51e8a0ffc20680bb052a033c3c787cf1d461d8e0ce89608b0b01a47a08f49081a06d47a280d301a23cdc75785851e8601dc3b18f4d052a187c4bf47639e860dc40688eaf01a63cdc0da8f451e9210342f287f30ec63cfa3f9c3ff007a34d41f58f690f261e444d8823d0eca1df4148839b0f8633623b1cf4300ee0344757819701a63cdc0da8f45081a1d8c7998291104225fc2b9861d1c7230d23b1c04d1e86034c0da8f450ec645041d2cb55074a3bca3b1c371036a3d141ff840d017602ac0568cbf0dae1b843b4879722d60ebc20e857308ee187461a86151c5a1adc2e68be08b0b0344757819701a63cdc0da8f4507fe103405d8cbf13a61074067861d1e963d342c28f331c0a1fcc88387628b0b20e4466858527011fce1b68bbf1e7d1d8e20681b51e8a034c79b80cf1e9a0ffc05d93cd083a18740688eaf032e02ac65f83af0fe611dc2b98e2d119a30d479986ad19c61d8c28384bb18ca0f8c331802f0d0e04c24e9c0d11d5e06d47a283ff081a02ec3c9878f220e36dc0698f37036a3d1465f829505223d3479985cf07ca0dac9c087f30d6e15cc62140699e9201a44e98f4306fe2d346a980d318912d367a48b4d00d131266248f36969b274c7a1809f081a02ec6838f3701ae3abc5a68dbf027a05a48fa8cce9a0f0dfc624c29505223d3441c8f32969b06d47a283ff081a02ec5a686e10f2e31225a6c40d0156369466749d3836a3d141ff840d0156341c3c987910db61df437289d31e6e034c06b8d531d5e0fb464f8b4d199d3696a7d876693a706d47a282911e66274c41e84bd1b492e865d08cc09a0f10340da8f45017610641f683eb1aa63cfc0698f37052a3852034c1b51e8a3d2420680691aa6034c0688f371c36033c6838f4d1e963d0c1138d351e7d386e75781b51e8a0ffc20680bb0f1e36de6db8ea31c361d9a6dbc7930f1e1b6c002800100cd341e20681b51e8a033c7a695cd1e9501a60da8f451e920ffc20680bb00e201a4716819d0f9e341a034c1b51e8a3d241ff80bb015a029c6db8eaf26b63cdc0348ea31c3738247414e159e9a089c7a54df9827e36fa034c037081a06d47a280bb0dae1e3c0348419019e2e841f88ded9e9a089c79f4de9806e3cdc0da8f4507fe103405d83ed10d21064130878f1e663a8c6d24db780e206d47a28f4907fe001420681b51e8a02ec683c78f189310641f68bd1a35a3d0a518cdbf10031b4c7a1440d881a20044e9d2331e7d20060da83cd1e8910360da8fa6870b173c1938385195a4f820dac0bb197e036c06a80d91e6e354c7578071006e06d47a6840d13a641a40338d1f1de62f446db8ba1189218b46838f41273628c440086e50b5e3ccc2a582911e86100c3784d07836a3d3406d8f3701aa354c20689d31a3e35045d049d3836a3d3406c8eaf01aa354c06d8f37015a1b5c3ae89d31b6e3d1c6838dbf1bd23d246f68df71e7e3d2c316858710764b2c30a836b1e8616c41f7840507b937de23083771f8d37b61d1939a9bd336dc7a385371e9618b42104dc99a823d2a6dbc3cf07963cfc7a582271e812f465e88f47079e0f2c6da8f3e93a70364757898313a536d69198f409b67469474146d382be058c74180ef0da5274e06d80d51aa606d47a689d31e8e1b7439180d91d5e36d45d28db29b6b18b4210851d02da3b426d9c40d125136be7178e82945f2e9c79949d3836a3d3406c8eaf01aa354c06d8f371a0e36fc4e98daf1e8648cc79f8d4107de2e945174daf81b63cdc06a8d5301b23abc6838dbf235a274a6d2c32b1d05341e36c86e504da39ba5e8c1971a0e) (ReplayFast.packedGroup 6 0x1c401b80d71e6e06d47a2800f1e920ffc20680bb16aa3bcc660812104d61b6414a82910dca3d347998cdd011217c47a1403b81ae3cdc05580ad21ca354c20681b51e8a013c0288b551de63cfc660826b2272468a002c00f000219840da8f45097600140748e8309b21aa401d8d5302c605947578dbf01ae3cdc078804f00a22d54779828d1e7e09ac1f889fc81e3000425d800501d23a0c01d8d5302ca36fc078800f1086473a01dc00f000212ec07488431d0600140af80d11d5e05846df80f1190d00160da8f45001e3d241ff8001081a02ec0068d5300763abc06b8f37000a033c71680fb2a1a03a474140fb806e01c438987150db61ba40528cc105660212074c3290001033e07b8e12800b003c7a480010336067474180051c5900ee0068d53036a3d140078f4907fe000420680bb015606cc2918197007638b40348f3f019e14143df87250ece071a067c00f1e92028e23b8db480d30fc4aac8d86801b0004055800d007703dcabf400d836a3d140078f4901a23abc29180d31e6e103405d8e2d0ece1bbc390871d0e4a1b6c697879718e200347a080cf1bd9003e000840d036a02ec0348eaf03ea052c79f80a318e21b5c36e870f0e4600ec74180e902ce354c0348eaf00763a0c0b08dbf00920004078800f021900ee0a58f3f081a06d403480a318e21b5c3ae800f00023d1405580fb02ba38bc01d416782963cfc20681b500d2028c63886d70eba003c75780011e8a02ac0b181671d063d0c07d815d097620f2007c00f1d06057c0a58f3f000201a475781f5081a06d405d80a318e21b5c36e870f0e4603a60e3851d0a2a12ec187814901d238b2007c15f02963cfc00080691d5e07d432f865b0cc210340da8f45017632fc0518c711cba1b6c6a980d3001e3cdc19693d11e663d0c1fd8e0483eb06541878e2c82cf05a427d414b800201a475792331e82052c0698f3702ce38b40ca81b51e8a0ff405d804d03ea1b6c70281ff864e3cca0fac001036a3d141d281bb83ea084a0b3c00101ee4522051c1bb00d3000432f865b015632fc0348f3f01462f847168d73026a14e48b08dbe814701a479f80a7015a43cc79b80ab21ca354c000865b0cc210340da8f45197e333c36b911b01460fb47a1837903f60f9474185b102ce20340b28dbf01e201440198c5303fe3bcc97d8f3282cf0004053826b1de6014c88240a3881a333c36c86e50002196c3308cbf1912370412d8aaf1de501a605380ad21e63cdc05590e51aa6000432d8661081a06d47a28cbf07e201a474180a31cba32240b2825b04d636fc779804f238d028e0348e83015602b48728d53036a3d141f88071014e43cc79b80010cbe196c2068cbf17c238b46b981991c2218047a64069815602b48728d53036a3d141f880a721e63cdc000840d00261fbc64486e300d21d7429c8515029a00ee25d803a80d300146b940138002197c32d8661197e0984009403b907a3d0a009c32d1e6500362068ccf00da354c0698ba4800b0bac97c400184da3cfc0518f4702ce354c0688eaf028206d47a2852501a63cdc002840d017602ac0538cbf00d23d041fe82b71e9a0a5430f80cf001a265c3c78e2d000200e401d87cf025e36fc779819301da0c54741837b18a6134400942b7836a059c6a980a301a2001435d91d5133e550a136c0a31e8e059c6a980d11d5e05040da8f450a4a0014206800f18e206e637087971a6a2f420b3c0a31e8e02ac13682b71e7e059c0538005015a06e475790f31e6e028c7a3840d036a3d146678c890dae1b8412d826b04c21d743cb8ef31e6645a49428f4d0b62173c66c8f42856f059c0538005015a06e475790f31e6e103427f82b7191109b66b9813f1465059e0538005015a06e475790f31e6e10340da8f4507da0fc47a18f3f06f207ec74184ff04da059c40644ff81463d1c6b9813f1b7e02aca7d41b9806e028c7a38005081a06d47a285250d86050436c86dd0dc21b943918797187a3a0c27f8f3f0a0e0fb40dc4507881a06d47a280bb0156327c04384191b7e0fec40044ff81463d1c01b840d0d861b843cb86d90dca06d47a28525000a02ac1f88d871a6a327c51844fb8da636fa1dacdc91e99099e0b184bb02db0d1c74140a3814601a47a08005081a052c7578e391cf5052e6a98037036a3d141fe840d017606cc28382670dce1c4c390877f0f2605b479f814b083230f41f683859d0606e6a1d8f42829706d47a2851d0a2a12ec0dc83ed1e86134c74181630326052a0dcc0bb0156327c04388c7146105b60b68e5c814701a4002840d01760344133800f1e7e028c03380390e85028e0da8f45000a01a47a080d104ce003c79f83fd081a02ec36b86e10f2e0e1420e851d009a034475780d31e6e103405d80ab014e2c1c1da8f4d15e6028c5df8f4281470a543b483d529ae49bc051857303722eac29543b58d76470a1c2c769000a01a40688267001e3cfc0698f37036a3d147a08cbf0c3a187c7a68f4b23a615cc656916b08a64af47a1400f81a63cdc0da8f451e820ff420680bb007a3d2c77a80670ae61b8436d8797001e187430f91d31e99003e0da8f4501a23abc0698f3707fa103405d8cbf19f610747a1851d029a3a0c0398193001e38147a683851e65099e3948eae80d332fc1334005997e00140348f4104cf3d2c6a083bd0b424172034c0ab015a)))) (q (q (ReplayFast.packedGroup 6 0x1ba43ae8723038e02840cb8f4927a22ea486c8f43273204a20ddc3f10391001e021815f01e21474006800708e611c47a08f49037605cc75786ef0e3e1b9404383ef03d906ee741804302be06ec51e808683c71c3c98941bb87de2f42003c0f108fe269c021815f03761dbc37480071b0e021c7a081c99e8a0fbc7a193db20ce03c40008cbf1ec610920ddc15f01e21474006905f0e462fd43778e8302e63aba003c36d0786010c28e800d197e4e9465b83b3075e4e2c7a28f490ae602842058f430a763d3475786ef1ea21c8412d8705000e2fd479b8e8304c233947994125999e02f4914406b801a01ac6678ba51452442c6a940118ed21c041d78011024906d6066800d199e1b6436e86e50e464c7461e838482cf00041f892451aa504869138a2881e303c42598f470fe203c60da8f41246603c47a281211e8e06d47a08f3f219e059c0dcc00d0372501a0dac1211e8e03c47a2816d878e052c57d41678a4a147c75781e31e91052e23784731e92541c716412181e23d142308f3f001a0f344a2410f801a144c4c78f4881e3000421140cfa2923d22060d59d095500ee1e5803a81070f2c036c4730077565c667400d801a3abc041800d1d5e000401d8f450a8601b471181da80db0034757803b1e8a150c210815f00da354c01b80bd00e200ec7a2800d1d5e18747a586250c723d3479b82950112021437186eb0e920b1c1ad911119c206446498f488113096c135810e80db02240068eaf00da060c01d8f45197e027e21091e51e9502260068eaf00da05fc6df803b1e8a150c09f8f4680db00ec7a2800d1d5e000403681db0a863d1c6b9813f011236fa036c00d1d5e06840608e2c807701b4067803b001a3abc000812103b614fc7a392451bf101b6067803b001a3abc2968001019e0034757812103b203c404c809f06b632fc01d806d1e82096c35591c905023cdc5aa90db074904860368f41001a3abc0d08e2d034a3d2423b840f1f4e2bea078c0cf00760034757852d197e00ec064835b00da3d041fe91c90d563bcc13d828101e1030609a80c0819f01b401d840f001a3abc000817f030636fc7d381351c5a068406781e102423d240c18121034204bc0968345159e2fba090c1a1229243ec07c8345156e144a078cf3716aa27d479940cf8076003475781751d0605fc6df813f1e8e14e47a4819b026a38b40d0803900da103c7d380731e82033c0068eaf0076060c65f817f02ea0eac4438b54819f03241fe86f3051e4392036c03b001a3abc03680c18e7a36fa044c049228901b60068eaf026a38b40d09200807701b40068eaf0076020e7a38d73027e43046df403b80763cfc207800d1d5e32fc0608e2d0342020c7d38f4b06ee033c1df812f154e4172041c08302be354c01b8f3701123bcc5aa9195227233a2044c03b1e7e02247a183791ead02260068eaf018238b40d0808302be354c000803b1e7e00dc79b80c307da0fec98e80f101121b9c30e861f174a441c7a682270b523d042b9916a818300ec79f81350e85020e01d8f3f1e6e103c041861d0c3e3d347a582271f4e03040908e2d026a3b646df4121801a3abc00081a103b603ec6df842f10ba16ba07dc0ed1ddd020e01d8f3f010603067a38d73027e41946df4083800200ec79f800d1d5e32fc041806316aa2c1c76c8dbf026a38b40d081db0a7e507c1074083801a3abc000919d1e920ffc7a5803b1e7e3cdc6a98071081e020c7d382271e9a0a5407d8c6f0182096c087c20f1de503ee0cd8762810700dc0618ce913661b7c37087490f2e106c20e851d010607741ad82ca81e3030cae88086811300dc67486d90dca030c0438f6902be14740ed403b879a00ec036c00d1d5e32fc443403b9aa63cdc03687651e6e354c01d806d87e21b9c3bf87930fde370466d825b04c23bcc7a68f3303e62e9c15482591e8616c4999403b9e6e0fc40218071001a3abc88386db19822e845aa823d007636fc027806d01123d048608e2d01e238446a08f4c81e3047457d40899b7e0034757836d07fa0ec47bf8cd7073619e42228551021e430497281731c5a1f7c74181991c2215ea036cdbf005e037c07680ef1c5a3a0c0cc8e111e9a20ec7a0836d07fa0ec466b839b0cf2155c625857a8077003475781351c5a329c70940139c2638b2007c3f10e6500360d98767035a06cc6be400581da3bbc79f8037273646b41dc8e091e860864741815f0915000605380ab0002196c0098eaf000a354c006815f001e04f44aa8dbf00920c5a007c0051aa6034c79b800f1e92004c75781b51e8a103405d806d00763cca036c1970a460ffc03a829119c638144bf87230db6072415f806c80770c9c000400d800a00346a94005801e3d240098eaf036a3d1429183ff081a02ec01d84190f221b940028037010d00160448dbf00263abc00280ab02be058c0b6403b836a3d141f8803b1e7d02260da8f45001e3d240098eaf0a460ffc20680bb007e05a40348f3f00765564043403b800a06d47a283ed01d1004e0078f49015602b487280d71aa63cdc01d8dbf01121c4c07880131d06066c0b280e3028d03c604486e7015602b48728d53000a06d47a291a319ba3cfc074d0451e85022601d8dbf015602b48728d530002103436d8ccf026a033c716403b800a003c7a4800106123a0c0cd803b037602ac05690e51aa6) (q (ReplayFast.packedGroup 6 0x3abc06281b881d332fc000803f1aa602fc7a48f47000a36fc00692dd208a419c1f181751e7e3d041b58eaf088e0f0c26540bf80fe134c0d581fb07ce007c2b180930bbe440c82390030a2d00fe7a380051b7e0004040803f01d23abc05f816903e604147a480f31d06134c0d5904521f23cfc223816f1c5a2e2c28e814c82df134c9a183e704aa495c219908323bd03ce07480f31d5d03a67a3807f001a46b47a083cb199e05bc0748e8282df0f540f68f4909a646840b7421b8c5a3d320b7c0051b7e05bc08241f387aa07b605e81b88393000465f81bba0ce0dfcaca84230d9619220dccf43000a06e482292b9073906e67a380051b7e00e40068f3f079e019c36b8769196e03c20dac4230253139c1ce4105800a36fc0da81051e8a030c0028dbf007e00340948f43263a1b9c37f8107088a0e72094cf45018600146df803f010200348d68f4102520ab2082cf45000a36fc01f800d1e7e361c37386ff020a00146df81b581c2038c4b0414b8a86052c757416d824a059e3e88eae81d31b6437280e882c71f447a340e9800a36fc0b2800121ee3a9c07441298db2434c0824125824a3d040028dbf001a000406281290dae1b74391816302be05a46a992dd18ea134c9cd8f491a5e38b40d392f9069643e20b1c0010846052e006851d0a6e071c0cb8f48825303140028dbf00720034000806500ce4e6c21283791e963d5c31c8b54824b00146df800d1d06038c0b081930072031409287210e3e1b6c3888067029223349cd4125818a00146df8e83032605840068001038e147421140f3800a36fc0b080f31e8d04560028dbf0e264692079c0051b7e03142608f3f246641147a084bb07961b1a078d1ad1e81033e0028dbf01c61024006846f0f7612ec8228f3f196e54448e84043873a010a050c0051b7e00340d781a5035638b47578e8302c21bba021cf3f0a3a06e47a2403ba80e456c69a4005800a00ec1dc8f40800b00ec7a08115008600140788381022e3492036c03d0d8500ee08a8f3f00863d1c00280f10a3a00341e1803b088a139c23280f300da38b423994df0f5a1da43808d2f27162fd47a48daf1e8501b6078803b09ce0454021846501e6111479f836d1e8e0f0c00690c11d5e132c067403b80863d1c08a8f3f078600140068001248a354c0508f4307de01b47168d31199e00ec36b846f0eba43047a488c71d5e06bc133406d81423d0c0008005248a354c08a8f3f00863d1c1e1800d00d902860008005248a354c0928f450752010c7a380f10a3a00340508e2d08e604a4493853b1d5e052cac48e828297348461e40a180863d1c08a8f3f078600140068ccf0dae1da465b8f4926860282094c00500863d1c08a8f3f078603c428e800d08e648243b7905f0ebe2fd42568e83058203bc43f411580863d1c002800d010e3d040948f4518ea354c08a8f43029600ea08ac0871e82010c7a383cb008604a47a2800518ea354c0438f4100a23d1c0068ccf0dae1b7438087230ebe058c222811501da03bc7168e8308e62fd20b1c0431e8e0014078851d001a537c2548e2d08de03b48608f491c5e058a094c0870251058e7418c3d1d5d04a67a08125808605b47a3408780a246da021c087008637dc79f4043800203c40928d53006e02f4038800d00863d142a185371d5e3d240cb81291e8610141b783ef02c63a0c03d81b50efe1e0c36d86ed02ce1be20dacf43000a0f6c25d81a9068d059e68f8d19051e0acc7a5856f2b9e3cda0b1c1630915010e043804307f62f42094d1ad010d049600080052489021e7a080871e8a3e9c1fe80431e7e11840218f3f01920014078851d001a00049358fc71aa60de46678f430dc20fb410d4087810e3cfc0028ed8810f03c42a18eaf0a6e3d240628f41001a0f1401e80670dae34bc5e08e2c80870014078851d001a059ca03915b10210016078851d001a057c0028d5302fe05e47578e830326010c79f80871e8a03340e380898e421b6ca03408781e213a40008cbf287e3d2a021c0051aa605fc75781791d06064c024815f01e2010c8db8f410a3a003465f80c5038e1c8439186db010e3bccaab906907963cdc7a38dd32029021e5ee8cbf04fa09dc6a78f371e66249c6714043800a354c0bf8eaf02f23a0c0c980f10a3a00340af8f45019a071c39086db000232fc04395571de645fc4c6400581e2057c28e80051e7e010c75780891e8a021c05e800d199e06d436e8f490e463c52044c0891d06010c75780051e7e014409283a31e8d049603d815f001a00048db8f410796333c36c86dd0dca1c8c9a68f49175240bc074cf3317ce3cda044c043010203c42749336810f48cc7d34043800a3cfc0af80f102e63a0c02190c11c59010e0068199008614ec2a18f491e8e3a8438187112a1a12ec25e80e88087078c7a280bd001a1b8c36b931d199e3d0c8d68fa6800f3d3414a8f36800b02f407880071e8e0014716804302be14740068e5d1e8a150c75781951ea23d2c75880891e6d00160038f4701e2057c28e800d01da45247a48e5d1e8a150c7578197038e1c8436d8005199d001e0038e2d010e028674180f10a3a00341e78ccf0dba1c8c61e90c11d5d021e0038e2d02be00040d380871e820f0c05083ef1e8643e41a590dc8143010c0068124810f05cc757807b0086057c078851d001a00040dd80870dc6) (ReplayFast.packedGroup 6 0x15cc71680651e6e021431880e8810b3d342f68f4b000e2c1a036cf3f007e00146df800d1e8e148422383cf12da21944b4406580020a4414a8f331e9a01f490140078c7218b40034017807e065c0028dbf001a01b400b8e2d01c2028c83a87030e0a417c86987210dba0214147809b02721bbc0e28f470a3a0d6c01c8065020e0ad42228f370972454ca854085807e005c71680a3000a36fc07080211e8610140cb8077001a031452c401780da00847a1803f080a065c03b800d197e021474181a71e96005c25d92670126113428e84211346479200bc0171e96021474180c500da00847a1803f080a065c03b800d24663d0405283ad0142113437b851d09f21ebc210861d0c5a17fc7a640a5810a3a0c05080211e860dc47a580c500da00fc202819700ee003422681e70de21be428e91070efa1efc1db83df0a1217cc10d84208143069c049c07b00020302042c0c5000a36fc01c806d00423d0c01f8405032e01dc00684bd1d9e32bc38a870f0dd2029438e828f038a0d6c15a8f3722a6500c090825b010a354a00bc0931d0601ec05081a700423d0c01f80051b7e00340008039018a019c36b80c1002d028601f80051b7e00347168039018a019c36b8d2f1b69024e01f80211e8600146df84bd0d8d01b60028dbf02be05a463a8d52807f00847a1803f08063d0420383b4807f00fc7a38f4900423d0c0028dbf000206c48768f3301263cfc022844706de0f3c062806d0db21b6c3aa839907de354c03c90d91e9a2a1c0c981951d0605ac7164093807e3d1c04983cb1b69024e06280051b7e00e47a481b10002024c8768f33007e3d1c36186d90dca02846a98169010a2f9c12d8f37054239cc7a540a18dae446c0d8800121da3ccc010807917ba43648b9825b27320a3c1234093807e3d1c7a480211e8600146df800d00023d1405f85251aa601e486c8f4d007200ec1e886c3132e3cfc36b861f009a446c79b80932672489c12d8f331de607a410f403f9e9200fc0508fa71e9200046dd40a19e9200046dd800d000a36fc7a48039018a019c36b870f007e3d0405f8d53014238b40ca80df035636ca050cf49014202fc6a9804d00f22bec01f8f4100423d0c2018371001a00146df8039018a019c36b8769076219e423f8077000232fc0d780df032607d474180f525f2436418a8f4d06f615d401981e50d7e039407387a90869037e03c80211e86100c03b800101821f3a05fc0051b7e05a408240a18002028406f8422814300847a1803f1e82100c1b88f3f01be02843c880bf076201dc7a280cd19f603c44c186f081e318742b9828f0bda3d34074ce390c31037e79f80211e86003428e853700763d1205fc0211e8600fc7a084030ed6441c3c980a10a3a14dc7a280cd07d61062050c0211e86000402184231e89010e3be883d097638e4289403f800200146dd923307720e0401f95b5008500fe1de80011b763d1401f84b68113467c289403f801a1a0434f85a312cd00868d680211aa602fc75780051b7e05a40828125007d008607880df1e8a008479f8089017e3abc0028dbf001a501c36b870f014214740a68db28143003406f8f4500423cfca0386dd0e460ff404480bf1d5e033403f80051b7e0004050856f051e03a474184d303f6146c1f3801f070e400c881809281d301cc0c981610899022605f8eaf01be3d1406680051b7e00347a481970a46463c006802101123cfa06fc0bf1d5e00fc0008cbf0376049205fc03f0fa23d1405f80f0819f12ec1f440bf801a008479f94070db6032401f8001017e38b404c81a1025e3a0c03980cf03363d2410683551cf5033e1fe807f00021db4060c28f0add02fe1fe803f002600340108f3f280e1b5c38086db0192000417e8f490a7205341068e83051e01cc0cc876c802700146df80df01c2004a025c2fd08ee1c2c3b99208804300fc0028dbf001a2efc6a991ad1e82012c7a28105018605a40b28eaf1d063e9c5e186d7013238b469780211e91026607a8e12809700fc8d6816c807f012c7a480bf1d0600fc6a98f4707aa000465f81b901d2031c0628f451e6e3abc0e492271e820f2c04c815f0306033c90e958c813311bc0028dbf001a31d41608f3f088e030465b404b800a36fc05f8e8301c600fc6a98f47001a00040798f3f00960254049815f003e474426083e30df6026425d91f2809700146df80f31e7e011405f8e8301c601cc01f8d531e8e0034000825b022a007c02583e307ca3bcc25d85b1079e1b1c757820d051e093479981e9048a1cec36d86c5280e0db47a281c91e8104560798f3f099e00146df80bf1d06038c01f8d531e8e00340008cbf0122057c8e886fb0e1e0454757818302de0f9c61f93cb097605240cc8e2d0e9604aa08ac0051b7e3d1c05f8e8301c600348e886ff022905be65f92c281e700fc6a98001197e4d4ca1992c3294502fe01f8d53000203cc7a480bf02be493471740bf817e3d147a380f31e92134c8228f3f000a36fc006816f1c5a03848e886fb0ed24e948338f4082df03cc7a4807f000205ae07a91a7244903ce05f8f4507aa03a606481b8817f00fc6a98001197e03a426680bf02be0244473801f25860f9205fc0e9099a001495c8001007e354c7a38dbf017e02444738c7502d6007c79f82c107ca111c59589ec817f32fc000803f1aa602fc7a483d502ea))) (q (ReplayFast.packedGroup 6 0x25141c98847002a2564332868121261a7c18d82eb01023fbc8f18ca5073a368422e81151e55020600a89590d021a7c18d90930cca254404081210a7a0456a0f80e4810311fc4a18951128a0e4c71183332222243c5ec8949073a511c76d877506ba0f4c7cb83a90c620c142cd405992a2045419c85a3212601640408125040a0394ad885e105aa323c29e91bc810308948d580e50249015e1c98413101e233c095820501ca09cc12980811a5a015a095c41307263554a9d85e5057648dc499412592a20cfc4ad81150672250449188cf26ee1f4c3ea87c10ff615544a9812512ae24ec4a2412592a2233c9bb87db0f9a04844a7909308fe2514a5b947c8243168c3408dab128a2524608894a822b026c4ac410f8bbe233a083c8c125ce502a082c5f30aaa509c98a40f5860644f2079c34f08f903c6a01863a8007150429a80030c7d03aeaad8a0681d3514c5b240e7912632ca072cb4112a103861ec959f037e246a06fc313103103360ab85e909be193412083d5132a0cba064c9db23f5031e0818aca818b062c1dd808581aa0212060c1b10df902fe5b08b0701422cb424d8693102a511c58d40a196c202fc0fb80a116ae2c6c4ab84a50d26205440d881d0faa1e1c3bb87cd160e0fcc1a28b74817f2c6c0508b5715e2255c2528693103a1f345db8b06814b518446740a181422c1c2538956814302845a5843916c2029456c8d67093e40c440990351a9a2dd484e84ef253502965b08693102a1f540508b4b163602942a7855116d21a2417591b8814b4ed458340a181422dd485390091679028627380a116c2028e1a281f681432d845788667066229d4961809f869e359a04dc33903ed026610e8000812740e44ac408380d6179430688cf128a154ca1e894680d7252c43084ef12a225144a48c0d0f3e1f64035806da7760ccc467890f13c6262a035c9451292253c2598c552126255a00ac06b119e01b44a8868b064a3c4c5a08553108e1784636895b2246204c81a91fd0bca19aca308923040e51242778bfd1f9221ec1958e9106e6005421580eb0d9101b603588cf108e08144a8820f0aa617847f98c6d12b501ae51f868b064a254478982431681019e15f89228097363c87a4005800a295a022c08d0511010e27288ae807f0af415d8a08807700ec10785af064a3c4a01dd4bb123600ec15f94be80770b742d783251f1900e686f8021855e40da00bcf3d10ee2d52009cdb9047a373a008cbff27b9003616f8368800f3d848118577200d00162f585e914a9000600380171d5e00041dc838100263d1400680051e92069429d8dbb007e076a006c0131e8a004479f80171d5e0f3c0b1400580263d1400383b9003e00146df8039002e3abc0068001197e00846678d531ba202148c291e700d5008657d80211e86101401d80111e7e0dbc00686d70eba0f6c2808e3912f100ee0098f45000e0ee400f80111e7e00847a18001197e0fbc0498d52802700847a180111e7e00341e6940700761b5c36c851d0eba010c71c883d1c9a3d22008d233000f004400380171d5e068400089ad03b1004600b8eaf000e06840108f43000a36fc006815f007201147098013013203e40978e83002214e42a18f491e8a3e9c0cd84bd01924eba008c0171d5e000400881e0808b3d1c00b8eaf000e06840028cbf025e2a9c63e848905c900fe7a3800509121fc2008c34517da043a003ce2d1e8200847a180051b7e003401c8007002201149c54011800e00146df8039002238b407080211e863d041b88403002e3abc03b800d1f4e0f2c7a38f4b0c4a3d3401f8f49033a0bf48f487030e1607943be877307ba0edc2d893990bea296406380bd1e6e354c13a94a4800f004471680211e863d0420180171d5e11dc2398f491e8e069429c804b1f4e0eb482991a10a323d2c30e84bb0d5a189400388c71e9a20a43c0404b802e3abc29c81a5000a36fc01c80211e863d04006803f1e8a032403386d70eba1ce4463403f802e3abc0008064802300146df8e2d01c200847a18f410806005c757800d000200fc7a280111e7e4e6c02580651e9101163b7877320be1b8478b8d80802338b401f8f451e8200440228d5280cb14ec211404580423d0c006804501063d1a022c01702cd0046716803f1e8a00847a18f410806005c75780051b7e003465f8c7502ea060c7418199008a3cdc01c80c700223d1c2a1809e80230f2c239806700221b5a022cc75009a374c8c2403f80423d0c00b8eaf07da0fac6a98f3f009a317446f815f1d06032420780051b7e00347d3803900ce078c36b4017808a3cfc01f9233002e3e9c36d80171e8a03340028dbf001a2fda01fc017017e354c0228f3f007e3d1429180cd032e00340008721038e057c9354045802e00fc7a2852300423d0c006803a802f005c79f80211e8600146df80451aa60fbc64f86e500d9011600b809b1e824e6c03280051b7e005c79f8045007e065c0108f43001a03140f386db00cd026e0008cbf0772007c049c085084626340484085823646d2036c06500423d0c01f8405032e01dc06286f080cb005c65f806527363d2c1de85870b163d346fd829903fd019600b806d013600146df8f3f008a00fc006800100ce1b7439180651e820ee41c08423029656d41434065801a00146df80450136019c36b828f00423d0c2028ef51a5e) (q (ReplayFast.packedGroup 6 0x233a0a4ca1515fe04e60318056826322e4462412b860e2d62092ce01079a37c208ac2b91241001652b80050ff903ce6ee869b1bfd032677c8f1328ea0a7c320830a813b087401ac7890001008628580211f1e0cfc079809d006a0cfc9284035869e008419f8e1920c64dd401a86851a12488c3328dfb0636443c71c4035804200d482690630cca1a146878be100721a6c04e811101771c1c02b409d8042142c7c785b2807302ec45c40358042068c8ee850b2782533a010d3750a1600d47c080212082027420f856f035200e204ec09d01770cfc8b3409d9dfe00861a7802128ea0322010c0c9006a3e04010862d0b59008601a8fc30a16008425a81a91085008619f831f0192179401a8f8101763f0c23f9375013a00842b784b5083e36743838ba5124a24c4494892f08f224aa010c0c9017600d47e1850b09c20084308865909ae528cada84b48193142c91e833f206e1964a40832b0cae2184064831f09c2135c96587891c3a2dac23e8f6d02490326270850b206e196426b8861006a02ec7e185a5096a41cc6bd40bb8176032421c8110819303242e59223022a199433f8662822b138408a80c90a1602ec01a8f8106224dd41a9809d1d5a0cfc092cca300750456270850b067e032465185cb10c240dc32c948106563db401d40c9817613842859569022a032422441158a16138432c84d704320f92064c0350a16008481b81a913ae185205dd215006a13842859569004240dc05d84d7290205444eb90b325960f842e2898d23b2548c2d28fc71c7233e41e28cee8177055c32990370042142c27084db007242cc2e2898c807341cc2244035a6ea00d405d81732902196401c40bb89c2142c0648659290202ec2a28351222502ee270850b0192196426b92cb006a0d3c05d833f0a860c7c08889df183d032601a8989022102ee8318110806b0d3c9ba850b09c200d405d866522ae418c42983bd0a8638e48448a84817700d405d81a3067e00d4839847d26ea142c27082af0c163a9c18f89df18b608cc00089db1c12045205dd0730a16138481b8659004a135a01ac1250a1613840d18035015a02ec0e980d901a2170409880c920c60ef471c839d0b520bda064c33f0a16138428e84bb063e04e481b86590cae135ca4092cb065604ac881847d1af60322095c33f0075032606489db00e237746e58dcf1b2237846ed8de5080204aa09cc33f0c2a3ab401d412b852206747324035a6ea00d40d18125067e142c27090370cb2195c26b9481065604840958f6d050a183c1f2412b8a160cfc430803a824b4dd4753412182ea346a08acdcf1b2208ec4ba409f9dc20f1476d4093a0064332035d51b29fd019e6a585d280b30d8c82a4057802a254402b805912ad015e00a895100ae2564035833f00ce1a54049809e80d7254400a805712b20cfc02c89570b4604944a9401580d625244ad894712a200544a9894b128a30349558d8a80d701ac4a3406d8c06165a035c94512b601b44a78951002a015c4a989590ce615446c587d3129601ac3e083ad155615f44a0821d124501b64a2895b00da254204fc115013e256a08ac951119e251c332894920f20cfc4a6894313f23e4204fc09f1292252c4a78945096604544ac805712a104568498953092a0e544a8409f92a2255c35694b71292253c62a89448127250c5ec8f908107253c036c947002a254c3bc894a80d701b44a9895100ce256c4a58675128e19944a2806b1b1625243e984e70f8221b42bc8a4b12ad01b64a88067002a256a035c947128653c43cf87d900d9019e19f806a802b00544a3405980ae256419f806b00ae256433f834f2646253c30e894308fe27040af8059128e259c4a2894b00ce23cc27784f110de2532033c3930f8e1f2c3ea87870d9e15c41fc902d1499016623f894f00ae25644a48abf128d015e3458057022a015c6b388cf0aa60d14049405780b2015c4ad808300ce255a041c08300ae256c83989768107020c4ab805715de256a02bc68b00ad020e041895b00cf0d3c03340838d16020a033c68b03ee11f403389468127256c1118ff280cf019c4ad808380ae024a033c9591286020c4a981210cda253c20a80671b3d020e4ac8083129212144a5408392b2250c041894d09c63e444c5834f115e11f2041c083129e10544ac89430256027c91b898a8257179430688cf0aa63aaa041c6671286045427392c3131501ae0908953128640cc041806b0c12255a090c945128e250c6c587d90faa206c3fd812b024219949f2895712660e2c7c8412ba6c22562092c945128e0e4c4a180b312b2262c3328943128a251c6c587d50ff604844ab87db0f420e4c2f08f9128960e2c920894d12921fc489941218826019c313411592b2359c08a834f12b504564ac8943022a254c467866b22460294409903523fa17a44ab8945072a25241148f90822b256408a936110361b3c40a87e7119e154c336903f040a02946ad8121273e251a090c957128e0b041cb8761129104564ac83391acd024e4ac80599316026c4a14057928e016402b895280b3094cac585e50125015e4ac93891289005602b801512ad015e4a2892300ae254200ac951128a016408a89590d02168c849801508fe103c20891ab129e233c6d58553129221d44a5411592a20e4c335885f014a252412182290103083c160401592a2) (ReplayFast.packedGroup 6 0x3942468870818742a404880c100b2003c34e868109d619948f180c30462073c6898f3c818742a4041809100b2003c34e868109d648c48f1805704623cf41b38eb904462c0c034c21d158d003e02c84eb0cca083c3078d451a7a55cc92091c904fe016427586652586433c1f48761018210840348bf10a260ee4047800f0b260fec201900480d30cfc0608a5a801f01640418445012201a4061800f1ebe08ec7d1400f82be0d8c00740c39aae08ec6b440699eaa08ec7ca400f818601a4007836f1dc5016602c8d4500b2050c40387408287020c34b90a90182016402b8bd30286167c332880708d2227c330893f046e43f412283e30d722bda122d0fd1a51016602b8245067e050c2cf90a904aa11a4a8e805884ab42a4a3f81430b3e0cfc02cc0c1013a42a40a48a5b091a39b408f89c3037a01647754245a152091412a8973113e02440418195832a015a12ad1e32249091606090a9048a09544b991e3045a300408342598cca3244340858f0d390956048809d21520954164805684ab458c919855a83e7123402b4165ab3e03940de83d88287059406084e3028503ae0758e2482cb03044f4843902870cfc28941199b8a45dc99d84668183020c08c84e701820d8c2a340c184b20464273854d0286109406089e908720cfc62241438362030408c84e70c5227a421c851a82330464060c4e903aa267449b86650182263208cc083217a0274854839d00ae046421780c7037212446f34119a152027402b811102322b1c4c38af88233018c04840fd80c628dc5314059813a020c02b8149091a02441b3805914b63752065d51d01ea198a01ecf19010642a4a3f8e2502be0d6c01e911706c63aa2048c09d00ae046404880cb00ae0274854866504d603f4a3f821904ce050c22c92c307d2281c0f98e62828703f413582670202095402b809d21520594503811f142605240de94ff0e1a050a0b2c0910196139c4f440fd848a024495c82550196015c04e8261023e24fc6cd8a13141603f40b28d3318ba219487e8d7e81fb047c705948f033e052407e89b484d7032c62342678196024433284e31876433c961899884ab032c4d7409180ae032c0dd8111013a42a40d48a07135e047c6cd913d025e458c0484245a15221e2048cf79003602ac04841a980ae02742438a0e8197015c04e80cb0233124450540cb941a032c041809d2126015c1ad81a91415032e8548879023209640af808321520d6c70b83611c7a032c13382551c4a09ac122827b218e38da12ac35b2152020c08c83611c7a096c0af90bf1c620914149828304a909ae6998e3d040a4564776828484cf046404183611c7a28740af90a906b6083c1338e2504d60354699910122b20a4471882a51c6d09ae08c8a1d04ce109c08c8083041e389412c8e1706c238f4065866506b624dc4c681b121da178c71b85b10e6d099e1078e25133a399c20a959e848b096402b893f023249049838fc7048909868548a06823342a4a6040eb823e0464075942a84b30d8c0414255904a34ca126c283230909167598e52813b02745084223a4fe08f41118ef7044f0d9c43842238276050470783671c55065649f83670329087e633828c818f250406389c2841b083c16a85a8840f4b24107419599363bda083c93f00ad0306062833f0181027609c8afa8133432c49f4083a1523b940838083013a2b32041c10701063b948548099140e282c10680568133041c0418ee52152015c1038149134e065404c821b80c62b1a0cac23118a20652103cee521521e2408390a90132081a04ec09d1421083608f83ad09220ef472d947f1be906566038cb10025049e653931680071994a0f85e11f4a0b5400141079dca2c0c09c8a188107020c77281070a623b940418b03020e2ca482a8b6d024e269c0a48195162d049e0418ee51671041e35081010cb242a408340838d42040432c90a90106041e2348ca5024e015a041c107010642a47728789000208745074107820e41540418a21043a3b948548034820f020c35081070436083402b8487023e026467b8e46841b269c10689ae8437041c4d389cd041b040c02b4107888a020c35086571dca42a410681491422086c57d8b37072a2cdc5b8821d020e17942f988cf0bba17541ce902b1ea5086e38486a2841b020c8548149090213e402b811f21463f4a041c20d0d4204043348ee521522b3456a8a07158e2b4c1d6808304362b2a041c6a10cb242a44da846901063294093421b872a0b3a106d05521522b72103cac715a61de45644163a152424c16a81631ded07fe246884883f72c4c1dc41f5979e36aa0f9ced3119d07b65f988cf1ace0d3c0f694610cd6124a0f6cc03072625f20f4c1a31f51079e5ac805683cb05cc08841e3843a2e320f0d4f5140106fe0f0890d126a06fc49e41e18daa27544dc41c996aa1a6c79e41c78faa4ddc10282c0800714fc00141c5857e37320ddca0f020626ba0dcd3c7035f0e4c54a405b80b6015a0d4ca0914320c641d68b53140d069e275936902ae0de41f28e032a05066e32985a08243067c09041998cde351a0cbc6371a2906561c88a78832719bcab540f581ee03d2032c0d900c905be2ee86d082db02fc5b9416b8aba30a20b4c23b0e59059e12986550d4a29020b1cc072056332a0b0c45d0739054609a8e6a829b53f498a814b93ee))))) (q (q (q (ReplayFast.packedGroup 6 0x94c1f340c180de01cc03884e52b62055c02189cf03164f6c69d925f294634fc1048d3901820f0471c42099a1a055c4e7930707c90306272818b10860694539406f80de0304045835303af0d442b7417da54e0bcc1a98092818305f40398077018217843b0944b1162075c46a88d311a2130c27987b70f721f8c4189281213a235c45a82eb254d075e44e807300ee01c40eb88f1164a49d41cb92ba83af226c039807700e2130c27987b70f721e2c3f1883107ee4a041cb88e3213a4a9c17588b6818303040eb8903041a23720ebc17d0182075c045808d029201bc039807504124a9c2ef825305e64b347948e851406436473a85231d0d082603b820911a23af446b41d780e601dc47d890911ea130c27987b70f721f8c418909d117e0bac9538904818305f410d80c111b22c1c20884e5259a022c046807300ea3a14153874f036238d2060c08d09ca01bc021874f187e4f2c27780c1087e5194458807700ea075c46b88b50cee403a0ebd28303ae1e1489788bc843713940be808d00ee01d447d89030436010c3a793cb11f2133c2f485bd28ca1f8c45d882f2629086e03784dd088210fc060416b82d60152106c07300ee01c448488f711de0fd49449136841301dc03883f503ae1e143d888ec82fb05f40f8c66504e21aaa0f0c02107cd01ae03588ad02e201ac456800f08fe0784138805710ce476408184e12142226a0f0c06b115a003c257889482e309c459d406b83c205c4456889b001e11fc039807700ae2264446843109e244dc03587b5110a1e9c18c8d2b11424b7c20b88a883c305c447f88f1067e240c19c88bb11d2003c23f80730a022d7c42b4171915a015c007847f0cca01cc03881e104e250340a48867037a040c0b8871b0f3a113c44683911121078644a82711165077e0dd805683af01dc0388075255a0fd20e0d37b00f9028e24f8d670286199c27592c30382028c0fb849f0286075c5448a7f152219c41c9868f0166206c55d86cf04522af45518627057e07820ebc1c1014607dc0a18ab50ce2075c3e48e3928922a5a0ebc4ef093e359c0fb81d703be2a3c54b41df8d1e205440d881d0faa1e1c3bb87cd07e643ba0ebce39072602cc7c7945c8383028c0fb849f1ace050c275866703822a2c5418a7d153a19c4250868f103a1f34967893915464a5a0e0c49f028613ac33392c31acd06de0db8a6483332f140e090288287359c24f81f70292058c0a18b0f00862c445e28199038305141ea8d5e8287532c3478813206a359c24f86471642010c88e8b31207a2bbc0a141959d9606520dbc04316210656272884d23ee112a0a1cd670d162e540b684150c8e367c3fc8b288147050c051833513ba06545ec81c1014606dc54641c1829206540518229036e1a4c34784a521c106de40d86cf0292050c0518b1f16ea35ac15e809b15e9050e04d8143014606540db8a5b289106de21c9544834f069c7ad4195832a0ce412d8162832b1a2c05181f704b60cc44cd90ef29ba532433591650d19058e57494dd0c8e4b1a051c163029252f4349881d0f9a206c36780a30d5a0cd412d868b06621d6c44485b1258e191c571866709d64b3c0b6825f20ee23cc6b588e5052a52740db81c104d21bdca2281d682c7028c0a1c25b1ff5044e1a08bea82172d8459b8b271b2a2c52058c33310cd01f603e807f0162482a083d21b194103f60ef823914ed03ae63d821d1735032e8a3828c81934944061c49f1fbd020e01885df0aca094404140c180664414abe409da0c20da2048d4690425020e1f185d880b3052402b89d1037a271201ec321001f0164340869d001e160c8548083007a199402b80cb06c624fa00bc1f10cf5003e02b90a9002e329c89e803d0182003c3f8809c802f42a443c8083001e0244060801706ce041c01ec0c1001e1fc404890a90222049c01e81852a5a01248ec802d25e24c2c77b403d807a030c02b403d8106003c02c812701821fc4088909308420e74340869d012242a433282a504b2160c0478b33160200f40898209003a0a14166822c8187020c0078127215251fc06087f10122089c00b409d8122020c49f83671b8d016602c85a900b2003c0608091013a1fc41ce8421144e2c045838ff517be16444de824880b3003c1ce800f01820244854805901861fc466182330192329c107931705aa371c02b40c9a152020c04e80c100b2030c1de8cc30466003c3f8809102c6156c1b3814301d6015a061ce23025d016685488790182003c3f880912152015c02c80c3180e329c10693171b8d030e02b809d0182003c3f880912152058c07e8e25023e086a02cc0570182024485486650d3a289c1128659158e2c0c10780fd043a0322007c08306c6016406193eb0876433c00790a909d648c406080910cca042c849842117e2065496183e90a2610840a48a5b298a407480c94d923dd065602b80fd1ae1042e02c80c31a7a042c89d911f001e42a43c48203001e016406193eb1a7a042c89d911f21521e249f980c1049d030e85480c323c64c2a061c083001e0164854809d09d648c404880c306ce156c1bb92c10329030e8548083013a088c02c80c30d2e35448c88ca509d6199411b866122ee43fc1bb800f012248c41b0855a846f48841bd9155031d088e061800f00b242a404e84eb24620244821855b248218d42d44143ab3e) (ReplayFast.packedGroup 6 0x282c13882670ae62b7c0b3800f05aa332c9ab81c884e3059c5808267021e199413a814915ee4324920940d15f22bf439f84f30fa640d4138909d158d09d60b382670cca26ac8644271911e09cc13590c884db08140b38b0106b6099c0878ff125d6278ca2587d302921acc57e426794162c04a64826715f2298c0b3800f08fe043c3328a37066a271ca068afd2a6a2bda133c10f248244b20fac9e515bd043e0fa8b07021e2b7c2f0941283eb18740878167170a53242ef88cf160217a40fa87e90fce1f5c3fd954d2772462c277817b081e2e440ce41f5970a043ca6485df119e17a4580864d1fe203348ff8af6838f07d43ab410f838e043c50581c7119e298c2ee8a37160e083c15d826684d30e740bd8aad1e15099e5c28b0115ee059c0078267095e015c0a48f1103fe2bea133c39d02f6515c78141c78b620ce40b386a9038e2c1cad88b011416083c63082670b461a0496f805704d20d9c79e883304da36f409a88791c5109b639e800b14c509a635495b1041e19941b08a4f1e7a5474ac1426782ce003c19c81c7160e282c35495b1041e2c0463082670d360d843c48f3c84cf3c4c3c4863516a9071e5c28b0106722b1c2a985e90cee1ac43fb882b0faa1f9c57b85b9277101a62d8861d0d5a15cc30985e90b521e240348f6482cf2c240e381670bba177c53d825f867253220b3cb0904d2059c0f68813206a20543ea825f170a1ab413381c7175a094c580816703d709ac139872f272d059e0e3825f170a1ab45848a7b02ce07aa135c08b234d097e584825f299109a612f8b0884cf2c247f8825f81362c020e3c8cf16122e1412f8b011ace07b40e3881484bf2c245808d6703da204c81a88150fce233ca4f8b030faa4ee4335881b0d9e2bdc0bd943904522c1a0cec19d0291097641692d683d72c04051898d093d05b6007866505aa1784001c0030d3656da085c34f021501ce039816c82fb1a2c1a780c882870bc47304073869e0cfc03980930d1600ea049c10b0b62057c19f868b04b6177c129903d01263ab414593550b4e0c747b98d7700020a5c0f591f0812701e4045808d02fa054c0a7809280e70d3c085825d067e01cc0a1952684bb010c5774073869e05b412f807309d2042c961833f207a1a2c2d295c680e701cc19f825c84bf05b4033834f09d2008408586050bba1af475b850f065643b40e990911db906566548a35004624420b6c34f093e0cfc7ef406782da099c0ca833f00ce0976a9392c7090a531a0ccc33114c90656033867f033105b633f86870216019c59f8b63119e2a04584410b867e11f2039c33f29b9019e33f8b2f164e019c343833f08fa127c274864f25865372033c68704d2050c19f847d04ba1a1433486ad00ce1874348881b103a1b3c3e6814916ba2cdc5758b1504be35ac47988e50216179415882bd09de13c40d98d1100e6065453740678d0e09a40a1825d00ce0cfc5a28aeb242a3f72033c687067e11f433f86690d2220543d98b5100ce17740b640678cae02fc59b860500cd099e32b826684d3097433f8269165d06665b1867f143e1a1c3428b6b167e2b6c0cc8b0884d319fc59f868516d62c745b1855110e9099e35b910284bb19fc05a415b82b60bda12cc28504b100de6ac803704ba358a0a8c1511c0109860888a1d00ae06ec5e442598446015a12ad01b204a12f474f425185a60d22127c0571392040c586424d9dde16d2124ce23232509162f59038846f198496a40f181e218f2113c62d17ca1af2111c5fb13f5086e5298209069e08360f688152a4e1f540bd85712722282c0748a0f10be2832104ca6f14ce29a42428a6483e313a47f841ed869e448c842868e8013002486241af8d76550a0ced4d9148d066633e8c13181905ee0d7859482e304e4509416983624f020adc69b174504c61ab831a818319fc30485a30abd02f60079322816322947ce4083895e003a03bc00f063501d6007930480e738e45a740379ab216fc1328f00800b0024734800f271a096c1ad88791c9601d43c48001006e0344002919d1fae06741b281a3174a3e340ed82932822150c7e74005806e01cc9c68e690f1201d445c86651c82060c12692c31452001409840379cd24e343c4807506b6096c720800f1aee0d9405e803700022e947c68a1d05260b0c3a387450db61b9439387ef082648e47e740759cd221e4631805680e701cc734887900ae0d946314073a71a39a43c4800104b60d6c5d28f8d144a29140b4811f10f2392a038c13f00ad01be129815b254d0026039834f001201bc40a807080e700240378815261e2212038d123116101be03780730f6601c403a800900ee052405880431132066444d407789fa01c2039c891113a1e1c04187b300e601c403a83310666220c021886a80e305c440a8787113a030446b807700e223241c983f68183227400492810fd2205c060406f80de01d20b8c009018307b43494075911201d444e408380ee01c495a407581360022039c07300ee225493a889a80d70444333952e801301ac44480b1115a01ac0b88009111201be198888080130304037866500ea002433f83e71486094c1948c7e801301d404180c100de1994004820918fe0ca41f38a431d5a1a0c554407580de01c403b80751aba0cac4e74083810601bc4e7817b03e1020e060806f07ce09cc04192688413)) (q (ReplayFast.packedGroup 6 0x4172153c04b18d50a960258886853f012c5f042998096200a14bc04b0ee10a560258dfa8527012c9674291809632b2147c04b09a90a1e025957a84ff012cac1427d809655e213ac04b20d509ce02593ee8403012c10042718096507a137c04b27bd09b6025901484cf012c42041fd809607f2132c04b27b9097e025921c841b012c8e441f7809647920e0c04b06f506de025905a834f012c82441998096198a061d4fb025a10f423540b380d207eca1a40a180961aaa020c04103ee024c03480c30096028c24f847d13562ad4338819920a25372020c1f700824b1c02080930382069c89188130f4607dc24f847d04b625f45648057161e1e940db404180d2024c0e081a7224620543ea88130e9a206c36787870cd607dc24f80a309d20e4c05993b50ae2153c325804b08fa4b3c0508bf90826177c6cf83f9156a010417d41c18096024c0fb80c3014601a424f847d004226ac0738331298e2ad44c592c7115610c408f8393016644d44c0945c834f024c0fb8069034e124c349881510361e1c367804b093e028c274847d21de4b3c0e08b1f0142177c32f8b78834f07dc23e8093093e028c064d36f0b9222ca061c09300d207dc064895d15c20e4c5bd868d102a1f5406140c98096024c24f81f7014626ac23e40c394c215c2049c1f701262f1c0fb809316fa01a40618bcd0942257c3458323096e377a061c1f72a4e012c06481f701262df406184eb0d160e2c5e392310646257c08f8a2a81272b4c198825f03ee030c106868b019201a40498109227a0c8c25b8b3710fa015a049c0c317b2024c0d38ab915622b043a980e684c7181435e425f809607dc061847d1356549a106c1f72a4e07dc7ef8ad31eea07dc23e868f102640d459b804316ca039c280909c819307dc034868b00e611f459380c92a4e126c021825f01ce20543cd820c84bf429c64e424380960e2a0fbc1f7109508364618b14827304e4034420997b210820facba300d107c61df90431f3d07ae2ef825303d5070612985df1eba0abc75b41bd84d609ca0c9c4a300d105c6025898c820b104c03440e782e201a2040c2c1040a07b440a87d501023f7ca22937724e2090c7db40c385ea030a025c66700d25694025839d06860f3c1e58ce68097012cad281930cce0e74676806901ce45ec6a48cc681cf039c681404bab4a01a4025866719aa0e7408241938cca199c172416787a201a20a6c3cd00d1052e1e48068820b012c1e78cd281ff04d402b40b58c1e0ee2025c04b02ce02d2025c0b5029646b402586650cce16bc2d580ff1902083c082839d029a322c1048892829b012c03486650cce2a645528a9f1542064c54d414b80d2199c0a6814b073a39520a5c14d00d2199433383c9029505360b380690cca199c67c83cb1669012e12d820f0095039e1e78cee816b199433382e51669012e05a804b01ce01a43338105192a0f34ae141058cca16ac3338105197205342c791b3198a33ac11c8eb2829b01a4332866719e6052e1e584b519f9041603486650cce0f241e683d1020a12d467a41058cca199cae240e780d233fc64c95a323660412025c25b0096059c66882631979012e0b380db01ce012a05ac25b029a0a7405a81672806039e529814a816b569412d814d053a1a9c332866701ce4d042a680b504de32ea073c0e70cce1fd466f414d8cce0e740de86650cce2acc12d807314a608340a641bd996a099466641678cca13da073c665041e039a0a6c14d0cca0c74333820f1966224c0398aa8829b4604549414b8cca23f2087d3b500d104161e68cee80d32e1457d8069020a2be2034c10f158e01a40a584e109d22bf44e385011cfe015a087c1c100d20d6c0f8814a820b01a4273814a80d301a40879241037901a60a48e3916162be40fa8069029a04140b3888f15fa13cc12f90c904ce01b42ae910304a609ac8cd8b070bca1ad2133c14d15fa2c0446787f102f62bdc1eb8efa84bf070408241f584be04120e0c33915bd05360a6815f037b3fc419c8104829b043c0b38665281a271a082cb0100ae059c71c810f16160524563810515f6476492084e3138e2bf492a923a820b0414563814900ae01a471c8167029a4b7c9c681c1138e10bc08881bd1b5243f40ce8ddc83830414087816723b2003c23f89a302f610840ce8ad6829b2c2c33b8af902ce003c23f810f0cca0534a068afd15ee05ec27991331df61e641ea83d7206a233c53886ae829b059c007869b085e04441ce817b1be1052e08791d902cd041656f8b850292282c563835b00d2043c0b394c91fe22c040828b072126512c5ec847f15fa2be40bd8558820b053441786cf212e052c8524069960607044678a0b16022e142f9810506722b1c133810f12e201a416a8b06820b3fc45c281c1020a07262f988ce820b07040828167021e512c4678afd02ce2c040878665131a2f6457b817b20fd041608285731c7207045c28167160e184c42a8a0b03920c640fa41c982ce043c59d8421033a3f42082cb85021e059c332944b020a2e040e484f3131a2e0a0e4c167021e512c0828b81170a07242f98b010aa219cc9d883d716fd04165c281c9020a282a0e4c8cf038338e458581c1160e218c41587d50bd6099c58092eb0fc21ffa0e0c2671c72043c0b381c923b207042e3400385aa003c3328002839307241368ade8393) (q (ReplayFast.packedGroup 6 0x1bc03e8dfd00e62eec5d990ad176901ce0398339093d01ce023807300fb026c5dc4073808a1d84064406f808e011419f806f1771011e023835b008a02fc037c0c90ec205f2023cb1f008a0324023806f00fa0d6c23e9123102640d43568045014a512403984ef293e3214040822902a90296a2484ef004901ce61290ad185d01be02280c900e6512481c85e51d9613f403e806f01ce44c49d0406f85d6484c328806f28d60b0203ecc27215a30c2039c0c90146011e6fe80be808b011424f8d6701920ad4051404580e603240f688150faa075c02380a50bbe01f402289b7040a06f41604045814a011c02280c90bbe07b44099035102a1ecc3ea82eb04a64a9c0a290390e5e17942eb83d524ea039c02193970581011605281d700e603242ef809b008e07b440a87b3019a0bac9538145066627ac02180452a26039a052c1d703da01cc02380a5102e233c05f8b1f03c319ac12e40a583da20543ea82210c8a0292066c073008e2eec8588964814b0e5c0524047808e075c60e80731842091460c866b03da205c064825d21aa306a023c1d7165a075c0f081e9008e039c467807303da20543f380cd1661011e0eb81e103d20bac03981ed102a1f9c3d987d50192096c0f5820d189e154c9dc83d726d6011c1c782411c760cbc21b9498841b07b440d86cf102a0b2c46741eb83ae07840f481ed102a1f540399377189e402462041e985d60324909807303da20543d987d50bbe4a9c0de8043028a011410280e707aa13142b541e181363f6a0ebc0c903ae090c04d8fdb03ae07b440a87d503c2081404d80c9136e090c37a41d783da20543ea81e1040a026c0f489b703da20543ea8813206a032437a81d726fa07ac4f841e9813607b440a87d503c208149bb80c9102640d49758fdb03ae23840f588ce83c30324160824303da075c0a481e10c8e42b459041e1902640d488e8b0e83af01cc3ee41bba43e345a0b1c4d701cd032652980c882bb210c07340c98d163fec0b184e9019205746b340c9819253740f688150faa06eca2f95a7258d06ee0b18ffb09d21a2c0ae416382c603260eb804100d23feca63848f042a03240dd80e683af028c7fd81d70ca2039a0ebc0a303770d3c87791232012531a0d1c1a31d4e2f6a0dcc33f1cf5030633f85a325be030430482ab060a09f415382951b4506561c8806882db0a24195818682d7120c034415d852600ea098d41501cd01160a9825302d601542eb80450aba412a092c34b229d022e2c1858d033101d67d98fad097a3a2201cc07500d2022c092815b00ea00e429c850f095e0ee4900930703ce01d4257803907724c1c28792010a721a6c05d412580ea12bc1ce403980ea12bc1ce807510c2022c03480390d3635045d1408b826200840928075095e4c1c82b81110a6e218433f853d0a86022c59d80c5065206642e185e2824b01d429b8861024a0574315817082bb01d42a181252b2a495a092c125007104c603a853710c214f431591d8824b01d429b88610cfe14f42a184af01161a6c7608d41024a01a410b8d9714a2305a092c0750a861a6c2578125073e01d434d8543095e006c02b8c570045049633f81c1061e02ea07ec0fd00d102d60078ffa811701d4257808b016a150c29e820d1e4a0444092869b069e21e405d4125816a12bc08888b9217a150c0f340b5811602d425781d700d1022e0b684af011604c406980db01ae0b4c055867f03760ef491991ad052a0ee4900802f260e04942748caa824b01a4257802102ba049434d8194824b0084073812505be06e43068e571a8607a20ddc16d00d2022c09884af01b6075a0b6c08b0262034c06d80d722ea0a2c0dd83bd246605b20ddc54d09ce110a098c08b054206ec007905526a2454c1718131212643a46a883bd011f023c03441bb811606ec3548e8f05420d4c2b741bb80d212bc0dd801900560ee41cf815b0a6e1094318886083770a842b78ea704a23ea46028a928117022c14281bb06a643b20ddc07500d212bc04582850042039c130833f0a8614e40e98861065607840dd88b91a8221cc63984bd1f8a0f247dc41bb822201a433f869b1f120c6c79e82ff00ae06ec14a94f884c312bc055808b22e20a1401080dd0a6e107c19591cb059e1a6c13042cf82222184073867f117232a41678be30afe07a414f8022859f2184142867f0b9a0a7c05d41e18b9e0782130c111117242f40f341e9923a246448990791221022e045807482db01a49a8867f011e161c2c0858f03360c9c0cc408b8116139c35487510a7a07a4168816c83d301a41de81d7873a056a0b6c08b0a7a14fc27484e7073a0d4c130408b859e01a425787510cfe022c0b685e1073a0b441de815b0a6e150c06a8ec121ae229a045c751059e022c257959503d2075c1ce826180d2056c900835100d2056c1de867f052a0b541308d0b054d098634d858f16aa098216fc67f1a16229a16ac11105aa161c0f341d7867e346a045c243011610940f481d685ab01a42d483bd05ed0b3e3a891570a1e0d448728b6f0add01d61a78074859b0704960412982521532165c7e70faa154c52f93b88097012c55740118096004206fc04b01bd0b260258a6c858f012c55342c380962fea15ec04b15a10ae60258818856f012c96142b5809626aa159c04b0c910abe025901e855b012ca9b42a98096) (ReplayFast.packedGroup 6 0x25ec4b7402180d2376a001c03d042a0204007800300424a4410780c68043085401e8081001e14fc01c892d04e22cac10893c7224e05ec4078105049d000e01080550bc2000a063d3c704d2020202ac20f007a085494893c70102003c0ef839d018e015478540c78d363c6c02ac06312f5008610a803d03be084419c8021191a0cf415d812f01024f1c948820f073a01547528e211e1604cc4bd4055801e1a6c1b08f08804300f410a80810672031c0ef8211007224b401082f90a61008610a803d010200e44968339018e19dc1088897278e089c8ec80a30452449c2ae80550042183c1c64229a12e20bc96b4227810200e449686a90bbe449c2f48553044e1f4c3ea90350ff653cc85c8620844f05ec2b44221825a079a01ec10103aa13a40c48221007a382402b94cd0e0d00f60ea8f3509d2034c274803d03aa0624704869b03cd044e795814b1e4500f679a899d01aa4dcc089803d134d088608081d509d2062411081ab00321bf2110c1d509d2152420f93731435086e786814b1e1d034e1b480a101a60a0400642179dd2052c77042158106010a109c9a3031d08367e684bd1d19058e060816283db01040608466838f020c0e341eb896a18bc34f41e9834a1ce2034c3c500d107861e5806880bf017c03441d7879e01a2031c06300d1073e24e8068838b124403441bd875a01a20dbc4bb0a3505f625d851682df12ec1f340e789b2039a0b6c4db01cd05a626e80e682b30564073415b87c2039a0abc4cd01cd043e28680e68217144407340e182ae039a06fc43f01cd032622080e6818b139407340c189c6039a051c4e101cd000e00180428137484c8d34045808a1e22008c0110571024e35480c480c300642f340458556037a010c0c906e900661a780930042006433f8bd9096602f201dc069041e07747ac80e12175006600c833f1ff5006600c802112ed006600c867f008500661388021008a13b49be85e100320d4c02190e900d20ef41ce803b26fa0d4c87483510ade09c403085e1003218b406a86bd26be0a3426383270c1e0aba022c33f004201842f0834f1166024c113806900320ef4138809b0089027e22b81c10ace46ea04dc1612645024e03080190b5501fe762869b1dbd019e04f806880c3018403385e126fa190c1a990e880cf0084030816f00cd01ee0e7806880c301840108e2280c300846618061067e01fc03d809304e217840108c0f01aa45c4102935f0482032c31e85e501b2042c7db87c31fbd024e602804280ff3ff483e80db21f101ee010875a80c3008440f833f26fa1d6a02ec20f00d20e8c38380e51eb1011e0db8090807700ec31f404582b6023a01dc15b22bd006619f8609003200ec2f0863d0057168c0214019803205a401585e105b200ee060806080570064168816921d20b64030401980d218240108019005601fc053881f08460114073807b0c76168c02388cf00ba00ec1d084111c0d01ee40f80210bc2019e19f875a808b00840538423005618241dc80450c76368c3548f6a808b0084053842300560ee403d881f1146168c2588442804300e4022803900420cfc04d402182da019c01c803b0042039c467855307ae024c05186bd09de12fc3da87d7021d028e01c802101ce233c1eb803b0bca182432680a30fd21f5c6c5806882db00e4a9185e1067e018204dc16d0c0a00841a78baf00ce420c1a8832704ae272c11a82ad0146083c04d831d1ce105b60108aee82ab1044034414785e6149a085c2770426013c0b640f18bc20acc0b88c09194e17ba071d10f00d103362f08a6a8087015c0348063008502fe43780e6807700ec5b140a380762daa04dc03b1125024e01d878c810300ec4ed40618076522202ec03b11b5011e01d8900808b00ec58e40438076287a020c43901cd00ee04080a302be024c04d8047008a1a2c03485ab008207b4909881b0e6a00ec12d85df0086094c0de826b040a3ab4158823f00c201740668243017d03368258eb6817f16c472889631f0646c46c4403b817e0104049809b06721a2c01d85dd0b560d2c07840bf80820ce42f2804520722b0a049c045017e024a064c2d3143502fe17580c9017e1a2c529803a817f032404d85dd017e083c0b882c0817f1a242ae81991902133c13183d5085607b440a87b3008a086c8dc80bf01cd032604d855d0d12066402a8c6500aa094c14740bf92c612fa052cd6500d1026e04d80a3808a010419c8fde8137026c19c80408137042c0228b65008e026c05180bf038a233a051c66b013611f40f68813206a01145ea92d717ad026e04d84e904e2011452995268137057c085804505d2096c2f0809b014611f41ad80a10ec213940739131173a320c61b8c4d0ce2125c34888150f361ecc6b092172076038c27a8147066e1c5a051c10b013607b440990350146519c07384e502ae4aa462d40a3808a2d9204dc10b008a31e489188150f360ba42f08c2b01421d842728b2501ce230c0344081869e0102023ca17008b010402281ed102a1f5402388cf0b6e01a2039cfc100d10116064807305822e240224073808e07b440a87d5040a15c4037c39300d1011e04d804700de11f40f6881700e607841a78b1e80fb2c640cc4073919e01be58780c90bbe0114a9180c90bbe0114051834f05d64a9c4599241028a039c8908bc513e5011e02280c9008e)))) (q (q (ReplayFast.packedGroup 6 0x30407a8367049230048b181b9067e190c13281070426001c0d74107a35a0ee410d802f046903d60218195001e117c734808301ea388c09781e681eb06b4021800f08be030434f8083052a03d40cb89bf003208440838056832f010c007869f01060a5407a845f01820cfc0cb8227029a3fe2113cb5900d5087e0cb821196b2259a0cbc107043d0656046821103f606b2003cda70b36001c0cb81951672047c73542118086023404182490086023473481fb0422019c021808d01061084138820f02ca293c02b4211a8fe547423541ad842604de7f7809f80d2401a046c043013e0cfc108800f09d606b4734923102be020c1ad808d13ce39ac64b81370e3e1c449898e9d01c226fc10fc06b204102360218083011a06b473484eb0422027c918814d1cae3fbc5ec896684230d8c108421b9d2605341144213829a052c7f142118086027c04681ad271a07ce1de81f4813f010c041821e80eb027c03a41af835e05340a58fe0835f3fb40349004811b010c27591d90086086c00781af0d3206b47348453011a15740cc92330b39023665281f3011a178a0add4d9020a28e2046c043001e13ac22981af0d32011c10d8211035a39a4230924324661674133808d04260a14125815a8437010c041821b043f07cc210421b8086003c0d7869908a606b47348273042213ac9188083008e3cf40f980ca8423010c0d7800f08c213ac1b38e0c8197032c50e41f38086020c5ec40cb80ae410c065824329b2288a0d7c043035a4e348218083041201ca0d6c04301062f64021800d0b51065e4d089a909f22ce2035c06b16ce2692035c50100d5065659c8b9909f22e7a0c9c19704d9032e72f814b1cd502d60b981dc813f01a41274077822236c2035c4f31321007e021800f003e23aa02dcf2103c23cb2029c1931ae1007e00f804309d602d200fc01f009210ec1dc804909d6065402b401f8086014c22b801f09d606b400784e700b5014e021845723c6014c34b8d452126027a029c01f0092014c021800f194a0b2418d405380864ef403b804280931194354811708d24fac00f80490622014c9a280cb24d20a32029c04300a60c4400780cd0c72232a029c04306221aa4351821f009f18e49a240498086013c021846927d60124340808f04320efa024c08f00920aa4156404988d2007c9f5865f00d5007e8bb84e7003e014c23483b90091014e021917709ce003c026805322e206bc210863911d506be02191770d52014c026828b22e20a741588463018213ac273801b001e02940d7909315263324a7b8739044e0844806819d029227644e684f303e6498a108d3bf064e0a420d7c05322ee029400d801d09ce13ac0d7809e83b740140f0901c813f010c00786a106360bac275924f013d06be021800f0d061a5c13040a58086013e34e868100f50126021801f00a2013c024808f22e2108431c9093014906b602183a1194a44f4341821106061a820cac65d0cb206540d781db035a0a7a0edc0432126003c0ee893f08b6072e210808e835f010c32c869d008619640ca800f03ba16a405e86a104e21164183893e833f010c00781dd0535065602184e7095e065408b808f008256c48cc8162832b010c2738039095e56c44b981ed02c6466442284c9036d058e02180390a9a533c0e840df9f6201a47de40d38082058a064c0b70a31030e0ca9070813b121c5d887a48067037c0b480c9006502461eb94ef25461932006c5a301061084007869b01060244006809d03ea46b419f8e7b01a6030c27580c11016297404040c383ea46b40fd81cb018609a40c6c45502e602040b140d38106034a04ec00d0122003c34d808308ba114c04e81db233a067c0fd80e704a2233404041759c4204d46dc40d7841e07e40728f0e813b003c22e846101061a6c0068453013a0634704826901a7168c0ce40a7829621646ed409d977e01340ba833f02d20e844df837704b9022e107805d1c1232a41ec821a801b003c04e845308ba024434d85a30d020da48ec808b054200342ef8ca51aa248cc0538c5f049a015a053c65f050e0d2430b409d801e1a6c2d181f5013a117c22a80d30552029c068c2190771029e194818a813b168c007869b013a13ac069818e813b003c34d85a3010607d40fd91ad01821144154830f06521c1c4b3808103621ce2048c00f0d36168c05380ad0156024422f846103ea35048d683b903f649040ad809d01a6062c2f1832b0bb50246007869b01061a0419f91c3012207d48d6829507720e040b1832904c50246007869b067221e4041868108ba114c919808b04d206bc194832b0332158404880d706d22d54068825881af0b4c06b805c84d307e402b408b81160c3413f41afa466114c22e826902ba05a40d782870aba35ea134d23301561ce4128c8cd04a1098e040814d00e9098689e805b83ba016a12ec08104a3052c127cfbf1d1612f47dc410f829a052c7d5402180423762051c0a3021e039a122c0e101cd090e1d18150847f4b042324235833e53da114ce9d204212f480b413b9c8a04ec7e541938326567a0bec1a502f9089e23a8167168508567d780691f7508460e08bd283a306dc2a3415b8396074206fc0df02b605a2106d4b309d60384020816902862b140ad8c3280f301e491a40ef84f64d9a063c32f03624bca040c20d1f89015607794f6807b) (q (ReplayFast.packedGroup 6 0x20407780a304f603cc09e8461026e03ee175829481df064c25980ef01e5027e079809f01f6023c074829a81f703cc040827b01f6197c16640fb810203cc8f680fa813f0204079809f077e0e0c1c080fb8166028a04fc081027a027c07d4193832603cc1d18081032604f409a828f1fde018c01e428f832604d47598193010204f47f7419381e6064c040827b053a03a4047828f01450a767f3808f05374c1c1df40a58b5202920c9c081034a03bc0518193051f0bac1664193803e023c0c9846481df3f9c077808e8327198414a40f1901205b2001c003032500ee001803a8087000c07840398072010a092c003024906ee00181ba838f071c021428d8006186a145c003247d0a26001935c816302c4021428780063cba141c00317790166001805885034b7c02141218006048213fc0031e62010a08ac003022906fe00181be807f000c01f427d8a96010a057c043000602ba13dc003179d01b6036804284ef000c5764273800633c2135cb47008509a60018cc884cb000c5494263874e010a130c0031795097ea0c804284b3000c3e2425180064532127c003262109360018d108497000ca5d40b9800602e2124c0031a3909165c880428487000c485423f9b56010a11bc00313c108d6001891e8453000c48a422780064782112d0550085088e0018bac842b000c6c742138006213a108c0430006229a106c003160907e600194b883e7000ca5941f1a936010a0f7d3a70085079e001927083cb000c7db41dda6a2010a0ecd3bd008507568498042839b1a8c02141b98d3a010a0d8c697008506be3418042834b1a0402141a180062b920cbc00315c106560018358831b000c0ec417b800607720bac00315e105b60018a0882cb000c575414180062bd209fc00305b904f634d804282771a840214135895e010a097c1ef18d103ce0218e0101e604bc0f08df2825f48cc0218e0101e6075c6f5411f8006349c57140b5800602d2089c00309d20444070854901ce073411b41118006213c27481b10a72222c0888147104d04460018906820f007c020823f03d903ee1d18fee81db000ca5f408180ae03ec0fc813b010246b41d182148103010c0768ec701f607e409d922b020e12bc29c81e5010205b2083c00301da3b1c07d81f9027648ac25981dd08aa06340b981e902d103ee001804301da3b1c0d08e09218204b46ee80f9027e3f2c07d84af03ba13aca5340fb81da3b1c25985390a7e039c04091ad20de0852076c141027a46347e58ddd01f603b40fa9149235a3824040815d01df4c1c1dc40478006010c27586810506011c22a80af031d01fe021847f00ce1a6c03f80691d85031e001820d05d102fe00180e1017e03240638b2301dd03a600f81f0817b000c05e805681af000c7fd40cb834a06da05ec0631411029e00186f48147000c18d409d817a010a04bc3bd011b3c340348f0a810713bc279800f818a0912003c6730cea2ce2002c3bf03e9000e002839d0086020c18c8005011a044400784b3000600e402b81391422283c5108007140e027408f8d931c1204bca8e80a28107010c002808d0222003c259800300ae020c6ec8063000d02360218057000a003c25981d509d2023487891d9012e4edc0d880a703ea0e8c70640a7800a0ee490093070e0d025e12f94e0811b010c002800f096613a40ea80570d360c6491880831cae022e0bd8ae6810700141ce40738296376a006c1f70841001e75980058086003c0028319000e1a64229808304ca010c00780050d36022c0398225001a1a64003845d011a07ec19f92488107010c00780050632001c652913d0d36118404680831802079a039c0430116020c039408b8086001418c887900860034003800f000a1a6c34c831908ba1184229808d0106022c1b38c0103f6167402582650332166c79e8dad00ae025c111408b8086001c00780050d36018623081e6801b010c041800d00c201ce045842080c3010c006800f000e001434d86990632114c041822504e63514652913d00c23cf406540618086003c00283190d36001c652913d08c20d9c0f3400d8086003c0039043000a1a6c34c8453011a020c00680a7009601841b3807280c3010c007800708a6001434c800d0d360c6405b8233014e012c0418f3d00c221e406540a78086020c711400d8086001c00780050d360c64230808d010604bc006824903cd0036021800f000e001410790430d360234041800d181601ce10b8165022500360218005041e0c643c4833b0086001418c800f025e001c34d80831e7a01840654005800e0234006939d000a010a006c04300e60016045800d0b520012045c043001e001c22e8270801b010c006938c80e7010c003800f00e61174041842103ee010c007820f000e118404680831cd2378c78980e502ca04d48b68ecc80e7010c039800d01d2022c2d440738086001c9c6904300e5022e0218007001e4b7c8218461011a022c8b180d7014e015a07ac635014103a60218e69001a001c821800f0d061184229808d0106022c60082b90166197c6528c5e8167519402140078086001c006800f0d3607cc0218083011a0924021800f000e1a6c04187ab0841001e021800f1cd2023404180070cfe1a6400280b30182117c43c89bf041e015c0ba941d01d213ccacf400780861a7c041800f011a39a40ca86a908a2) (ReplayFast.packedGroup 6 0x2002c001011e04f40d64003882a05d2000c005069e0014022802d04be0004001801103ea18cc1364011810a00b2001c00500020a040d780128003004462b8001069a0012000c021005a001412f80a50b520004080942f002e00c40028263008a0e740fa807f2472000a018c00504c60a24ab080e2802f01140028263041e4afc00b825b03ea48e4383803d00e90086002825f012e16a2009c2eb0559004600080a5005a0014177826304be16a4653906f002200d45aa82a90542089c0fa4011800a098c022906f194e097c2d4801b005e009c08081af0456160c2c7801103ea023407c9239044e00c4001c70700790006016800504c6029404c81bb0002049c002802d04c6029404c81bb00024c1c1dc8045005a029404c81bb00020e8c0fa808d000600ec0184001800a097c2d48263004200146dc825f002608e413280010b1e55840398080813302940318098814b00b450b800504c6283c0788a1109d210b40228a2d08fe03b415b93d5119d026609f8098812f163c2c080b3006b0b1c002402d805a0a0401a40938342098411489ee80ff00c40464075800a0bd471f8dd91ada4984761403b80d208f47c34031847a3e12016c005012600c40168045096611740fb825e805b01141de84b3005a3824402815d00ea00ec09694fb0d8100ee7118030805b00b400281af05d60a5a016c02d0126001412f80310c6601141de84b30cba10ec02082c7137e08bc091803b137500b6002809304be00c402284b3035e00b41768c5f03fa11440fb403b9c12033c03a4031800a011425981af0076025c016803105da0efc62f81f508a60ae201dc0450966001404981af016e0a1c06483bd03ea0e8c22980a51c120af403f85dd0c0e348c01d40a5808a07d41d180ba812f00140d7822f106e0014049822f012e0b1c02284b3035e3824052802f01ee0b0c1df85dd254e490401d40a59c1245240ae83bd03ea360c12e4097800a06bc00d82eb18bd024e00285a904bd01fe040810f1346061c0738bbf04b901768009011097a3a62002c879000900de0628270804703342974005800a0a040118035884206740404005806e008c01a800501da057c022825b0ec209c41ce8eb300ba48ac0c294370ef635b202ece3f01fe3762002c023006a01743078f57000a006401180dc80bb008c01b803500fe01145aa8a290c72024c4d18271042a0ef412c805c8127008c03f80010472025a03fc2330462330c01891e3000900d62108081006a01fc049810d29b2078c6164093943a30e410e8b8e80ff055408280eb143900de0498045006e008c0bd80a518a20864230880704620efc03f8097000208e412140a5804605ec05d4093806e008c0bd8281014a024c056870681270a0404940ad808a05ec10c8461100e0ee40fa807f268a2d5412140a58502008c01b80a5008a3144230845f045a02b40fd842903e90296140802302f61c1c0494099841e039408a8f00812710844b38080806f008c25980448043183c1ce83b90041008e02b8045026a00dc01c802304260a2a01bc037010b011409a839c806f00e41118037010a02040fa80930132011409a83b9077a07ac307858f1d4e2d5204cc4e900724edc0988189035606da042c171006e011409a8039106a0214109811b2a121fac9858b54810b00e4022854302e213a40c4818f029e03540ca8085084a0aac8fb86331451024e0228135260e024c1d18044806f00e4510804500ae04d40888213006e020408993b721ee051c04c941d0a02284204cc045026a4c1c5a480938772043a01bc03902e2084c02281350222015c51085430006046c72480930e0e054c070817906564c5c280803713fd011604c80a5039a037c09d865901fa083c02280ec81bf18e409f40a581fa03d204cc0fd014a02041de8099039a037c31c85e10c5a03bc76e81b504e1037e07e85a90399026604c80de8253105458f4045808a2d52086c15b08420202077c0ef01fb069409d40f5814a0202077c0a5010204ec0d7822501bb330c7118194819b3e6451692b706ba4eaa052c0a50296410c0b38fbc814b059c0a68fb0813307840eb8faa805303f4076401d81de02ac018802d003a064c1df80cd003e02640148143020e0e84a7b81630412023a014c09904ae0074014802d1ffe02940cd803103260efc07785dd23f203d4316808f177e037204cc19b032616a4066801f0062064c1df80ef015600b400e801902522f6413883e50a32084c06981af00b604ec086809881eb00b4014801d1ffe095c2ea40cd8062064c1df80f51af2023c06a80a5003a066c39580cd0c6618b407781290032084c0d7813b060a080c3f88275033d03d60cd81930b5102960188193077e036c0478d790336007c07a819301b602920cdc1b904f6073202dc20f003201ac072805a8253107c094808e832706940e58137006200741d08029005a20fc88281990772084c0ea947b011e55540c980db01aa066a0e5c031003a0e840ea80391a02072a0cdcead041d064e05685890406185a09bc1a5037103be01883b901dd03ce0ed81670296402a077c0d923c6023a04fc4f10a022d6a043c0f3010209ec04f80ef014604dc0dc819308b6021c1758290810f0204079809f01de028c13d813703260b34043865f060207ba0c9c08104f606e400f808f08ca161c2c7819a826f))) (q (ReplayFast.packedGroup 6 0x3400781a5047e0162014c00d001e06940dc845f003e118411f81fb000a1084050800f034a006c00682710c561774adc8200803f007427580290312042400f402982a6007e00f82eb0021007e007800d034a06e411f81f309d6007400d807d08c24704133400f801e00340e3400f877a007c007801d001a00a40028461002a26fc013806b00ba2d62014c02b0841007e007801b001a007c0ee917708ce01ec4df802904124cea015cbd9077a01a45ec8019001e0074006801f02c2017a014c01f01d2003c00d800d08ca51c4016400f8052034c00780c1005600c6018821907ca0a4c2104031803611aca51829304f900ae01480d325960574007801d001a001410b807b08c23824049828d16b206f4803802b0032259a015c00d00f600a406992cb003a085c007823502ba3824002846116b2009c11b80c1122e259c19a8271037d00a60148159002a1462014d5430182006c0b492cb003a003400c834f03ba43ec75d80612351003e060801d0036490400780c701c202fc0c58351021601e200ec01b002e00742758029026a08241de800508c200ac00780e1041900ae0068067003a00a409a8209002e0ef400681e9004e13ac002846104a22f6401e806b013e04bc0828150805300742758017003600aa00ec01700360074014802b88ca119c821802a805304d40bd401d89ce05ea00dc00d0cb219840f8823f0036005c0bd82ad0412001200dc00d0cb206e4228823f008207c400a801b03f6017a00dc041001a196411f8015137e06e4228845517b20824128821e802b019c006c04700220d3c0198029001a005c06c801b03da00c40e98bd903b100360238033005202ac008834f003e003400a94fb238600740028465041210f4021401d802200cc014800d008e007403a82eb009a116c02881c116ee021a006c047006600a40558011069e007c02681ed08ce07440db865d053e24fc035800c80670044175804d052900a6008834f008e007c01992410052013c029800508ca082431980410092151a029c01105d60134166404f80220bac023801f009a11b40c781c122a900a601992410022011c00f80170026081c2d4827103ee00a2019c28b00220114041803312e60012019c0850066020c008834f0a32021c21e845b0087454421080110086013c023801f04e2016c31680530026067a043c047003e25aa019c011069e011c00f824903a20464020803302d102161a68010810700441a68047003e119c21e81ed00220d3c096818d127e074403589bf001b00340794075a426004200ac039008e007c0558e79036e010408b802b002a25cc06a924101c24d9a034c27101ad019e1a7827e80cb011c2308b5880bf26fc0338093013e40440348ff88093007c0b189be80670304020804700661192021c0c10082011c23280d300670de40834027a042052c808401b802e03a40158004802b139c09a854c8013070c1af92968003000403a804d008e0272000c05700c603b42f285730bf217ac2fb8075039200540418043037a177c1de806300be440c765825b0be6000431f82d7013500060e280470d5a18e400082c500121d140c8811d0a064424032900b048e38240968805036e3dec013801b0a6617440194043966e17940e491030bca01d40e480150bbe010c12985d68087197c32e8083008e1ab41ea8049254e0d2c1a68271028a055c021801f1ade42545904049871201bc51680491829020e2ef80470d5a0bac953834b069a09c41298085028a010c00f85d7130a1fc41ea8157132628b484a401581060052042c5df05d64a9c12980a1028a175c89081568107179403a81c91d96177c02391030696094c04080450416460c134893e8103177c129812480eb17cc4678011002602042f2857300ea177431e863b01b6004404181af03720a9412780850bba09b431d408589661d84121856c8107018c00ac6ad002902062f586ad002a01fe0318a1c80eb177496583bf0706174a039c34f002100f601e8c22800302c4000407182560002032c26b0001017685e8000809b06c40004047827a0002022c307000100ee0d78010806305ec06582448057116c00f801728e227a40b981690056019487e81a7005a18cc2d4402d84aa078402e402b8002005c03d81b108b64b041be819905d6027200bc0010056005c96091ed04de028a00bc001006200ac8f18d51027a005c00f8467005a37ba015c001006204f400b801f00761194173808e8043000417a80a2802f005c01d816700e2021a00bc001011600c409e803b073a023c2c7802b002e3d4c022802104763e4a022c03100560a24753403b806200ac8cc4031826e1f440238001008a083c01d8287268200c2023c001060a0042022c001026e00ec0bd828708fe06940d980a3069e0bac0228101030202d404382b704e2028419782730c2e0c1412082790b323cf432e854f1442287451d85e90b761fb450a87cd010614a2022c001007605ec05182eb069e07cc14380450d5213ac062817702fa4a9c0d1816f0c1e481410d4045826e00ec2598137007605ec0fc804505060284023832b050901160bf8121030607e201ec4f317d100ee0d2803b01f6084201dc1c7073a001201ac14505b60382018cf3d01d900b602680ae80430e7450e8eb31fd5005e2c391990009000e001819680270c1400040118146) (q (ReplayFast.packedGroup 5 0x645108a17145a00dc279909b02aa2832000ca1d0002288450b8005141e214400280390292283c7cc800500720524507816d256e1f1ca6c802280030014001800713f6283c0b68a1d008e285c0048017145a002c000835d073a3b5a005c0050351002650c8005141e21443ac4001800a283c0008623204e2832003c33102d900060008a190bca17a45c3400380ae0084002800700e6002c0a4800316ea2cb424c8b3d172e04cc9704003800a01cc005814900062cc40a08a2109320afc09480088007002c0068149000607fc0d08009057e2842001c005082a000c5878b0d03864b8a006c011035e003a005c00b00c603b2005c00d0016018c508400d80e6018c510400b800a001c080800b1596003408f400b800e040c00588cf056a02e2005c675000e040400592d70d622b648e2800d802e01c2005c487105620bc3cd86cf0186283458d87e5032d001e00d8015001a01fc039801100760bac009800b000e0ab44678a050c26404c0a587f68027001400882eb0036005403f800d0292004c9538081040a007408f910d093209dc01a81e6803b285c5ae89e502c9004e0028149003600545028013141e0a8c5084013800a005400d8a050292004c59482a31671004e03f88cf00e60054309801b140a0044009950f04763d9200dc07316ca001400a807316da2cc40e78dc3163d00560318005141e004450b8a2d008a001400b80711fce395a007c47f03710036125813f00c600144fd8a0f142e00fc5168f971fce375a005c2eb01024a9c15b8ca7069a55ba002c00f000a0ee400d826f0021001600a800b04ca005400f800d001e06940dc823f003a006c00c806d1c46001410b845d2946024c04480d3013e009a005c0250052003c03680150156007c00681a5047e007400d8e23012a001410b91e3009606fc7f2800a80530054055800d001e069411f85e1181d009600a800d001e069411f801d269200ac10b401580360054012846b001a00746528220804b003c0068025034a06e422e8005235a030400f823f077200bc39c94f704350096007800d034a08fc01681b90052006403680a90d52146401280d3081e007c23f801b00620ea41dc826f1b0a18f42f2803d006609345c982e11c9e316423d8c76807b007c0534033803e01bc04881e48063003c00681a5047e00b40dc8029003201b40b08519004a034c00f801d00bd00b6006800f034a00540dc801d003611ac652812d00ca015a014c00d001e069411f8420802b007c006800f034a06e411f845f08c200a401680050066015400a85190062034a019c00d001e06940dc8461005a001411f8e22805b007c068402b803e) (ReplayFast.packedGroup 2 0xa04e40d480570272000450b8003053203c2001c0050272000c02380bd0292070c005800702f6077c03b400182720002001c0030272002450880f1000a04e45078a1702d60a62005c13901d9002609c80ed0272000c0788007800a04e450781491f32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37594 : (runProg 6 (evenMask 217) (s37594,get4 s37594 0) p37594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h95 h100 h102 h103 h107 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7821 u52 52),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z5692 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R Z7165 u52 52),Z2851,Z2851⟩⟩,⟨⟨Z247,(R (R Z4191 u26 26) u90 90),Z247,Z247⟩,⟨Z1118,Z5221,Z1118,Z1118⟩,⟨Z2243,Z5851,Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z7316,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨Z1369,(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),Z1369,Z1369⟩,⟨Z2413,Z6686,Z2413,Z2413⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z691,(R (R (R Z4853 u76 76) u102 102) u114 114),Z691,Z691⟩,⟨(R u65 Z1700 65),(R Z5446 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2642,(R Z7020 u52 52),Z2642,Z2642⟩,⟨Z3668,Z7684,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7846 u52 52),(R u65 Z25 65)⟩,⟨(R Z938 u3 3),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5716 u102 102),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7205 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4295 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5264 u102 102),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2259,Z6150,Z2259,Z2259⟩,⟨(R Z3120 u128 128),Z7398,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z506,(R (R Z4751 u76 76) u84 84),Z506,Z506⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5373 u26 26) u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2461,(R Z6899 u52 52),Z2461,Z2461⟩,⟨Z3471,Z7549,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z4884 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5504,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2665,(R Z7058 u28 28),Z2665,Z2665⟩,⟨Z3713,Z7723,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5151 u84 84) u114 114),Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z5757 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2929 u128 128),(R Z7250 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4422 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1201,(R Z5300 u114 114),Z1201,Z1201⟩,⟨(R (R Z2318 u46 46) u61 61),Z6418,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,Z7440,Z3318,Z3318⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 Z1584 95),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2495,Z6928,Z2495,Z2495⟩,⟨Z3530,(R Z7590 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z776,(R Z4931 u114 114),Z776,Z776⟩,⟨Z1819,Z5613,Z1819,Z1819⟩,⟨(R Z2745 u61 61),Z7099,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3756,(R (R Z7752 u28 28) u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4042 u76 76),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1079,(R (R Z5195 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2177,(R (R Z5806 u107 107) u114 114),Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4572,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1232,Z1232⟩,⟨(R u126 Z2377 126),(R Z6558 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z7472 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4833 u76 76),Z653,Z653⟩,⟨(R u95 Z1637 95),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u121 Z2548 121),(R Z6980 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7625 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R Z809 u76 76),(R Z4982 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1914,(R (R Z5659 u100 100) u102 102),Z1914,Z1914⟩,⟨(R u126 Z2813 126),(R Z7134 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3787,Z7800,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,Z7826,(R u1 Z12 1)⟩,⟨Z877,(R (R (R Z5075 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨(R u7 Z1995 7),(R Z5699 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2856,(R Z7170 u52 52),Z2856,Z2856⟩⟩,⟨⟨Z270,(R (R Z4263 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1126 u94 94),Z5240,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2247,Z6042,Z2247,Z2247⟩,⟨(R u121 Z3059 121),(R Z7354 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z4727,Z473,Z473⟩,⟨Z1375,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1375,Z1375⟩,⟨Z2427,Z6886,Z2427,Z2427⟩,⟨Z3428,(R Z7520 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4862 u76 76) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,(R Z5451 u100 100),Z1712,Z1712⟩,⟨Z2646,(R Z7034 u52 52),Z2646,Z2646⟩,⟨Z3674,(R Z7692 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z5120 u84 84),Z958,Z958⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5724 u102 102) u107 107),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2905,(R Z7213 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4303 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5268 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2264,(R Z6254 u28 28),Z2264,Z2264⟩,⟨(R u126 Z3207 126),Z7407,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5377 u26 26) u90 90),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6906,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3498,Z7557,Z3498,Z3498⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4897 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1765,(R Z5591 u100 100),Z1765,Z1765⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z7072 u28 28),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3722,Z7729,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R (R Z5163 u84 84) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5772,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),(R Z7254 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4499 u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1207,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1207,Z1207⟩,⟨Z2323,(R Z6442 u52 52),Z2323,Z2323⟩,⟨Z3323,(R Z7449 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z621,(R (R (R Z4789 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨(R u95 Z1589 95),(R (R Z5393 u26 26) u90 90),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2504 u128 128),Z6940,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z783,(R (R (R Z4941 u26 26) u90 90) u102 102),Z783,Z783⟩,⟨(R u4 Z1825 4),(R Z5621 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2755,Z7107,Z2755,Z2755⟩,⟨Z3760,(R (R Z7757 u28 28) u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4060 u26 26) u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u30 Z1087 30),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2186,(R Z5815 u107 107),Z2186,Z2186⟩,⟨Z3018,Z7284,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4595 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5345 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u126 Z2390 126),Z6606,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R Z7481 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z663,(R (R Z4839 u76 76) u100 100),Z663,Z663⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5409 u26 26) u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6989,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7636,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z5007 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u103 103),(R Z5665 u100 100),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2827,Z7146,Z2827,Z2827⟩,⟨Z3805,(R Z7806 u52 52),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7830 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2041,(R Z5704 u100 100),Z2041,Z2041⟩,⟨Z2866,(R Z7192 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4271 u26 26) u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5251 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2251,Z6074,Z2251,Z2251⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7360 u28 28) u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4740 u76 76) u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1384 95),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2443,Z6890,Z2443,Z2443⟩,⟨Z3443,(R Z7527 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z705,(R (R Z4869 u76 76) u107 107),Z705,Z705⟩,⟨Z1723,Z5469,Z1723,Z1723⟩,⟨Z2651,(R Z7043 u28 28),Z2651,Z2651⟩,⟨Z3690,Z7707,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z5128 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5735 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,Z7223,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4311 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5279 u107 107) u114 114),Z1182,Z1182⟩,⟨(R (R Z2289 u100 100) u107 107),Z6322,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7415,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4766 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5381 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2481,Z6912,Z2481,Z2481⟩,⟨Z3505,(R Z7564 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4908 u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1788 u3 3),(R Z5597 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2719,Z7078,Z2719,Z2719⟩,⟨Z3733,(R Z7744 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4010 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,(R Z5174 u84 84),Z1056,Z1056⟩,⟨Z2163,(R (R Z5790 u107 107) u114 114),Z2163,Z2163⟩,⟨(R u121 Z2951 121),Z7267,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4523 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R (R Z5320 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2334,(R Z6486 u52 52),Z2334,Z2334⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩,⟨⟨Z629,(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),Z629,Z629⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R (R Z5397 u26 26) u90 90) u114 114),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R u57 Z2509 57),(R Z6957 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3577,Z7607,Z3577,Z3577⟩⟩,⟨⟨Z798,(R (R Z4945 u26 26) u90 90),Z798,Z798⟩,⟨(R u4 Z1836 4),Z5636,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2764,Z7120,Z2764,Z2764⟩,⟨Z3764,(R Z7762 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4130 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z5203 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2196,(R Z5827 u114 114),Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z7289,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4623,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5349 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2402,Z6626,Z2402,Z2402⟩,⟨Z3384,(R Z7488 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4844 u76 76) u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5414 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6995 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z7648 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R Z5028 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R (R Z5673 u100 100) u107 107),Z1937,Z1937⟩,⟨Z2834,(R Z7150 u52 52),Z2834,Z2834⟩,⟨Z3821,Z7811,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7837,(R u65 Z20 65)⟩,⟨Z919,(R (R (R Z5083 u26 26) u84 84) u90 90),Z919,Z919⟩,⟨Z2052,(R Z5712 u102 102),Z2052,Z2052⟩,⟨(R Z2876 u103 103),(R Z7200 u52 52),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5258 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R Z6094 u52 52),Z2255,Z2255⟩,⟨Z3107,(R Z7381 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z493,(R (R Z4745 u76 76) u114 114),Z493,Z493⟩,⟨Z1427,(R (R (R Z5369 u26 26) u90 90) u102 102),Z1427,Z1427⟩,⟨(R (R Z2452 u103 103) u107 107),Z6895,(R (R Z2452 u103 103) u107 107),(R (R Z2452 u103 103) u107 107)⟩,⟨Z3449,Z7542,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4875 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5489,Z1734,Z1734⟩,⟨Z2661,Z7048,Z2661,Z2661⟩,⟨Z3707,Z7713,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3931 u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5141 u84 84) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2115 121),(R Z5744 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2923,Z7240,Z2923,Z2923⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4334 u107 107),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1193,(R Z5292 u114 114),Z1193,Z1193⟩,⟨(R (R Z2294 u76 76) u100 100),Z6382,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u95 Z3256 95),(R Z7421 u52 52),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z553,(R (R Z4773 u76 76) u102 102),Z553,Z553⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨Z2487,Z6924,Z2487,Z2487⟩,⟨Z3519,Z7581,Z3519,Z3519⟩⟩,⟨⟨Z768,Z4924,Z768,Z768⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5605 u102 102),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7085 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3739,(R Z7748 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4026 u76 76) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z5187 u84 84),Z1072,Z1072⟩,⟨Z2169,(R (R Z5796 u107 107) u114 114),Z2169,Z2169⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4543 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1228,(R (R Z5324 u26 26) u90 90),Z1228,Z1228⟩,⟨(R Z2344 u125 125),(R Z6542 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,Z7465,Z3352,Z3352⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 Z1604 95),(R (R Z5401 u26 26) u90 90),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u57 Z2522 57),(R Z6972 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,Z7614,Z3618,Z3618⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4949 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1883,(R Z5642 u114 114),Z1883,Z1883⟩,⟨(R Z2770 u125 125),(R Z7129 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3780,(R (R Z7768 u28 28) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R (R Z5207 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2209,(R Z5842 u114 114),Z2209,Z2209⟩,⟨(R u57 Z3032 57),Z7299,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4659,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1361,Z1361⟩,⟨Z2407,(R Z6646 u52 52),Z2407,Z2407⟩,⟨Z3390,(R Z7499 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z4848 u76 76) u100 100),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5431 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z7009,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3658,Z7668,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),Z5053,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5679 u100 100) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2843,(R Z7156 u52 52),Z2843,Z2843⟩,⟨Z3826,(R Z7815 u52 52),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,Z7823,(R u1 Z5 1)⟩,⟨Z859,(R Z5068 u84 84),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R Z5696 u100 100) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,Z7166,Z2852,Z2852⟩⟩,⟨⟨Z267,Z4215,Z267,Z267⟩,⟨Z1121,(R Z5236 u102 102),Z1121,Z1121⟩,⟨Z2244,(R Z5859 u114 114),Z2244,Z2244⟩,⟨(R u121 Z3048 121),(R Z7322 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z453,Z4671,Z453,Z453⟩,⟨Z1370,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1370,Z1370⟩,⟨Z2420,(R Z6694 u52 52),Z2420,Z2420⟩,⟨Z3424,Z7514,Z3424,Z3424⟩⟩,⟨⟨Z693,(R (R Z4856 u76 76) u102 102),Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z5447 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2643,Z7023,Z2643,Z2643⟩,⟨Z3670,(R Z7685 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7848 u52 52),(R u65 Z26 65)⟩,⟨(R Z940 u3 3),(R Z5095 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z5718 u102 102) u107 107),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7207,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4298 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5265 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2260,(R Z6194 u28 28),Z2260,Z2260⟩,⟨(R Z3123 u128 128),Z7400,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5374 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3472,(R Z7550 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4886 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5505,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2697,Z7060,Z2697,Z2697⟩,⟨Z3716,Z7724,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3982 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R (R Z5158 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2131 u107 107),(R Z5759 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z2930 u128 128),(R Z7251 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4470 u100 100) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,(R Z5302 u114 114),Z1203,Z1203⟩,⟨(R (R Z2319 u46 46) u61 61),Z6422,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,(R Z7445 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4786 u26 26) u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u95 Z1585 95),(R (R Z5390 u26 26) u90 90),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2498,(R Z6936 u28 28),Z2498,Z2498⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z777,(R (R Z4937 u26 26) u90 90),Z777,Z777⟩,⟨Z1820,Z5615,Z1820,Z1820⟩,⟨Z2746,Z7100,Z2746,Z2746⟩,⟨Z3757,(R Z7753 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4046 u76 76),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u30 Z1081 30),(R (R (R Z5196 u26 26) u90 90) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2180,(R Z5810 u107 107),Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u125 125),Z7279,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4575,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u84 84),(R (R Z5342 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2380 126),(R (R Z6562 u28 28) u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z7475,Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z4835 u76 76),Z654,Z654⟩,⟨(R u95 Z1638 95),(R (R (R Z5406 u26 26) u90 90) u114 114),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2550 121),(R Z6982 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,Z7629,Z3633,Z3633⟩⟩,⟨⟨(R Z810 u76 76),Z4986,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5661 u100 100) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z7135 u28 28) u52 52),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3789,(R Z7801 u52 52),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z7827,(R u1 Z13 1)⟩,⟨(R Z885 u26 26),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1996 7),(R Z5701 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2860,Z7184,Z2860,Z2860⟩⟩,⟨⟨Z287,(R (R (R Z4266 u26 26) u90 90) u100 100),Z287,Z287⟩,⟨(R Z1127 u94 94),(R (R Z5247 u100 100) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨Z3071,(R Z7355 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4733 u76 76) u84 84),Z484,Z484⟩,⟨Z1376,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1376,Z1376⟩,⟨Z2430,Z6887,Z2430,Z2430⟩,⟨Z3430,(R Z7523 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u94 94),(R Z4864 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1713,(R Z5453 u100 100),Z1713,Z1713⟩,⟨Z2647,Z7038,Z2647,Z2647⟩,⟨Z3675,(R Z7693 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5121 u84 84) u114 114),Z961,Z961⟩,⟨Z2083,(R (R Z5732 u102 102) u114 114),Z2083,Z2083⟩,⟨Z2907,Z7216,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4306 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5271 u114 114),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2266,Z6294,Z2266,Z2266⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7409 u52 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R (R Z5378 u26 26) u90 90),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6909,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3500,(R Z7559 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z746 71),(R Z4899 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1770,(R Z5593 u100 100),Z1770,Z1770⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7074,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3724,(R Z7741 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3998 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1051 93),(R (R Z5166 u84 84) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5777 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4500 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1208,(R (R Z5317 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2325,(R Z6454 u28 28),Z2325,Z2325⟩,⟨Z3326,(R Z7450 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z5394 u26 26) u90 90),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R Z2505 u128 128),Z6941,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3560,(R (R Z7595 u28 28) u52 52),Z3560,Z3560⟩⟩,⟨⟨Z787,(R (R Z4942 u26 26) u90 90),Z787,Z787⟩,⟨(R u4 Z1827 4),(R Z5622 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2757,(R Z7108 u28 28),Z2757,Z2757⟩,⟨Z3761,(R Z7759 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4083,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1088,(R (R Z5200 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2187,(R Z5817 u114 114),Z2187,Z2187⟩,⟨(R u57 Z3019 57),(R Z7285 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4602 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2393 126),Z6610,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z7483,Z3378,Z3378⟩⟩,⟨⟨(R u30 Z664 30),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1659,(R (R Z5410 u26 26) u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6990 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R Z5011 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5670 u100 100),Z1925,Z1925⟩,⟨Z2830,Z7147,Z2830,Z2830⟩,⟨Z3806,Z7808,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7832 u52 52),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2042,(R Z5706 u100 100),Z2042,Z2042⟩,⟨(R Z2872 u103 103),Z7195,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4272 u26 26) u90 90) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5252 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7375 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4741 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1385 95),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z6891 u28 28),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3445,(R (R Z7529 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R (R Z5475 u107 107) u114 114),Z1724,Z1724⟩,⟨Z2656,Z7045,Z2656,Z2656⟩,⟨Z3691,Z7708,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R (R Z5130 u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u57 Z2097 57),(R Z5737 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2916,Z7227,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z327 71),(R Z4322 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1183,(R Z5281 u107 107),Z1183,Z1183⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6362 u28 28),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7416,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R (R Z4768 u26 26) u76 76) u90 90),Z547,Z547⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2482,Z6913,Z2482,Z2482⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z758,(R (R Z4909 u84 84) u100 100),Z758,Z758⟩,⟨(R Z1789 u3 3),(R (R Z5599 u102 102) u107 107),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2731,(R Z7080 u52 52),Z2731,Z2731⟩,⟨Z3735,(R Z7745 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4014 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1058 93),(R Z5177 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2164,(R Z5791 u107 107),Z2164,Z2164⟩,⟨(R u121 Z2952 121),Z7268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4527 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R (R Z5321 u26 26) u90 90) u114 114),Z1222,Z1222⟩,⟨Z2336,Z6502,Z2336,Z2336⟩,⟨Z3339,Z7462,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R Z5398 u26 26) u90 90),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R u57 Z2512 57),(R Z6961 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z7608,Z3579,Z3579⟩⟩,⟨⟨Z799,(R (R (R Z4946 u26 26) u90 90) u114 114),Z799,Z799⟩,⟨(R Z1839 u52 52),Z5637,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2766 u125 125),Z7121,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3775,(R Z7763 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4142 u84 84) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5204 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2198,Z5831,Z2198,Z2198⟩,⟨(R u57 Z3029 57),(R Z7290 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4635,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5350 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2404,Z6634,Z2404,Z2404⟩,⟨Z3385,(R Z7491 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z679,(R (R Z4845 u76 76) u100 100),Z679,Z679⟩,⟨(R u1 Z1675 1),(R (R Z5415 u26 26) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,⟨Z3651,(R (R Z7650 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),Z5035,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5674 u100 100) u107 107) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2836,Z7153,Z2836,Z2836⟩,⟨Z3823,Z7812,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7838 u52 52),(R u65 Z21 65)⟩,⟨Z924,(R (R (R Z5084 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨Z2053,(R Z5713 u102 102),Z2053,Z2053⟩,⟨(R Z2877 u103 103),Z7202,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4283 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,(R Z6130 u28 28),Z2256,Z2256⟩,⟨Z3117,Z7388,Z3117,Z3117⟩⟩,⟨⟨Z499,(R Z4746 u76 76),Z499,Z499⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5370 u26 26) u90 90) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6896,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3454,(R Z7544 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),(R Z4876 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,Z5491,Z1735,Z1735⟩,⟨Z2662,Z7049,Z2662,Z2662⟩,⟨Z3708,Z7714,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3939 u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5144 u84 84) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2117 121),(R Z5749 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2925 u128 128),Z7241,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨Z1195,Z5293,Z1195,Z1195⟩,⟨Z2295,Z6386,Z2295,Z2295⟩,⟨(R u95 Z3257 95),Z7427,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4775 u76 76) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨Z2489,Z6925,Z2489,Z2489⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨Z770,(R Z4926 u102 102),Z770,Z770⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5607 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7090,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3752,(R Z7749 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4030 u76 76),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R Z5189 u84 84),Z1076,Z1076⟩,⟨Z2171,(R Z5797 u107 107),Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z7274,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4548 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R (R Z5325 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),(R Z6546 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,(R Z7466 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1606,(R (R Z5402 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z6975,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,(R Z7616 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4950 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1893,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1893,Z1893⟩,⟨(R Z2771 u125 125),(R Z7130 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3782,Z7797,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z5210 u100 100),Z1112,Z1112⟩,⟨Z2210,Z5844,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z7300,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4663,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2408,Z6654,Z2408,Z2408⟩,⟨Z3412,(R Z7502 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z685,(R (R Z4849 u76 76) u102 102),Z685,Z685⟩,⟨(R u65 Z1694 65),(R Z5434 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z7014 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3661,Z7669,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R Z5680 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z7158,Z2848,Z2848⟩,⟨Z3827,Z7818,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,Z7824,(R u1 Z6 1)⟩,⟨Z864,(R Z5070 u84 84),Z864,Z864⟩,⟨(R u7 Z1992 7),(R (R Z5697 u100 100) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2853,(R Z7168 u52 52),Z2853,Z2853⟩⟩,⟨⟨Z268,(R (R Z4255 u26 26) u90 90),Z268,Z268⟩,⟨(R Z1123 u94 94),(R Z5238 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,⟨(R u121 Z3055 121),Z7338,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4683 u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u95 Z1372 95),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2423,Z6884,Z2423,Z2423⟩,⟨Z3425,Z7515,Z3425,Z3425⟩⟩,⟨⟨Z696,(R (R Z4859 u76 76) u107 107),Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z5449 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,Z7027,Z2644,Z2644⟩,⟨Z3671,(R Z7689 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7849 u52 52),(R u65 Z27 65)⟩,⟨(R Z942 u3 3),(R Z5097 u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z5721 u102 102) u107 107),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7211,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4299 u26 26) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1167 71),(R Z5266 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨(R u126 Z3204 126),(R Z7401 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4753 u76 76) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5375 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z6903,Z2472,Z2472⟩,⟨Z3475,Z7553,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),(R Z4888 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5587 u100 100) u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7063,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3718,(R Z7725 u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5160 u84 84) u107 107),Z1046,Z1046⟩,⟨Z2136,Z5766,Z2136,Z2136⟩,⟨(R u57 Z2939 57),(R Z7252 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1205,(R (R Z5314 u26 26) u90 90),Z1205,Z1205⟩,⟨(R (R Z2320 u46 46) u61 61),Z6430,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R Z7446 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z599,Z599⟩,⟨(R u95 Z1586 95),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R Z2501 u128 128),Z6938,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3546,(R Z7592 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z779,(R (R Z4939 u26 26) u90 90),Z779,Z779⟩,⟨(R u4 Z1822 4),Z5616,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2748,Z7102,Z2748,Z2748⟩,⟨Z3758,(R Z7754 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4058 u26 26) u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1082,(R (R (R Z5197 u26 26) u90 90) u102 102),Z1082,Z1082⟩,⟨Z2183,(R Z5812 u107 107),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7280,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4576,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1234 u84 84),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2384 126),(R Z6566 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z7476,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4837 u76 76),Z657,Z657⟩,⟨(R u95 Z1640 95),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2551 121),Z6984,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3635,(R Z7632 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z811,Z4990,Z811,Z811⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5662 u100 100) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2825,(R Z7136 u28 28),Z2825,Z2825⟩,⟨Z3801,Z7802,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R Z7828 u52 52),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z5702 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2862,Z7188,Z2862,Z2862⟩⟩,⟨⟨Z290,(R (R (R Z4267 u26 26) u90 90) u100 100),Z290,Z290⟩,⟨(R Z1128 u94 94),(R (R Z5249 u100 100) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2249,(R Z6062 u28 28),Z2249,Z2249⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7357 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4734 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1378 95),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2431,Z6888,Z2431,Z2431⟩,⟨Z3439,(R Z7524 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z703 u94 94),(R Z4866 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1714,(R Z5457 u102 102),Z1714,Z1714⟩,⟨Z2648,Z7040,Z2648,Z2648⟩,⟨Z3677,(R (R Z7695 u28 28) u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z5123 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5733 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2910,(R Z7217 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4307 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5273,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2267,(R Z6310 u28 28),Z2267,Z2267⟩,⟨Z3211,Z7412,Z3211,Z3211⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4761 u76 76) u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1490 93),(R (R Z5379 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2479 u64 64),Z6910,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3501,Z7561,Z3501,Z3501⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4900 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1773,(R Z5594 u100 100),Z1773,Z1773⟩,⟨(R (R Z2717 u84 84) u100 100),Z7075,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3725,(R Z7742 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4002 u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1053,(R Z5171 u84 84),Z1053,Z1053⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5778 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7265,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4502 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1210,Z1210⟩,⟨Z2330,Z6462,Z2330,Z2330⟩,⟨Z3328,(R (R Z7451 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4791 u26 26) u76 76) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R (R Z5395 u26 26) u90 90),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R Z2506 u128 128),Z6942,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z788,(R (R (R Z4943 u26 26) u90 90) u107 107),Z788,Z788⟩,⟨(R u4 Z1831 4),(R Z5632 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2758,Z7114,Z2758,Z2758⟩,⟨Z3762,(R Z7760 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u30 Z1090 30),(R (R Z5201 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2188,Z5818,Z2188,Z2188⟩,⟨(R u57 Z3020 57),Z7287,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4607 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5347 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2396 u102 102),Z6614,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3380,Z7485,Z3380,Z3380⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4842 u76 76) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u1 Z1663 1),(R (R Z5411 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6993 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3645,(R Z7641 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),Z5019,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,(R Z5671 u100 100),Z1928,Z1928⟩,⟨Z2832,Z7148,Z2832,Z2832⟩,⟨Z3808,Z7809,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3859,Z7834,(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2044,(R (R Z5708 u102 102) u107 107),Z2044,Z2044⟩,⟨(R Z2874 u103 103),Z7197,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4275 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5255 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2253,Z6082,Z2253,Z2253⟩,⟨Z3105,Z7378,Z3105,Z3105⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4742 u76 76) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1386 95),(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6893,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3446,(R Z7530 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4872 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R Z5476 u107 107),Z1726,Z1726⟩,⟨Z2658,Z7046,Z2658,Z2658⟩,⟨Z3694,Z7709,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z35,(R Z3903 u84 84),Z35,Z35⟩,⟨Z969,(R (R (R Z5132 u84 84) u100 100) u114 114),Z969,Z969⟩,⟨(R u57 Z2099 57),(R (R Z5741 u102 102) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2917,Z7230,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z328 71),(R Z4327 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1187,(R Z5282 u107 107),Z1187,Z1187⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6370,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7418,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4771 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2484,Z6920,Z2484,Z2484⟩,⟨Z3512,Z7574,Z3512,Z3512⟩⟩,⟨⟨Z761,(R Z4914 u84 84),Z761,Z761⟩,⟨(R Z1790 u3 3),(R Z5601 u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2735,Z7083,Z2735,Z2735⟩,⟨Z3737,(R (R Z7746 u28 28) u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5183 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2166,(R Z5792 u107 107),Z2166,Z2166⟩,⟨(R u121 Z2953 121),Z7269,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4531 u102 102) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1223,(R (R Z5322 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2339,Z6518,Z2339,Z2339⟩,⟨Z3341,Z7463,Z3341,Z3341⟩⟩,⟨⟨Z632,(R (R (R Z4795 u26 26) u76 76) u90 90),Z632,Z632⟩,⟨(R u95 Z1597 95),(R (R Z5399 u26 26) u90 90),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u57 Z2518 57),Z6964,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3603,Z7609,Z3603,Z3603⟩⟩,⟨⟨Z800,(R (R Z4947 u26 26) u90 90),Z800,Z800⟩,⟨Z1871,(R Z5639 u114 114),Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z7124,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3776,(R Z7765 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4144 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5205 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2204,Z5834,Z2204,Z2204⟩,⟨(R u57 Z3030 57),Z7295,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4639,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5351 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2405,Z6638,Z2405,Z2405⟩,⟨Z3386,Z7494,Z3386,Z3386⟩⟩,⟨⟨Z680,(R (R Z4846 u76 76) u100 100),Z680,Z680⟩,⟨Z1680,(R (R Z5416 u26 26) u90 90),Z1680,Z1680⟩,⟨Z2625,(R Z6998 u28 28),Z2625,Z2625⟩,⟨Z3653,Z7660,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z845 65),Z5037,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5676 u100 100) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2838,Z7154,Z2838,Z2838⟩,⟨Z3824,(R Z7813 u52 52),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7843,(R u65 Z22 65)⟩,⟨Z926,(R (R (R Z5085 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨Z2055,(R Z5714 u102 102),Z2055,Z2055⟩,⟨Z2878,Z7203,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5261 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2257,Z6138,Z2257,Z2257⟩,⟨(R Z3118 u128 128),(R Z7390 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z500,(R Z4747 u76 76),Z500,Z500⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5371 u26 26) u90 90) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6897,Z2454,Z2454⟩,⟨Z3469,Z7547,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R Z4882 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5498 u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2663,(R Z7051 u52 52),Z2663,Z2663⟩,⟨Z3710,(R Z7716 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3947,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5146 u84 84) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2119 121),(R Z5754 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2926 u128 128),Z7244,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4355,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1197,Z5295,Z1197,Z1197⟩,⟨Z2310,(R Z6394 u52 52),Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),Z7436,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4777 u76 76),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R (R Z5387 u26 26) u90 90) u107 107),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2491,Z6926,Z2491,Z2491⟩,⟨Z3524,(R Z7586 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z771,Z4927,Z771,Z771⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5608 u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7093 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3753,(R Z7750 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4034 u76 76),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1077,(R Z5191 u84 84),Z1077,Z1077⟩,⟨Z2173,(R Z5799 u107 107),Z2173,Z2173⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4551 u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1230 u84 84),(R (R Z5326 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2346 u125 125),(R Z6550 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7469,Z3355,Z3355⟩⟩,⟨⟨Z647,(R (R Z4829 u76 76) u107 107),Z647,Z647⟩,⟨(R u30 Z1620 30),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2544 121),Z6976,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4951 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1894,(R (R Z5655 u100 100) u102 102),Z1894,Z1894⟩,⟨(R u126 Z2800 126),(R Z7132 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3784,Z7798,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5211 u102 102),Z1114,Z1114⟩,⟨Z2212,Z5846,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z7302,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5355 u26 26) u90 90) u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2409,Z6674,Z2409,Z2409⟩,⟨Z3413,Z7508,Z3413,Z3413⟩⟩,⟨⟨Z687,(R (R (R Z4850 u76 76) u102 102) u107 107),Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z5437 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z7017,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3663,(R Z7671 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5062 u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R Z5686 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2849,Z7159,Z2849,Z2849⟩,⟨Z3828,Z7819,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R Z7825 u52 52),(R u1 Z7 1)⟩,⟨Z868,(R (R (R Z5073 u26 26) u84 84) u90 90),Z868,Z868⟩,⟨(R u7 Z1993 7),(R Z5698 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2855,Z7169,Z2855,Z2855⟩⟩,⟨⟨Z269,(R (R Z4262 u26 26) u90 90),Z269,Z269⟩,⟨(R Z1124 u94 94),Z5239,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2246,Z6038,Z2246,Z2246⟩,⟨(R u121 Z3057 121),Z7340,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z462,Z4711,Z462,Z462⟩,⟨(R u95 Z1373 95),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2425,Z6885,Z2425,Z2425⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨(R Z699 u94 94),(R Z4861 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5450 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z7033,Z2645,Z2645⟩,⟨Z3672,(R Z7690 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z943 u3 3),(R Z5100 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z5722 u102 102) u107 107),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7212,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4300 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5267 u102 102),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2262,Z6206,Z2262,Z2262⟩,⟨(R u126 Z3205 126),Z7404,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4755 u76 76) u84 84),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6905,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3489,Z7554,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4893 u76 76) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5588 u100 100),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7064,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3719,Z7727,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1047 u29 29),(R (R Z5161 u84 84) u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2151,(R Z5768 u114 114),Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z7253 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4486 u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1206,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1206,Z1206⟩,⟨Z2322,Z6434,Z2322,Z2322⟩,⟨Z3322,(R Z7448 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 Z1588 95),(R (R Z5392 u26 26) u90 90),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R Z2503 u128 128),Z6939,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3547,(R Z7593 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z780,(R (R (R Z4940 u26 26) u90 90) u100 100),Z780,Z780⟩,⟨Z1823,(R (R Z5619 u107 107) u114 114),Z1823,Z1823⟩,⟨Z2749,Z7103,Z2749,Z2749⟩,⟨Z3759,(R Z7755 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4059 u26 26) u90 90),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u30 Z1084 30),(R (R Z5198 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2185,(R Z5813 u107 107),Z2185,Z2185⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7283,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4594 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R (R Z5344 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u126 Z2386 126),Z6602,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z7479,Z3375,Z3375⟩⟩,⟨⟨(R u30 Z660 30),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1649,(R (R Z5408 u26 26) u90 90),Z1649,Z1649⟩,⟨(R Z2556 u114 114),Z6985,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3641,(R Z7633 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R Z5001 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u102 102) u103 103),(R (R Z5663 u100 100) u107 107),(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨Z2826,Z7145,Z2826,Z2826⟩,⟨Z3803,Z7803,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,Z7829,(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2030,(R Z5703 u100 100),Z2030,Z2030⟩,⟨Z2864,Z7189,Z2864,Z2864⟩⟩,⟨⟨Z294,(R (R (R Z4268 u26 26) u90 90) u100 100),Z294,Z294⟩,⟨Z1129,(R Z5250 u100 100),Z1129,Z1129⟩,⟨Z2250,Z6070,Z2250,Z2250⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7358 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4735 u26 26) u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1379 95),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2437,Z6889,Z2437,Z2437⟩,⟨Z3441,(R Z7526 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4868 u76 76) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1718,(R Z5461 u102 102),Z1718,Z1718⟩,⟨Z2649,Z7041,Z2649,Z2649⟩,⟨Z3689,Z7705,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5734 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2911,Z7220,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4308 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5276,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2280,Z6318,Z2280,Z2280⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7413 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4765 u76 76) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5380 u26 26) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6911,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3503,Z7563,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1787 u3 3),(R Z5596 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7077,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3729,(R Z7743 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4006 u76 76) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),(R (R Z5172 u84 84) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5785,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z7266,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4506 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R (R Z5319 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2332,Z6474,Z2332,Z2332⟩,⟨Z3335,(R Z7452 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z5396 u26 26) u90 90),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩,⟨Z3575,Z7605,Z3575,Z3575⟩⟩,⟨⟨Z794,(R (R Z4944 u26 26) u90 90),Z794,Z794⟩,⟨(R u4 Z1833 4),Z5633,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2761,(R Z7118 u28 28),Z2761,Z2761⟩,⟨Z3763,(R (R Z7761 u28 28) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4127 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨(R u30 Z1093 30),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2194,Z5822,Z2194,Z2194⟩,⟨(R u57 Z3021 57),(R Z7288 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4619 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5348 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z6622 u52 52),Z2401,Z2401⟩,⟨Z3382,(R Z7486 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1666 1),(R (R Z5413 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6994 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,(R Z7644 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),(R Z5022 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,(R (R Z5672 u100 100) u107 107),Z1931,Z1931⟩,⟨Z2833,Z7149,Z2833,Z2833⟩,⟨Z3818,(R Z7810 u52 52),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z7835 u52 52),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2047,(R Z5710 u102 102),Z2047,Z2047⟩,⟨(R Z2875 u103 103),Z7198,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4276 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5257 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z6090,Z2254,Z2254⟩,⟨Z3106,Z7379,Z3106,Z3106⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4744 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1391,Z1391⟩,⟨(R Z2451 u103 103),Z6894,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3447,Z7539,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4874 u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R Z5479 u107 107),Z1729,Z1729⟩,⟨Z2660,Z7047,Z2660,Z2660⟩,⟨Z3696,(R Z7710 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3927 u100 100),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z971,(R (R Z5134 u84 84) u100 100),Z971,Z971⟩,⟨(R u57 Z2102 57),(R (R Z5742 u102 102) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2920,Z7234,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),Z4331,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,(R Z5286 u114 114),Z1189,Z1189⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6374,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u95 Z3255 95),Z7419,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4772 u76 76) u100 100),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨Z2485,(R Z6922 u28 28),Z2485,Z2485⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z765,(R (R Z4921 u26 26) u90 90),Z765,Z765⟩,⟨(R Z1791 u3 3),(R Z5604 u102 102),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2738,Z7084,Z2738,Z2738⟩,⟨Z3738,(R Z7747 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4023 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5184 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2167,(R Z5794 u107 107),Z2167,Z2167⟩,⟨(R u121 Z2955 121),(R Z7270 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4539 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,(R (R Z5323 u26 26) u90 90),Z1224,Z1224⟩,⟨(R Z2342 u125 125),(R Z6538 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,Z7464,Z3351,Z3351⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 Z1598 95),(R (R Z5400 u26 26) u90 90),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u57 Z2521 57),Z6968,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7613,Z3613,Z3613⟩⟩,⟨⟨Z804,(R (R Z4948 u26 26) u90 90),Z804,Z804⟩,⟨Z1879,(R Z5640 u114 114),Z1879,Z1879⟩,⟨(R Z2769 u125 125),(R Z7126 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3778,(R (R Z7766 u28 28) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4146 u84 84) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5206 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2207,(R Z5839 u114 114),Z2207,Z2207⟩,⟨(R u57 Z3031 57),(R Z7297 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4647,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z1355,Z1355⟩,⟨Z2406,Z6642,Z2406,Z2406⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩,⟨⟨Z682,(R (R Z4847 u76 76) u100 100),Z682,Z682⟩,⟨(R u65 Z1689 65),(R (R Z5417 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R Z6999 u28 28) u52 52),Z2632,Z2632⟩,⟨Z3656,Z7661,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),Z5041,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5678 u100 100) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2842,Z7155,Z2842,Z2842⟩,⟨Z3825,Z7814,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7844 u52 52),(R u65 Z23 65)⟩,⟨Z935,(R (R (R Z5086 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z2076,(R Z5715 u102 102),Z2076,Z2076⟩,⟨Z2888,Z7204,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5262 u102 102) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨(R Z3119 u128 128),(R Z7393 u52 52),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z503,(R Z4750 u76 76),Z503,Z503⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5372 u26 26) u90 90) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,⟨Z3470,Z7548,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4883 u76 76) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5502,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2664,Z7052,Z2664,Z2664⟩,⟨Z3712,Z7719,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3974 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5150 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2126 121),(R (R Z5755 u107 107) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2928 u128 128),(R Z7249 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4359,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,Z5297,Z1200,Z1200⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6410 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z561 4),(R Z4781 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2493,Z6927,Z2493,Z2493⟩,⟨Z3525,(R Z7589 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z774,Z4930,Z774,Z774⟩,⟨(R (R Z1817 u103 103) u107 107),Z5610,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3754,(R Z7751 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4038 u76 76),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u30 Z1078 30),(R (R Z5193 u26 26) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2175,(R Z5800 u107 107),Z2175,Z2175⟩,⟨(R u121 Z2962 121),(R Z7276 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4554 u107 107),Z387,Z387⟩,⟨(R Z1231 u84 84),(R (R (R Z5340 u26 26) u90 90) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2347 u125 125),(R Z6554 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7470,Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4832 u76 76) u114 114),Z652,Z652⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z5404 u26 26) u90 90) u114 114),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3627,Z7624,Z3627,Z3627⟩⟩,⟨⟨Z808,(R Z4979 u100 100),Z808,Z808⟩,⟨Z1897,(R (R Z5656 u100 100) u102 102),Z1897,Z1897⟩,⟨(R u126 Z2807 126),(R Z7133 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3786,Z7799,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,⟨(R u121 Z3045 121),Z7303,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨(R u95 Z1368 95),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2411,(R Z6682 u52 52),Z2411,Z2411⟩,⟨Z3415,(R Z7510 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z689,(R (R Z4852 u76 76) u102 102),Z689,Z689⟩,⟨(R u65 Z1698 65),(R (R Z5443 u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2640,Z7018,Z2640,Z2640⟩,⟨Z3665,Z7674,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5064 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R Z5691 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z7163,Z2850,Z2850⟩,⟨Z3829,Z7820,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37594 ok37594)
