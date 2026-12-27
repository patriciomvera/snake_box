import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963872580610506776) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 864793390150582330) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 1103489673596534846) (lf 16040714439) (lf 16040714439)) (lf 2007261)) (node (node (lf 1155085) (lf 9150620974244193681436) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 8486529212276024311894) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 8191120055436793167880) (lf 66526963769429) (lf 66526963769429)) (lf 3309873)) (node (node (lf 116558702747794) (lf 1080989262411497512) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691405495) (lf 1103489670241091596) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 7969687075554907602964) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 12819112095) (lf 116561923440716) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 1130507971080994852) (lf 15503777987) (lf 15503777987)) (node (lf 110620845065368920025317422) (lf 891813892429758502) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 102261695397895))) (node (node (node (lf 1335435) (lf 131948912263192) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 1080966172667363386) (lf 102815948431523) (lf 102815948431523)) (node (lf 16175079569) (lf 1103492972668338246) (lf 16175079569) (lf 16175079569)) (lf 3449251)) (node (node (lf 385041) (lf 15301640232) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 8855473108646722584676) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7969903241739952013320) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 1261056276323049492) (lf 126455380754476) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 106115691389089) (lf 1130507970007253012) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 972878684514615316) (lf 131407143526599) (lf 131407143526599)) (lf 3506559)) (node (node (lf 87046201075363972919820304) (lf 14362034262) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 1130507971215212582) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 7453376411968333201450) (lf 974931) (lf 974931)) (lf 1117009265149542484))) (node (node (node (lf 4630814725) (lf 8855211860285916020764) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1117004865827848268) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237843) (lf 5682227753418909384712) (lf 121510599237843) (lf 121510599237843)) (lf 3244303)) (node (node (lf 3288473613) (lf 1116994970222805032) (lf 3288473613) (lf 3288473613)) (node (lf 16577388711) (lf 1130496974085505032) (lf 16577388711) (lf 16577388711)) (node (lf 6510338127) (lf 6051225687487578062860) (lf 6510338127) (lf 6510338127)) (lf 3424599)) (node (node (lf 837756402579759242) (lf 9150593961442522431532) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14161600707) (lf 1130512368456482842) (lf 14161600707) (lf 14161600707)) (node (lf 7584145449) (lf 8191093047033168429088) (lf 7584145449) (lf 7584145449)) (lf 136348770959400)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 1130511270018580522) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 909831590682116158) (lf 2056371) (lf 2056371)) (lf 136348770959466))) (node (node (node (lf 22541666230281) (lf 7896044218846057807900) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243495) (lf 9150593983432754987092) (lf 4228243495) (lf 4228243495)) (node (lf 14564384979) (lf 7969714090555602108424) (lf 14564384979) (lf 14564384979)) (lf 3162407)) (node (node (lf 1220755) (lf 1035944469373550632) (lf 1220755) (lf 1220755)) (node (lf 1126004372998013082) (lf 1130534357481406472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690018337) (lf 828759097855049740) (lf 53332690018337) (lf 53332690018337)) (lf 3514795)) (node (node (lf 121506840682637) (lf 123157785346106) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182403) (lf 1103492970118201376) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 8781442902787499622436) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1138778)) (node (node (lf 125355869642914) (lf 864791190053584950) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854107422429315212) (lf 1103500667773452336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 7969903275824812474438) (lf 16712130791) (lf 16712130791)) (lf 11543085080)))) (node (node (node (node (lf 548869) (lf 116554273030168) (lf 548869) (lf 548869)) (node (lf 2751782921) (lf 8486421110491804434490) (lf 2751782921) (lf 2751782921)) (node (lf 16174932173) (lf 1130514569895690302) (lf 16174932173) (lf 16174932173)) (lf 210014640652382)) (node (node (lf 81000834017446539126980612) (lf 94564040146984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275011216) (lf 123152416637018) (lf 131953275011216) (lf 131953275011216)) (node (lf 12691900407449987498068) (lf 8191147077034557440008) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3277119)) (node (node (lf 14429708435) (lf 131948912394280) (lf 14429708435) (lf 14429708435)) (node (lf 864796144299327646) (lf 1103503963892465676) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1603336999258325028) (lf 828750302298767380) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249)) (node (node (lf 14966579355) (lf 126457528238156) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 1103492970386636836) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957436235982) (lf 1071957877524906022) (lf 131957436235982) (lf 131957436235982)) (lf 1008911876090232843))) (node (node (node (lf 1597603) (lf 1117024657037197336) (lf 1597603) (lf 1597603)) (node (lf 102266058326154) (lf 8486529200181396406336) (lf 102266058326154) (lf 102266058326154)) (node (lf 6107603027) (lf 1130525565549002822) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 647215) (lf 16643981352) (lf 647215) (lf 647215)) (node (lf 1396180759832092710) (lf 1117019159479009382) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1558295504352788506) (lf 6051198665889813790732) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293515)) (node (node (lf 50031738724379) (lf 7084387488397454164012) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115624272048) (lf 1130534358286712852) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941351) (lf 8191327227616722354196) (lf 135805726941351) (lf 135805726941351)) (lf 9328869400)) (node (node (lf 106113677893777) (lf 14362165334) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 1130512369261789222) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 855785096081817648) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126453166162010))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 8412679184486756958292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 5682263782215928414216) (lf 119311307415701) (lf 119311307415701)) (lf 3195157)) (node (node (lf 9731940489) (lf 1008911876090232872) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 138001058430984) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376054863) (lf 7453178237092054122508) (lf 6376054863) (lf 6376054863)) (lf 3359067)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1103472079396962336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8120999977) (lf 855785095008075808) (lf 8120999977) (lf 8120999977)) (lf 837764092583575559)) (node (node (lf 11476983971) (lf 131956697071716) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 1130522265135022122) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224480056518695862450) (lf 909834889216999492) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954848888546885656))) (node (node (node (lf 9740061028098481635332) (lf 8412580074508629049372) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 9150621005030519259220) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038163) (lf 7010501413119470108680) (lf 14967038163) (lf 14967038163)) (lf 3309863)) (node (node (lf 1269907) (lf 1008923970718318632) (lf 1269907) (lf 1269907)) (node (lf 483373) (lf 1103469879031496716) (lf 483373) (lf 483373)) (node (lf 15101321437) (lf 891813890684928012) (lf 15101321437) (lf 15101321437)) (lf 3342697)) (node (node (lf 990879889489084556) (lf 131953878499386) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 1130525562998865952) (lf 14295801989) (lf 14295801989)) (node (lf 15906676941) (lf 7969849213937586257956) (lf 15906676941) (lf 15906676941)) (lf 15435874315)) (node (node (lf 125355869642884) (lf 9150449851752004452406) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 1130534360165761072) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 8191327257303536304202) (lf 16577781943) (lf 16577781943)) (lf 12214255640)))) (node (node (node (node (lf 548883) (lf 1117009263874179096) (lf 548883) (lf 548883)) (node (lf 3288670217) (lf 8265096210403906191418) (lf 3288670217) (lf 3288670217)) (node (lf 1843405) (lf 1130525565012131902) (lf 1843405) (lf 1843405)) (lf 3187075)) (node (node (lf 112711552835717) (lf 12214255656) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691405347) (lf 126450951569498) (lf 3691405347) (lf 3691405347)) (node (lf 14564384981) (lf 972878683709308936) (lf 14564384981) (lf 14564384981)) (lf 3178821)) (node (node (lf 14362591378) (lf 102266124582956) (lf 14362591378) (lf 14362591378)) (node (lf 105015844192414) (lf 1130488178797658132) (lf 105015844192414) (lf 105015844192414)) (node (lf 1099004218327990436) (lf 8781370836397368541204) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3187075)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 1103512761596231716) (lf 13356277897) (lf 13356277897)) (node (lf 1974385) (lf 8191246172719034187814) (lf 1974385) (lf 1974385)) (lf 112156226453515))) (node (node (node (lf 1409359877) (lf 864776894657396764) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 9150666030031676768320) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1130525565817438282) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 1695889) (lf 1026920777309929512) (lf 1695889) (lf 1695889)) (node (lf 12819308727) (lf 1130480481410842632) (lf 12819308727) (lf 12819308727)) (node (lf 14832804045) (lf 828743704692031500) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 85232590831888008332066826) (lf 8855301941074556616748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1130494776270176282) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 7305631313796454940698) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 94567328481320)) (node (node (lf 1008894837821505680) (lf 15301640282) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291179273090748661770) (lf 1103503965637296166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 972878686393663536) (lf 2007251) (lf 2007251)) (lf 131948912263179))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 1008922871206723668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 8191020976244990836744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195163)) (node (node (lf 10805715081) (lf 1080969471201902632) (lf 10805715081) (lf 10805715081)) (node (lf 16644571321) (lf 1130511267736879112) (lf 16644571321) (lf 16644571321)) (node (lf 123710025162911) (lf 828750301761896460) (lf 123710025162911) (lf 123710025162911)) (lf 3490139)) (node (node (lf 88521223397525) (lf 12214681654) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 1103478676466827296) (lf 55531042021381) (lf 55531042021381)) (node (lf 1621361844068073512) (lf 7969903254934091546656) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 12885426187)) (node (node (lf 15235113123) (lf 136354877866086) (lf 15235113123) (lf 15235113123)) (node (lf 13758980237) (lf 138001058758704) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 972886383511928902) (lf 2023543) (lf 2023543)) (lf 116553870016536))) (node (node (node (lf 106507) (lf 954848888949997596) (lf 106507) (lf 106507)) (node (lf 35737416572945) (lf 1026938369496268886) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571270) (lf 6494001586253917896712) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244331)) (node (node (lf 1220629) (lf 125351037190184) (lf 1220629) (lf 1220629)) (node (lf 368669) (lf 1103473177566429196) (lf 368669) (lf 368669)) (node (lf 15101272225) (lf 7969903243938975268876) (lf 15101272225) (lf 15101272225)) (lf 3457387)) (node (node (lf 2214846491) (lf 117660629778496) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1130494776941264932) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 7969903257133114802212) (lf 1957999) (lf 1957999)) (lf 16107266160)) (node (node (lf 88859811120685952419553286) (lf 1035927976699183158) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695947) (lf 134703463465030) (lf 1695947) (lf 1695947)) (lf 136905708437720) (lf 737304)))) (node (node (node (node (lf 1204357) (lf 1080981565829988376) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 8486529196882861523002) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174915729) (lf 1103500669115629636) (lf 16174915729) (lf 16174915729)) (lf 3260675)) (node (node (lf 7527046280383705464964) (lf 14227767336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 8486529217773582450784) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 7453367386077380771848) (lf 15101272277) (lf 15101272277)) (lf 3211591)) (node (node (lf 18143619751945) (lf 117659287601196) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 1130496974890811412) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927751) (lf 7010510426915794632724) (lf 7449927751) (lf 7449927751)) (lf 3383707)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613961) (lf 1103478676869480486) (lf 1613961) (lf 1613961)) (node (lf 16175194289) (lf 828759099868315690) (lf 16175194289) (lf 16175194289)) (lf 1080976068271767563))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 9150548943038434689100) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1130525566756962392) (lf 1744981) (lf 1744981)) (lf 3293453)) (node (node (lf 113260302041226) (lf 1026922976333217832) (lf 113260302041226) (lf 113260302041226)) (node (lf 12819292339) (lf 1130491476527284232) (lf 12819292339) (lf 12819292339)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 134702523695130) (lf 13624713411) (lf 13624713411)) (node (lf 7584145509) (lf 7453250302382673575962) (lf 7584145509) (lf 7584145509)) (lf 116557561364520)) (node (node (lf 1335331) (lf 16643981402) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1103478677137915946) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7969903263730184568880) (lf 2023635) (lf 2023635)) (lf 1080989262411497483))) (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1117009263874228308) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 7305604282303086018568) (lf 52232775721031) (lf 52232775721031)) (lf 3178785)) (node (node (lf 1319057) (lf 963886874261880872) (lf 1319057) (lf 1319057)) (node (lf 105015911276715) (lf 1103500665089097736) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269275294) (lf 7969732107153134878732) (lf 123160269275294) (lf 123160269275294)) (lf 3375457)) (node (node (lf 121506572230805) (lf 112162668904506) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 1103486373048336416) (lf 14295802051) (lf 14295802051)) (node (lf 58830516477995) (lf 8781397866791225835556) (lf 58830516477995) (lf 58830516477995)) (lf 14227767307)) (node (node (lf 10773096719422698307588) (lf 837769592289312822) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906480325) (lf 1130511270421233712) (lf 15906480325) (lf 15906480325)) (node (lf 974951) (lf 999917876880851032) (lf 974951) (lf 974951)) (lf 125351036780568))) (node (node (node (lf 1155211) (lf 1035913683048022044) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 8412724221582542372950) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603545) (lf 8191102041038283653128) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 117108525670547) (lf 1026943867054456872) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592311) (lf 1130500272888872972) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 6125012668180596998164) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1130500274499485732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 828759099599880230) (lf 7584211023) (lf 7584211023)) (lf 1080963973643681803)) (node (node (lf 15436406946) (lf 864793389076840506) (lf 15436406946) (lf 15436406946)) (node (lf 13893198023) (lf 134704671424600) (lf 13893198023) (lf 13893198023)) (lf 2056379) (lf 868376))))) (node (node (node (node (node (lf 90117) (lf 102260621656088) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 8855301948771138011194) (lf 2751782949) (lf 2751782949)) (node (lf 16040845519) (lf 1130511271360757822) (lf 16040845519) (lf 16040845519)) (lf 1941725)) (node (node (lf 42334217805837) (lf 11543085096) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607889) (lf 9150621006130030886998) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332377) (lf 828759097586614280) (lf 53332287332377) (lf 53332287332377)) (lf 3424567)) (node (node (lf 116558232961156) (lf 1117018059967332392) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405471) (lf 1103490769752735756) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 8781343814799604269076) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 14966595743) (lf 117661435084876) (lf 14966595743) (lf 14966595743)) (node (lf 15503843527) (lf 1103489671851704356) (lf 15503843527) (lf 15503843527)) (node (lf 132507192058063) (lf 909828290939273254) (lf 132507192058063) (lf 132507192058063)) (lf 102263910383674))) (node (node (node (lf 1597579) (lf 1080987063388209176) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 7896161332227578953792) (lf 94569476931722) (lf 94569476931722)) (node (lf 1080987069697327248) (lf 1130514570432561222) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3514795)) (node (node (lf 647185) (lf 15435874344) (lf 647185) (lf 647185)) (node (lf 34638307680295) (lf 9150621013826612281444) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 8191327221019652587528) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 1269787) (lf 11543593004) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1103489670777962516) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 7969849205141493235732) (lf 131407143526567) (lf 131407143526567)) (lf 85771235328024)) (node (node (lf 87046201075363972919787536) (lf 123159664394326) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 50033081294923) (lf 1103489671985922086) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 7969885246033140170794) (lf 974899) (lf 974899)) (lf 117654858416139))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 9150666036628746534988) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 5903588682303826657288) (lf 119311307530437) (lf 119311307530437)) (lf 3260687)) (node (node (lf 2214731785) (lf 954868679756480552) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1103478674856214536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 6125012663782550487052) (lf 6376087639) (lf 6376087639)) (lf 3490135)) (node (node (lf 837755303000948874) (lf 9150666019036560490540) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235342531) (lf 1130514567479771162) (lf 15235342531) (lf 15235342531)) (node (lf 8121016361) (lf 828753601639006240) (lf 8121016361) (lf 8121016361)) (lf 11543085063)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 1103490771766001706) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 972881985465417790) (lf 1859795) (lf 1859795)) (lf 85764591550488))) (node (node (node (lf 79790579942186610048679940) (lf 837755298638151708) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468967) (lf 8486529211176512684116) (lf 7449468967) (lf 7449468967)) (node (lf 14967054551) (lf 6125057697579801018376) (lf 14967054551) (lf 14967054551)) (lf 3211559)) (node (node (lf 10403094675) (lf 1080980466318344232) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 1103463281961631756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556818520) (lf 7453277316283856453644) (lf 193520556818520) (lf 193520556818520)) (lf 3375461)) (node (node (lf 121506572181645) (lf 125356808634426) (lf 121506572181645) (lf 121506572181645)) (node (lf 14295867589) (lf 1130514567882424352) (lf 14295867589) (lf 14295867589)) (node (lf 16175177957) (lf 855785095276511268) (lf 16175177957) (lf 16175177957)) (lf 15033171979)) (node (node (lf 1026915284114751620) (lf 8412580088802280210486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 1130522265537675312) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 8191264204709729747014) (lf 16712130775) (lf 16712130775)) (lf 954857684640038936)))) (node (node (node (node (lf 286731) (lf 1008922871206674456) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 918836585679126586) (lf 26940786647049) (lf 26940786647049)) (node (lf 1843407) (lf 1103500668712976446) (lf 1843407) (lf 1843407)) (lf 210014640652350)) (node (node (lf 95118293082253) (lf 1008900880973791272) (lf 95118293082253) (lf 95118293082253)) (node (lf 131954281685136) (lf 1080987063388209242) (lf 131954281685136) (lf 131954281685136)) (node (lf 12691792317210438565912) (lf 8781442887394336833544) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3350935)) (node (node (lf 14429905043) (lf 136347495776296) (lf 14429905043) (lf 14429905043)) (node (lf 105565935583414) (lf 1130525561656688652) (lf 105565935583414) (lf 105565935583414)) (node (lf 130307497435301) (lf 7305631310497920057364) (lf 130307497435301) (lf 130307497435301)) (lf 3424633)) (node (node (lf 1564831) (lf 13691076684) (lf 1564831) (lf 1564831)) (node (lf 1035945575865442498) (lf 1130514568150859812) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16108085454) (lf 7969849215037097885734) (lf 16108085454) (lf 16108085454)) (lf 1026926277485690944))) (node (node (node (lf 873787397950750852) (lf 774704900767809564) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1417261) (lf 1035933474525855808) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1103512763877933126) (lf 6107619411) (lf 6107619411)) (lf 3227913)) (node (node (lf 81605370723245044590002182) (lf 837769590141796392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 9150666050922397696102) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045)) (lf 3375437)) (node (node (lf 50031738740763) (lf 837764094731173932) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272032) (lf 1130491477735243802) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 6051252716781923729434) (lf 131407143297191) (lf 131407143297191)) (lf 125353654517784)) (node (node (lf 123705863938193) (lf 131955757547606) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979639883) (lf 1103492970520854566) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 882806693846089776) (lf 2023669) (lf 2023669)) (lf 7114276871))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907620) (lf 8486466160781729382484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 5903624711100845686792) (lf 121510330671253) (lf 121510330671253)) (lf 3277077)) (node (node (lf 10805715085) (lf 1026926274868150312) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 1103486371437723656) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376054815) (lf 7969687071156861091852) (lf 6376054815) (lf 6376054815)) (lf 3391835)) (node (node (lf 18143888236557) (lf 117659958689846) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1130494776672829472) (lf 1613893) (lf 1613893)) (node (lf 8121098281) (lf 882806692772347936) (lf 8121098281) (lf 8121098281)) (lf 837764098019508268)) (node (node (lf 12013854883) (lf 136354743648356) (lf 12013854883) (lf 12013854883)) (node (lf 13758980293) (lf 1130525563669954602) (lf 13758980293) (lf 13758980293)) (node (lf 2040053) (lf 972885284000301124) (lf 2040053) (lf 2040053)) (lf 963856087935844376))) (node (node (node (lf 9740061028098951421958) (lf 864776897476165660) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941055115281) (lf 1117009263874359380) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134471) (lf 7305649318299359805448) (lf 14430134471) (lf 14430134471)) (lf 3326247)) (node (node (lf 1466515) (lf 1026938369496236072) (lf 1466515) (lf 1466515)) (node (lf 483357) (lf 1130491476795719692) (lf 483357) (lf 483357)) (node (lf 15101321433) (lf 7453340366678639755276) (lf 15101321433) (lf 15101321433)) (lf 3359083)) (node (node (lf 990878240020267148) (lf 136351925076026) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 1103512761327796256) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 8191210142822503530532) (lf 15906676909) (lf 15906676909)) (lf 15436177510)) (node (node (lf 56628540153895) (lf 8855401025763917086774) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 134702926594110) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 8781623067663315697738) (lf 16577650871) (lf 16577650871)) (lf 13690830872)))) (node (node (node (node (lf 548899) (lf 117653784674328) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 963872580879171642) (lf 1400875) (lf 1400875)) (node (lf 1974477) (lf 1130534361105285182) (lf 1974477) (lf 1974477)) (lf 3195139)) (node (node (lf 112711552966797) (lf 12482723880) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405331) (lf 1080990361923141722) (lf 3691405331) (lf 3691405331)) (node (lf 15101272279) (lf 1071957875511640072) (lf 15101272279) (lf 15101272279)) (lf 3195205)) (node (node (lf 14362787986) (lf 105564659515436) (lf 14362787986) (lf 14362787986)) (node (lf 1581121) (lf 1130491477332590612) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 8191093040436098662420) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3219847)) (node (node (lf 35736342749213) (lf 14227816532) (lf 35736342749213) (lf 35736342749213)) (node (lf 1777863) (lf 1130534359360454692) (lf 1777863) (lf 1777863)) (node (lf 7584210993) (lf 7969903258232626429990) (lf 7584210993) (lf 7584210993)) (lf 1008918473160097803))) (node (node (node (lf 2483101701) (lf 1008892084880736284) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 954875277229064268) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 1103512764146368586) (lf 14430134467) (lf 14430134467)) (lf 3178765)) (node (node (lf 1302667) (lf 864793387331960872) (lf 1302667) (lf 1302667)) (node (lf 12416639143) (lf 1103463281693196296) (lf 12416639143) (lf 12416639143)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 85232590957989897477251082) (lf 9150449846254446313516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 1130496975293464602) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 7453205266386399789082) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1138728)) (node (node (lf 1008911880453079196) (lf 15435874394) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99740291233317385855918090) (lf 1130525563401519142) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 1071957878195994672) (lf 2007219) (lf 2007219)) (lf 136348770959450))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1035944469373599828) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 5903651732698609958920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 11879456905) (lf 1116998268757737512) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 1103490769484300296) (lf 1531963) (lf 1531963)) (node (lf 123160269340878) (lf 7305631306099873546252) (lf 123160269340878) (lf 123160269340878)) (lf 3277151)) (node (node (lf 88521223397517) (lf 131953610063926) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953868503918561476612) (lf 1130500274231050272) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621361844068057128) (lf 8191264183819008819232) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 12886040640)) (node (node (lf 8338730055520019054755) (lf 16107044970) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849541) (lf 1103486374122078256) (lf 121509793849541) (lf 121509793849541)) (node (lf 991351) (lf 1071965575314260038) (lf 991351) (lf 991351)) (lf 117653515862040))) (node (node (node (lf 221195) (lf 963856088204754972) (lf 221195) (lf 221195)) (node (lf 62126769446953) (lf 1035945568885227606) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 46731190542357) (lf 126450683035688) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 1130494775330652172) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 8191264172823892541452) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506539)) (node (node (lf 4228128799) (lf 12885639232) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 1103475378200330276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929895) (lf 8191327236412815376420) (lf 62129856929895) (lf 62129856929895)) (lf 16643981323)) (node (node (lf 88859811120685952352403462) (lf 1080963973643976758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695943) (lf 138001998348358) (lf 1695943) (lf 1695943)) (lf 136905708437688) (lf 15033171992)))) (node (node (node (node (lf 1335429) (lf 1117010363385823256) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1026922976736215098) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974497) (lf 1103503967650562116) (lf 1974497) (lf 1974497)) (lf 3318163)) (node (node (lf 7527046286980976582794) (lf 14362001448) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 8855464099248444571744) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 7453376393276635529224) (lf 16711885013) (lf 16711885013)) (lf 3227975)) (node (node (lf 48930482233365) (lf 11543461932) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362477601) (lf 1103478675661520916) (lf 4362477601) (lf 4362477601)) (node (lf 7449927719) (lf 7969741118750436147220) (lf 7449927719) (lf 7449927719)) (lf 3408255)) (node (node (lf 53330676293657) (lf 14227947604) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564237449) (lf 1130500274633703462) (lf 14564237449) (lf 14564237449)) (node (lf 16175177905) (lf 7969786166841337839658) (lf 16175177905) (lf 16175177905)) (lf 1117004867103031372))) (node (node (node (lf 4630618117) (lf 6862963500321660567580) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 9150593979034708475980) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1103512765085892696) (lf 48933972254741) (lf 48933972254741)) (lf 3326221)) (node (node (lf 1187857) (lf 1035930175722176552) (lf 1187857) (lf 1187857)) (node (lf 12282388647) (lf 1103472077786349576) (lf 12282388647) (lf 12282388647)) (node (lf 53332690034775) (lf 7969660049559096819724) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 102815008776339) (lf 963864884297777196) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 138001058578458) (lf 14161584323) (lf 14161584323)) (node (lf 8121016421) (lf 882806692369694746) (lf 8121016421) (lf 8121016421)) (lf 9328869416)) (node (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532298) (lf 1130500274902138922) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023603) (lf 8191327243009885143088) (lf 2023603) (lf 2023603)) (lf 1117018061242564708))) (node (node (node (lf 319495) (lf 8264961085922410414108) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8412724220483030745172) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 6125039683181291503624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244321)) (node (node (lf 1450129) (lf 116554273030184) (lf 1450129) (lf 1450129)) (node (lf 105015911211163) (lf 1130522262853320712) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926440472734) (lf 828753600296828940) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408225)) (node (node (lf 121506572230797) (lf 116560715481146) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543875) (lf 1130507970812559392) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098570) (lf 7969759141945038684196) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 14228217940)) (node (node (lf 125905692565667) (lf 8412553067204515938358) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931085) (lf 1103490772168654896) (lf 13758931085) (lf 13758931085)) (node (lf 974935) (lf 1071975470918910040) (lf 974935) (lf 974935)) (lf 126450682626072))) (node (node (node (lf 1269899) (lf 8486511165991677591580) (lf 1269899) (lf 1269899)) (node (lf 91882494649641645491159056) (lf 8486511197877514797142) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 8781397851398063046664) (lf 66526963769431) (lf 66526963769431)) (lf 3211569)) (node (node (lf 117108525670533) (lf 1035951066443415592) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 134702523580428) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 828747003763834900) (lf 15504023779) (lf 15504023779)) (lf 3342703)) (node (node (lf 6375858207) (lf 12885770304) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504384708614) (lf 134702523777060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960551) (lf 8191147093527231856678) (lf 7449960551) (lf 7449960551)) (lf 102263910252602)) (node (node (lf 126456052375714) (lf 8265006138411358617658) (lf 126456052375714) (lf 126456052375714)) (node (lf 14966972619) (lf 134705074077790) (lf 14966972619) (lf 14966972619)) (lf 2056429) (lf 16107044888))))) (node (node (node (node (node (lf 155653) (lf 1117004865827602456) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 9150449853951027707962) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 1103490773108179006) (lf 1695949) (lf 1695949)) (lf 137455329968348)) (node (node (lf 80999653353768227677749252) (lf 837764092583575592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 1117010363385987158) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865689) (lf 7010555456314998652936) (lf 66526426865689) (lf 66526426865689)) (lf 3211583)) (node (node (lf 116558702747780) (lf 1080990361923141672) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691372703) (lf 1130512367516958732) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 6051252713483388846100) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 1302683) (lf 13690945612) (lf 1302683) (lf 1302683)) (node (lf 15503909063) (lf 1103490771363348516) (lf 15503909063) (lf 15503909063)) (node (lf 131957436235982) (lf 972878685722574886) (lf 131957436235982) (lf 131957436235982)) (lf 1080966172666970123))) (node (node (node (lf 1335443) (lf 1117015860944044056) (lf 1335443) (lf 1335443)) (node (lf 102266125508746) (lf 8265096213702441074752) (lf 102266125508746) (lf 102266125508746)) (node (lf 1728595) (lf 1103500669249847366) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 385055) (lf 868392) (lf 385055) (lf 385055)) (node (lf 1396149973036711974) (lf 9150666049822886068324) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1558297154224275482) (lf 5682263784414951669772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 50029859676187) (lf 131952938975276) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115288670369) (lf 1130512368053829652) (lf 106115288670369) (lf 106115288670369)) (node (lf 127008828350631) (lf 7453376399873705295892) (lf 127008828350631) (lf 127008828350631)) (lf 1138712)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829174317131) (lf 1130511269750145062) (lf 58829174317131) (lf 58829174317131)) (node (lf 811091) (lf 7969903260431649685546) (lf 811091) (lf 811091)) (lf 1080981565829988363))) (node (node (node (lf 10000343173) (lf 102265050841116) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 963886874530332756) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 7305541231908302716936) (lf 119311307530389) (lf 119311307530389)) (lf 3293455)) (node (node (lf 3288473609) (lf 963875879145439272) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 1130500272620437512) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087631) (lf 828747003226963980) (lf 6376087631) (lf 6376087631)) (lf 3178841)) (node (node (lf 837756402512576650) (lf 105565330604086) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 1130525562596212762) (lf 14161633475) (lf 14161633475)) (node (lf 8121098341) (lf 7010510433512864399392) (lf 8121098341) (lf 8121098341)) (lf 11543085067)) (node (node (lf 12013838499) (lf 126459138850916) (lf 12013838499) (lf 12013838499)) (node (lf 182524098199620) (lf 1130512369530224682) (lf 182524098199620) (lf 182524098199620)) (node (lf 1859763) (lf 999903583229689918) (lf 1859763) (lf 1859763)) (lf 819740897712504856))) (node (node (node (lf 9739988966106397196292) (lf 837755299711893532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449600047) (lf 8855464092651374805076) (lf 7449600047) (lf 7449600047)) (node (lf 14564384967) (lf 6493992579054663139336) (lf 14564384967) (lf 14564384967)) (lf 3227943)) (node (node (lf 12013707411) (lf 1117009263874179112) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 1130484879725854732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315872) (lf 7969786150348663422988) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391845)) (node (node (lf 720662262378037388) (lf 126456320278586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369609413) (lf 1103500666699710496) (lf 15369609413) (lf 15369609413)) (node (lf 16175177933) (lf 891813892295540772) (lf 16175177933) (lf 16175177933)) (lf 15033524320)) (node (node (lf 125355399856260) (lf 8486367065097252634678) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1103503966308384816) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 8781560015069509140550) (lf 16712130743) (lf 16712130743)) (lf 1008900880973791256)))) (node (node (node (node (lf 548875) (lf 1035944469373550616) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 7896161328929044070458) (lf 3288670245) (lf 3288670245)) (node (lf 1974479) (lf 1130522266477199422) (lf 1974479) (lf 1974479)) (lf 210014640521278)) (node (node (lf 95118293049477) (lf 1026915279751708712) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 1117015860944044122) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495457816) (lf 855785093397463048) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3506497)) (node (node (lf 14429905055) (lf 1117024657037197352) (lf 14429905055) (lf 14429905055)) (node (lf 105565935583390) (lf 1103512759985618956) (lf 105565935583390) (lf 105565935583390)) (node (lf 1099008066820260036) (lf 7453205263087864905748) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3449251)) (node (node (lf 1826975) (lf 131955086458956) (lf 1826975) (lf 1826975)) (node (lf 1630405) (lf 1103500666968145956) (lf 1630405) (lf 1630405)) (node (lf 131957436235982) (lf 8191210143922015158310) (lf 131957436235982) (lf 131957436235982)) (lf 1035933476740448320))) (node (node (node (lf 1089541) (lf 10469310492) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 8855473088855513284672) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 1130534361642156102) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 1187979) (lf 864791188308672552) (lf 1187979) (lf 1187979)) (node (lf 12416639155) (lf 1117024657037197418) (lf 12416639155) (lf 12416639155)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (lf 3457357)) (node (node (lf 50031738707987) (lf 837764095804915756) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624206496) (lf 1103472078994309146) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108016365720846534) (lf 6125039693076896153626) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 10469212171)) (node (node (lf 123708011454621) (lf 136353804124246) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979607107) (lf 1130514568285077542) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 891813893100847152) (lf 2056437) (lf 2056437)) (lf 7114276875))) (node (node (node (lf 11074117765) (lf 10469720092) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907596) (lf 8855401042256591503444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406084) (lf 6124985639985762959368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522841)) (node (node (lf 11879456909) (lf 1035933474257109032) (lf 11879456909) (lf 11879456909)) (node (lf 16644513974) (lf 1130507969201946632) (lf 16644513974) (lf 16644513974)) (node (lf 105784551419033653416149022) (lf 6051252709085342334988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440987)) (node (node (lf 15944730714125) (lf 12214550582) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021443) (lf 1103475377931894816) (lf 55531042021443) (lf 55531042021443)) (node (lf 1621357445350457384) (lf 972878685319921696) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 12482723851)) (node (node (lf 15235080355) (lf 15435907174) (lf 15235080355) (lf 15235080355)) (node (lf 14832738507) (lf 1130534359763107882) (lf 14832738507) (lf 14832738507)) (node (lf 2007269) (lf 999906881764573252) (lf 2007269) (lf 2007269)) (lf 327704))) (node (node (node (lf 9664798852) (lf 8855301932278463594524) (lf 9664798852) (lf 9664798852)) (node (lf 62125695672361) (lf 9150666041026793046100) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038151) (lf 8191093033839028895752) (lf 14967038151) (lf 14967038151)) (lf 3162411)) (node (node (lf 1728659) (lf 1035945568885194792) (lf 1728659) (lf 1728659)) (node (lf 532525) (lf 1103472078054785036) (lf 532525) (lf 532525)) (node (lf 15101321377) (lf 7453376395475658784780) (lf 15101321377) (lf 15101321377)) (lf 3391851)) (node (node (lf 990879889489035404) (lf 112163071557696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 1130534359092019232) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906480301) (lf 7453376408669798318116) (lf 15906480301) (lf 15906480301)) (lf 868363)) (node (node (lf 88858040197222780681601030) (lf 9150548930943806783542) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 138001461477438) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 8781650096957661364312) (lf 2039929) (lf 2039929)) (lf 14227767320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923970718318616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 1035930175722438714) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679505) (lf 1103490773510832196) (lf 1679505) (lf 1679505)) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 12885426216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 131948912394330) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 7969849198544423469064) (lf 136904298930391) (lf 136904298930391)) (lf 3342661)) (node (node (lf 14362787998) (lf 112161729380396) (lf 14362787998) (lf 14362787998)) (node (lf 4362592305) (lf 1103472078591655956) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820014244) (lf 6272640663966070390804) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3416479)) (node (node (lf 35736342732825) (lf 123159530176596) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630345) (lf 1103475378334548006) (lf 1630345) (lf 1630345)) (node (lf 202317723713584) (lf 8191327237512327004198) (lf 202317723713584) (lf 202317723713584)) (lf 1026932871938015243))) (node (node (node (lf 4630585349) (lf 1035913683047612444) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8265096220299510841420) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1130534361910591562) (lf 14430134419) (lf 14430134419)) (lf 3195149)) (node (node (lf 1695883) (lf 954865381221548072) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 1130488177992351752) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 85232590957989897410068490) (lf 7896161321232462676012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1103478676064174106) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 7969714100451206758426) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 102263909990440)) (node (node (lf 1008911880453079184) (lf 868442) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385788735498) (lf 1103512761730449446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 7453376415266868084784) (lf 2056439) (lf 2056439)) (lf 123152416636939))) (node (node (node (lf 13221798021) (lf 10469851164) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 116555346821204) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 6125012661583527231496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277083)) (node (node (lf 1187977) (lf 1035940071326973992) (lf 1187977) (lf 1187977)) (node (lf 3959775259) (lf 1130512367248523272) (lf 3959775259) (lf 3959775259)) (node (lf 1008928926440472734) (lf 7453205258689818394636) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293535)) (node (node (lf 121506840682651) (lf 136351656640566) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953940561512599404548) (lf 134702523744288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61030076801099) (lf 6494001601647080685604) (lf 61030076801099) (lf 61030076801099)) (lf 13690830859)) (node (node (lf 1351717) (lf 16643981418) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 1130507971886301232) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147479) (lf 972888582535184458) (lf 8121147479) (lf 8121147479)) (lf 6040125464))) (node (node (node (lf 352267) (lf 8265105201110486532124) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 1080981565830021206) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 7010510420318724866056) (lf 53332287348821) (lf 53332287348821)) (lf 3309867)) (node (node (lf 10182728842672787832836) (lf 7114276904) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738356244535) (lf 1130496974353940492) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 8781559983183671934988) (lf 1859683) (lf 1859683)) (lf 3211631)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1130496975964553252) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 8781623046772594769956) (lf 7584211051) (lf 7584211051)) (lf 16644137080)) (node (node (lf 127005875298467) (lf 7527136375461634375738) (lf 127005875298467) (lf 127005875298467)) (node (lf 1827023) (lf 134703731900490) (lf 1827023) (lf 1827023)) (lf 1121531563521802424) (lf 15301640216)))) (node (node (node (node (lf 1597573) (lf 123151745499160) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1035930175990972474) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843345) (lf 1103512763743715396) (lf 1843345) (lf 1843345)) (lf 3326211)) (node (node (lf 7527046286980775231620) (lf 737320) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 9150666047623862812768) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 8191246156226359771144) (lf 16711950553) (lf 16711950553)) (lf 3260743)) (node (node (lf 48929945329673) (lf 123156845821996) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047604256) (lf 1130500273425743892) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6912794663) (lf 8191102047635353419796) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 87045020344130017658339344) (lf 131955623329876) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1777801) (lf 134702523793446) (lf 1777801) (lf 1777801)) (node (lf 132507124990128) (lf 855785095679164458) (lf 132507124990128) (lf 132507124990128)) (lf 1026937272601968724))) (node (node (node (lf 2483200005) (lf 7084324429206577840156) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 8855473095452583051340) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522516036) (lf 1130534363252768862) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162383)) (node (node (lf 1140957193) (lf 102261695397928) (lf 1140957193) (lf 1140957193)) (node (lf 12819292327) (lf 1130493675550572552) (lf 12819292327) (lf 12819292327)) (node (lf 6510338139) (lf 8191020978444014092300) (lf 6510338139) (lf 6510338139)) (lf 3359063)) (node (node (lf 6862900449933387776138) (lf 8265105209906579554348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 1130507970409906202) (lf 15235326147) (lf 15235326147)) (node (lf 6913040425) (lf 972878684917268506) (lf 6913040425) (lf 6913040425)) (lf 126450682626059)) (node (node (lf 2885984291) (lf 126458870415456) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 138001058709546) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056419) (lf 882809992917844030) (lf 2056419) (lf 2056419)) (lf 1117019160754192486))) (node (node (node (lf 581639) (lf 7084387479601361141788) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 8486511196778003169364) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315822162) (lf 828750301493461000) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3277089)) (node (node (lf 1204243) (lf 1008922871206674472) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 1103503963624030216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122609909481630) (lf 7453250294686092181516) (lf 122609909481630) (lf 122609909481630)) (lf 3440993)) (node (node (lf 88521223348365) (lf 117660227125306) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 1103489671583268896) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 828759099465662500) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14362001419)) (node (node (lf 125905692565637) (lf 8486340043499488362550) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738445) (lf 1130512369932877872) (lf 14832738445) (lf 14832738445)) (node (lf 974903) (lf 7453376422963449479230) (lf 974903) (lf 974903)) (lf 131948911853592))) (node (node (node (lf 1400971) (lf 8486529180390187106332) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 8855446079352376918102) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 7305676339897124077576) (lf 53332287348761) (lf 53332287348761)) (lf 3244337)) (node (node (lf 85771907383428) (lf 1117015860944044072) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341815) (lf 1103486371706159116) (lf 4228341815) (lf 4228341815)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (lf 3408241)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504854511622) (lf 138001058660388) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076833839) (lf 855785095410728998) (lf 61030076833839) (lf 61030076833839)) (lf 1026922978950807610)) (node (node (lf 15436529831) (lf 8412580091001303466042) (lf 15436529831) (lf 15436529831)) (node (lf 16040714443) (lf 138003608961118) (lf 16040714443) (lf 16040714443)) (lf 2056413) (lf 16643981336))))) (node (node (node (node (node (lf 286725) (lf 963886874261880856) (lf 286725) (lf 286725)) (node (lf 3288670247) (lf 918836584605384762) (lf 3288670247) (lf 3288670247)) (node (lf 15101190349) (lf 1130512370872401982) (lf 15101190349) (lf 15101190349)) (lf 7449862207)) (node (node (lf 81000833945388945089052676) (lf 864785690750451752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281685164) (lf 1035951066443415642) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526963769369) (lf 7305703361494888349704) (lf 66526963769369) (lf 66526963769369)) (lf 3244351)) (node (node (lf 12282224787) (lf 1117019159478976552) (lf 12282224787) (lf 12282224787)) (node (lf 105015911309471) (lf 1130514566540247052) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778560549) (lf 6125039689778361270292) (lf 6778560549) (lf 6778560549)) (lf 3375481)) (node (node (lf 12819095707) (lf 123158993305676) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 1130512369127571492) (lf 127008023044291) (lf 127008023044291)) (node (lf 16108085478) (lf 999900283486847014) (lf 16108085478) (lf 16108085478)) (lf 105559156588555))) (node (node (node (lf 1597587) (lf 1035953265466703896) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 8265105220901695832128) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839167571) (lf 1130522267014070342) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 647199) (lf 16107044904) (lf 647199) (lf 647199)) (node (lf 1396180759832092722) (lf 1080990361923174502) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1558297154224209946) (lf 5903624713299868942348) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 50029725442067) (lf 136350985551916) (lf 50029725442067) (lf 50029725442067)) (node (lf 869299194036617376) (lf 1130525562193559572) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135805726941383) (lf 7969903248337021779988) (lf 135805726941383) (lf 135805726941383)) (lf 105557411430411)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (node (lf 50032947060803) (lf 1103490771497566246) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 8191327239711350259754) (lf 679987) (lf 679987)) (lf 123151745499147))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 8265105231896812109908) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 7969624018563054534664) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 3288604689) (lf 105559156588584) (lf 3288604689) (lf 3288604689)) (node (lf 12886417590) (lf 134702523547656) (lf 12886417590) (lf 12886417590)) (node (lf 6376087583) (lf 7305604284502109274124) (lf 6376087583) (lf 6376087583)) (lf 3277145)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1130534358689366042) (lf 15235375299) (lf 15235375299)) (node (lf 7584129065) (lf 828759099197227040) (lf 7584129065) (lf 7584129065)) (lf 11543863340)) (node (node (lf 15235063971) (lf 15301689444) (lf 15235063971) (lf 15235063971)) (node (lf 182524098199564) (lf 1130514568553513002) (lf 182524098199564) (lf 182524098199564)) (node (lf 1728691) (lf 1071961177267748926) (lf 1728691) (lf 1728691)) (lf 837755296490422296))) (node (node (node (lf 9740061023700435124228) (lf 864776896402423836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450033) (lf 9150611997831264501844) (lf 1450033) (lf 1450033)) (node (lf 16577667287) (lf 828752500516749320) (lf 16577667287) (lf 16577667287)) (lf 3260711)) (node (node (lf 14161191059) (lf 117653784674344) (lf 14161191059) (lf 14161191059)) (node (lf 532539) (lf 1130488178260787212) (lf 532539) (lf 532539)) (node (lf 193520556769312) (lf 855785093665898508) (lf 193520556769312) (lf 193520556769312)) (lf 3309929)) (node (node (lf 990879889489084564) (lf 12483117114) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369674949) (lf 1103503965234642976) (lf 15369674949) (lf 15369674949)) (node (lf 16175177901) (lf 972878685588357156) (lf 16175177901) (lf 16175177901)) (lf 15301640203)) (node (node (lf 1026915284114751620) (lf 864791191127326774) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1130525564072607792) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 8781650087062056714310) (lf 16577781975) (lf 16577781975)) (lf 1116987273641295896)))) (node (node (node (node (lf 286739) (lf 1080980466318344216) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 954865381624414266) (lf 2751766537) (lf 2751766537)) (node (lf 16175079631) (lf 1103503967247908926) (lf 16175079631) (lf 16175079631)) (lf 210014103650366)) (node (node (lf 112710479093893) (lf 1116987273641295912) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 1035953265466703962) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509781) (lf 909828288926007304) (lf 123709622509781) (lf 123709622509781)) (lf 3547567)) (node (node (lf 12215107730) (lf 100067101294636) (lf 12215107730) (lf 12215107730)) (node (lf 105565935550622) (lf 1130534357749841932) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820260004) (lf 7969714097152671875092) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506553)) (node (node (lf 14966841503) (lf 136353133035596) (lf 14966841503) (lf 14966841503)) (node (lf 14564253893) (lf 1130525563267301412) (lf 14564253893) (lf 14564253893)) (node (lf 16040902862) (lf 7453376409769309945894) (lf 16040902862) (lf 16040902862)) (lf 1080969471201902603))) (node (node (node (lf 872488965) (lf 837755296490520604) (lf 872488965) (lf 872488965)) (node (lf 3288703019) (lf 1080969471202246720) (lf 3288703019) (lf 3288703019)) (node (lf 14295916739) (lf 1103500669518282826) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 1302673) (lf 954863182198259752) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 1103458883646619656) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989)) (lf 3490125)) (node (node (lf 85231410240267290920763402) (lf 8855274919476792344620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115221553312) (lf 1130493676758532122) (lf 106115221553312) (lf 106115221553312)) (node (lf 1108016365720846502) (lf 828750302701420570) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 10470121500)) (node (node (lf 864779649745649808) (lf 15033172058) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99739700883462732043010058) (lf 1103500667102363686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 909828291610361904) (lf 2007267) (lf 2007267)) (lf 9329000538))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 9150548947436481200212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 7010429355525432049672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162395)) (node (node (lf 1187981) (lf 105560230330408) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 1103489669972656136) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025162959) (lf 6125039685380314759180) (lf 123710025162959) (lf 123710025162959)) (lf 3473755)) (node (node (lf 18143888187405) (lf 123157516910646) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1130496975696117792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621361843396968488) (lf 7453376406470775062560) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 12483387450)) (node (node (lf 12013887651) (lf 131956831289446) (lf 12013887651) (lf 12013887651)) (node (lf 15906480331) (lf 134702523875376) (lf 15906480331) (lf 15906480331)) (node (lf 2007253) (lf 909835988728627270) (lf 2007253) (lf 2007253)) (lf 105557411561496))) (node (node (node (lf 1138699) (lf 7896161312436369653788) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 1008923970718351446) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716439) (lf 8781388844198808289288) (lf 16577716439) (lf 16577716439)) (lf 3195179)) (node (node (lf 14161240211) (lf 1117010363385823272) (lf 14161240211) (lf 14161240211)) (node (lf 532509) (lf 1130493675819008012) (lf 532509) (lf 532509)) (node (lf 15101304993) (lf 7969885229540465754124) (lf 15101304993) (lf 15101304993)) (lf 3441003)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1103473179177041956) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080994217999302828) (lf 7969885242734605287460) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1138794)) (node (node (lf 88859811084653856798556166) (lf 1026920777310224438) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 134703329247300) (lf 7449862223) (lf 7449862223)) (lf 206716307161176) (lf 14362001432)))) (node (node (node (node (lf 1138821) (lf 1026938369496236056) (lf 1138821) (lf 1138821)) (node (lf 32438747488291) (lf 102261695660090) (lf 32438747488291) (lf 32438747488291)) (node (lf 15101173905) (lf 1130514570298343492) (lf 15101173905) (lf 15101173905)) (lf 3252619)) (node (node (lf 7526974222789667537028) (lf 13690830888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 136347495776346) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 8191210127429340741640) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 117659959279762) (lf 116559775957036) (lf 117659959279762) (lf 117659959279762)) (node (lf 4362592289) (lf 1130493676355878932) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 828753600833699860) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (node (lf 1777861) (lf 1130496976098770982) (lf 1777861) (lf 1777861)) (node (lf 16175194349) (lf 8781650069469870669862) (lf 16175194349) (lf 16175194349)) (lf 112157300195339))) (node (node (node (lf 1409392645) (lf 1116978477548240924) (lf 1409392645) (lf 1409392645)) (node (lf 3288702989) (lf 9150539935839179931724) (lf 3288702989) (lf 3288702989)) (node (lf 963886882651390098) (lf 1103503968992739416) (lf 963886882651390098) (lf 963886882651390098)) (lf 3244301)) (node (node (lf 1695903) (lf 102260621656104) (lf 1695903) (lf 1695903)) (node (lf 16577405111) (lf 1103469878763061256) (lf 16577405111) (lf 16577405111)) (node (lf 1008927826794610844) (lf 7305577262904345001996) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3473749)) (node (node (lf 102815008792731) (lf 8265096202707324796972) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 1130500273828397082) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 828753601236353050) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105562444922920)) (node (node (lf 1008911880453062800) (lf 16107044954) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 927853687049044106) (lf 1130534359494672422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 7969885249331675054128) (lf 2023651) (lf 2023651)) (lf 1080987063388209163))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259887) (lf 1080980466318393428) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 6272586614173472079880) (lf 1761367) (lf 1761367)) (lf 3293467)) (node (node (lf 11879587985) (lf 1117004865827602472) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 7969714092754625363980) (lf 123160269340830) (lf 123160269340830)) (lf 3318163)) (node (node (lf 86322065875085) (lf 105565599039546) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 138001058627616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61030076604459) (lf 828753601907441700) (lf 61030076604459) (lf 61030076604459)) (lf 13691347020)) (node (node (lf 55528357437477) (lf 136355548954736) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886871693) (lf 1103489672657010736) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 999910180299456586) (lf 8121147447) (lf 8121147447)) (lf 123151745089560))) (node (node (node (lf 614411) (lf 1008892084881145884) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 1117010363385856086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (lf 3326251)) (node (node (lf 83418980732527781374738436) (lf 136347495645224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592315) (lf 1103478675124649996) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 6051225691885624573972) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 4228112411) (lf 125357211287616) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 1103478676735262756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 828755801064947750) (lf 7584211047) (lf 7584211047)) (lf 1008906378532012043)) (node (node (lf 12215181474) (lf 7896071256936496496698) (lf 12215181474) (lf 12215181474)) (node (lf 1958095) (lf 138002266783818) (lf 1958095) (lf 1958095)) (lf 136905573990584) (lf 15435874328)))) (node (node (node (node (lf 1204363) (lf 7114276888) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8855473085556978401338) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1974417) (lf 1130534361507938372) (lf 1974417) (lf 1974417)) (lf 3350935)) (node (node (lf 253969) (lf 15033172008) (lf 253969) (lf 253969)) (node (lf 837769598262853778) (lf 1035953265735155812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117015867454570708) (lf 8781541966586139164680) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3293511)) (node (node (lf 48930482233353) (lf 125355869110316) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389105) (lf 134702523645972) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 855785094202769428) (lf 61029808136231) (lf 61029808136231)) (lf 3473791)) (node (node (lf 87046200935750735069642768) (lf 136353669906516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118760544960648) (lf 138001058676774) (lf 118760544960648) (lf 118760544960648)) (node (lf 974947) (lf 891813892698193962) (lf 974947) (lf 974947)) (lf 116555346771979))) (node (node (node (lf 4630683653) (lf 7527046286976412385308) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 9150621000632472748108) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 5460866824533992112136) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211535)) (node (node (lf 2214731789) (lf 1080966172666970152) (lf 2214731789) (lf 2214731789)) (node (lf 16577454263) (lf 1130494775062216712) (lf 16577454263) (lf 16577454263)) (node (lf 6510338135) (lf 8781316788803793485836) (lf 6510338135) (lf 6510338135)) (lf 3408215)) (node (node (lf 711654513434574986) (lf 1035922479141044268) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 1130511268944838682) (lf 13624729795) (lf 13624729795)) (node (lf 8121098343) (lf 7453376403172240179226) (lf 8121098343) (lf 8121098343)) (lf 126453166161960)) (node (node (lf 2886000675) (lf 15033253984) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 1130507971483648042) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 891817192172601406) (lf 2056403) (lf 2056403)) (lf 131948912394251))) (node (node (node (lf 1122313) (lf 7527109337371195686940) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 8855446078252865290324) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856315822150) (lf 7010483398720960593928) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3178789)) (node (node (lf 1812111379) (lf 1026937269984591912) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 1130525561388253192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 7969759128750899150860) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 121506840682645) (lf 12482986042) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311491) (lf 1130512368859136032) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 7969786163542802956324) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 737291)) (node (node (lf 94569074278532) (lf 9150422830154240180278) (lf 94569074278532) (lf 94569074278532)) (node (lf 15906480269) (lf 1130514568956166192) (lf 15906480269) (lf 15906480269)) (node (lf 7986667575) (lf 7453376426261984362564) (lf 7986667575) (lf 7986667575)) (lf 136347495235608))) (node (node (node (lf 1663115) (lf 1035913683316555804) (lf 1663115) (lf 1663115)) (node (lf 132504104607917) (lf 9150593984532266614870) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 7453250292487068925960) (lf 66526426882073) (lf 66526426882073)) (lf 3260721)) (node (node (lf 954848892909928580) (lf 1035953265466703912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 1130507969470382092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 7453178241490100633620) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 1319071) (lf 136352327729216) (lf 1319071) (lf 1319071)) (node (lf 98531217821735768159698950) (lf 1103486373316771876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 882806693175001126) (lf 7449960527) (lf 7449960527)) (lf 1035930178205564986)) (node (node (lf 26940786663461) (lf 8486367067296275890234) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 138004682702958) (lf 14966972615) (lf 14966972615)) (lf 2007277) (lf 954865381221548056))))))
set_option maxRecDepth 524288 in
private def p30334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2df65be88829edf2ccc2ab8b4296fb099c4848ead173e07fc1028b7d15923db60238f4a9c0f381c55a44c78256131c5a24f6b87ee163a7b4c0171e953d9e1fb80b89ecb094c12a8b969ec701147a54f4187d60f9c7a04f6181c63aa27afc1c103bd3a0605780b31d012c4e5898f5f15ca05245734f5f829e052c5884b1396262cac0a68aea9d2b062c74a4e77856239dc0364f4d84363ad60558eb50cdd19b6388866c9e6b3d3479a8af49ebb0fc41df4f5b87da0f8c79d83951dc5185e5e38a431789184602d82590156190430b86650c7a184433c85f91e023a3c150830b062615dc13d4ecf80fa17e41128229045606e47674f599c1630c27abc3bb1e760f0401780869eab06fc28f81f29ea7016c74781f10a3e2f127a8c7050cc93d3e0ff820515793d3611a823116e93d2e06a806c9e93196c7a3c7050c553d162ab8bac9e870fa41f68f41975a290c5d44f3f81b213c40da4f3d818a030474e8ab09e7701fc52183bb07a22c12553c519154d3ce606380c5157128ae515857711a13cde20881b49e6b08b45774f33975a147c6114f318e2618d2744ce8904ed3cbe1508e8e9e5b2cc45a1851f14862d02795c0cf1e53013404a4f2783163c7c5e5817900ee016c79380ab018a0e545604f2780b617e432086170cca07c415083109e4b1c4c3374eeb9dd61992791c1ad065d3c8602d8f009e3f0ffc77c4f1d975a2b5c78080c51c593c6e0b8814b0156021c78cc63d0e2218ca78bc0790086025278ac5f90aea2872789c5fd008601140b54e9d87e23a72771c3e907da308a30fc6a10156187c323461b8cc219a4308861b0c4e1a7c7714f118c8202aa787c0ab0c7a190430886170c4e1a6c771cee300cd3c3605583790c823c2e382869a9e1308fc1124f078cd21b5c34f4f0580b601745d44f03837208a2749cb691d262ff2780c1bf03dd3bfe28f833706fd3a7603c8e9c9dfb147c1bc4efb804a08a277cc46d09b93bde1f483ed1deb2f7c5218bdc9de7155c19b84a1076928b65218c28921328b42fc8909065e0af41854ef19682290c5a149098bf2060476648bf9212085445f4ee79dce02aa58bc06d008a011c58b4eef808a01b2776c07f1cf70fc405c4a2d8bf20abc73d48d1945e15ec51648cf919e15d44684eeb8e0a1902774c21115913b2e2de85b51d953b9e32282791dcb186c3404ee380120de2770c07300ea2cca76fc04d03bd3b7603c815d1d013a160558e850c4d3b6e15781f69db31bdc32a4ed783163b3276ac5f9039208a2769c5f9063e0abc1854ed185420c4c7644ecf84aa016c2fc80ab1d16190418986170616199415081ec9d9b0af41884ea59d4a1982765c3830a593b2613a8e2b03d93b1e38886609d8b3ab41974ec38e261942760c5fb0bf209341288ebd80fa3af275fc2511d7b070c1144ebb8e221a5a75cc0ab1d6f194475ac7130c7d3ace0c085f906460c32758c5f9028301ec0a04e839d06052c03c8b0e9d5f17e41884ead831617e415883109d5703240364ea9830e39b2753c0e1021d3a9638886268c931c4c3244ea3822a0e542384ea18bf23a7e03e82249d3b0f441dd4e2780fe389a74dc61b0cd13a66021806c9d2f1c6c376c7150dd93a56158810e83d319a4055861b0c8907860f0801b03d13a4e2fc82b106420c2a748c5f91d1b01ec7464e8f837e07b2746c0e902893a2e13a8e8981563a1e33c8e858e2218f2741c1470292052c5948b0f1d03012c04a4e7f87d60f9c73ecc2d148630d2734ce690bf239ee0c583109cf339cc5c94e778bf239d605783109ce707040fb4e71838207e2737c01d0052077a736c5f91cd701ec0a24e6985622ffa733c4730bdd399605b830c9cc7173c1b184b1089939860e581cd0b9117c62e5849b0be1188e35c85ef0c461c3a312c6250e2d397e0cb84e49cbb174c30646258c4a1c1c2f74e5b8bca172c16285f49cb3174c2f74e57838e00aa72ac5dd0c19394e2718e518d661c5436d4e4f885210fa726c4271c79392e2f185cb092e17c2381c7030b511ad638686b49c9303641974e478d621b2638c86c88c43172c2f842a78c421a0c1534e458d621af638c86bc9c8717e416f82e10536088a720c32d05070a0c05c4e3f83a2088a71ec5df08fa117271dc4e31c731c2c38686dc9c6f17342868603089938d6213843c838b07140e182e29c670b8c718c07d0386088a717c0d300d90ede19f83b6948701fc1fc833f077d28fe07080fc947b28f429c8545147d28f6521853b14790006003800104aa07bc716c2771c571984388867885c717e41714e2987fe063423684d4838f07140e385c89c4f0fec1df4e258bc6134a711c5f10bc2178c1c54e2181a205fc0d74e1f880602e270ec0e7086d386e1fa818309a938660688e1782fe06c270ac0d100d9384e7058e06836f038407f41b3836e02bc0d945f7893a17da708c5cb0bed0ede03f83f9076d383e27786049c1b13a43024e0795ae128456f44d780fe0ce470344d389ae02dc2694e0b830613b4704c3f509b1381e1e583f1076d381625a86048dcb1c543724e03895a1812700c3a9095137fe205841d017137f630587071bf71c6438b4df98baa11fc2f74df78b8616e453ec1f70a6529365268a5f08ee29f2526c47b090229326fac5d70bdd24c617782f1126137ce43682ed108137c62178431005537be25d842b0945) (ReplayFast.packedGroup 6 0x162c0b780b300b216f42da85f9018614cc1ba8a43203206e400781bf0452185c1f384a1015618fc32087130e0a1944332813505fa07c280cc59103d207bc1f386610e22166433c8fe117bd3a1e743827a9f033bf405b8a2b0b1e145c0bf818b031a05bc02c8f8516b63e04608807301863ffc80ac20903d13ffe1f383eb18123e865218c069dfb02dc515858b03163bf413082550b322f5277ec0b71456162c0c58ba104ae16645cd4a2b831628ac5d2cba504c609945d04ba5976e09846094a2ba03a05fc0c5818d1d2205bc05980590bf228ac5db8b4716da304c61e8e7f00e602ac31e87110c4e2e945e6822903862e4c1009014974b3a445a3807302de016473f80ab0c7e1c4c3378651016e02bc05982d7037e08641158e83025e04cc00284a1186a0eec1e08f1b1d3a2c3a515d01d031606347488a2b176630445a28ba517960b5c77e83e907da28b65168c309dfb2e945e581bf1d222d14039816f016e02cc02c80ab0c7e190438987050cde1a6c10f85571862290c1df8c2906623bf25d2ce91168a01cc0b780b7016601642fc82290052070c1df8b8f1862080401983e9204528ae80e818b1f4228ac5d29019204a3ffc10282011d7940960c586071f013ffe1f7816f00b201cc055863d0e2219e40c581e90c0e02cc2fc8bbf17aa0894115857704ed2e960c58e910c0e2cf2515c18b02fe3e8419683ef1d2205bc03a8ba516622cf45958b37037e081418c8a2a9f430fbc80e8e9102de02dc05980591ffe39dc59890251dc22ccc7b780ab0aae290c1df86411e5a3e845a050259d2205bc02c8fc71f7a2b9c5978071005e0804811c0ab204318f4388862700cd3ffe0bf818b1ffe181c5ad4fff87de40740b7805900e602ac5d2863d0e2218cc0c5860700e602cc2fc8bbf044a3f1c1158fff15fd40663038ba09eaf181c5df4ba587de40740b7805900e602ac32087050d3618f4388863302fe062c05b80b32032290c1dd83bf07820cc419c8e9d20422e948118b0502963d5a5d2c073174a2bcc01a814b010d408e02c8efca04301645a58efd16bd40662fc86072032302280dc5f920362d6a80fc557142d40760bf818b031a3a442fc80c3018a02f45958b5b16d22db45a98aeb1f8e3a745a7901b96c60b5c2ab84a1142d07a60f481eea033128480bc55705aa285a7d0c3310e0a3e8280ac03300cd404e1f483ed1fb1404605b858f0b16145c2c887158e2a07c2807c0b71f2940362ab8bbe9457098c02c80c5015618f432087110e0a19e4332827b03de16442b985171455402e12a80b70b1e162c28b859103de1c56715827a8e0308a45a745a98e2a1c042d448ab85ee22aa804c22b0431276617c89d893c317e44f082fd13f101ae02c806aa00f0164100803300c5401616b82fea0073d1c33e4f81816617e40dc81bf1f013ffe0178ffea003145c2c74fff829602127fecbcd1f7a2e4a7fdc58f17d13fe602c80649fef14ac6118ff588260eea7f9c07500e201dc57a8ff19d3a2f1a7f7cf9517753fb612e825317a93fae05b83e507d230a461e8fe98a56163a7f3c55718613f961328bcc9fc73efc2fd85910b3a14ac5e28bdd16be301c12e80c51fc30c6413d4b759f7e39cc5ba4e79854239e27efc51706f13f7628b81f89fb70fbc73f4eeb9dd607c24ecc5f905ee27627eccb6314862d7a7ebc645043219d636b86749d7b17e45bc8ebd17753f3e7e78b469f7b070c7de4fd5877e2e2a7e9c69b06ed3f460c6846302213f3e16b8bcc9f9b0efc5ef4fcb838609327e4c0e11d291a8634586a09f8f01e42fc823b044928fe0ae8a3e9e333c640554fc58386077a7e1c63f01553ade16b80ab1d6e04ba7e0cbbb05ae2f527dfc07d1da93ef62fc807d0472089a7ddcf4903393ee6157832c9db7070476d4f5f80a23d7a7dbc0e10316043a7d9c059017a3eca7dac16901f93ece04280651f633d1c31b4faf85ae08627d6c42b097612927d5c42908793ea62fc82e712cd3e4e7c980aa9d97160c7654fa79cda038c0b64f9180f617f42fc801900a201340a1814502fa05b27c6c5fb0bf208a41274e779d222c467c888a51f1a2cdc5888ab5040a2cec1598b30962339dc7b18b109f4b011470a4f8d9cee2c447c68fa3808a38ba7c6cf8d15693e8634d83789f1b22947c68f9105662cea31cc6750dae18e27cfc0cd04820a12794c079019a09047944f9d9d662cda73bcb3b1cee3e442fc896712f60bdc1588b3c9f1b08245984e779f22229459d82c50ff227547c68f9f156a2cec0788e771f3a3854717832c9f3f3e4459d88a50ff2046459582b3064a2cc41028b369f3b03c42fe85ad0b7e0154026845302d61fe44cd80f310a93e4e37b86429f2325447c982fd1f213e6e0578eee9f330cdc1bb4f9787ee3e562cc858a9c7338e42724f938bf2259a7c8c5f91f0a0c440c58f849f1f1c6c365c7150d953e362d685bd0bf6152428789c69cef2c441908b2b02322ad40238e769f1713947c4ce390bdd1c2e386870a9f0f19140554f859d222cf2760ceb31d813e0e7488b3a8d871b0c37087208d671c543594f8184522efa4f3c5f913ce28027bfc31f1675279e17e82f713cd3df629785330802162a7bdc1ad06593de613d85910b093dde2ed84bf0c193dd679d8c089ee730241f48c129ee300d40334e91830a3a4276ec0cb1db91c5e38c87171cb9)) (q (ReplayFast.packedGroup 6 0xbfc7878fbf14063a44770816f00b2062c77382d704ba02ac77e863f0e26194433789e7025e003c10f8ef3185230f45218fe69de70bfc7794f0f816e3e547ed8c291fd6210277ec1470e023efc17f8a0303163b9c12e82d71d223b840b78059015618fc389866f13ce3bf46148c3d16d2290c0a4814b18622c9c58585571d0208ac10e4efd9dce3bce25086071cf93b9e6038c11148612846044a038c2e12845e542ff9d221c047df8ee102de01644f38a0305fe2d1c5998ee704be02aa517cbbf04be304a17fc2ff1406279c74887011f7e3b840b7805903163fdc5df8c1304be02ac31f87130d4a28bc7798c08945f3a443808fbf1dc2280c0b7805905fe279c6098bbf04be02ac05b80b3145d3b9e50189e70e0202dc0598ee3145f28bc1df4b7587820eea315c1bd20110bfe3808fbf13ce0bfc3158bcc8d13181c5e542ff93ce2dd47718e910e023efc7708a0302de01645f680ab0c7e1c4c33782d70d12086411582fe8d13279c3808375037216f42da852d03f10bfe4f38b751dc60b5c74887011f7e3b84501816f00b22fb405586430dee1a241ba8279015e16f42da852d03fa0a14150831305fd3b8e3808fbf1d2239fe73b8f6f168d39e65838b0f09422ffe2ab83b497db09747f24b759406279c74887011f7e3b840b780b7016601641df8bed179a09945ba4bed94063a443808fbf1dc205bc02c825d16eb02ac517c6410e0a1a6c198802900b23f741bc4a0393ce0fb41f5818d1879279e8078278917f3b4c5fe427984f222fc0c58bd4917f1c0413c80b7016622fc77b8be90b163fa45ee83e51fea2f7a45fc7011f7e09e45dd825d1d222cdc16b8ee102de02dc02c80ab0c7e1c4c328866f117e2f745218bdf1fd22fa4467c557043e087400782f1025d0eb612e82d70022004c09a83ad043d22fe74887011f7e3b8413c8bbb04ba05bc02c80ab0c821c1434d80b7016622fc1bc8331066e3f3245fc0b70a2e14647fd427982fe09e22bcc211119d09e645f8257016e15e42c587010b1e14ac28b82791d223efc770816f01662d7c10888cf07ca3fd45b148cf80b23c3a45fc27902fe062c5ad457984f21c04484857913ce1c047df89091f0209e47488ee102de01642fc8a03117e02ac0bf864116562d3c196870505ae280434d8557119d22fe1f488be94073a443808fbf1dc205bc02c8b6d179a3f3c0c18c3d1cfe02ac31e86430e221bdc33c868905fe39e4105822d04e9279e380827912120c542bc48cf917e02dc05980590c0e15ec4f3818316c6290c1df88cf16bd279e05b80b300b230c452183bf1852233e1988378917f404c1f783ed030628b2420ca43186115e60bf8b5a84f31c0405b82790b16242442085790632164c609457984f21c0405b858b121206441968841117e3efc7c08e910bf617e44678579168e2f34494824b03821c040fb82b317fd15e674887011f7e3b840b780b7016601642bc8e8b0416280c0fb8b7513ce00a40e085571fa9280e74887011f7e3b840b780590af202ac32186f70d120a8417f857516220b5c1598bbc919f3a443808fbf1dc205bc02c8c130af22fb474548bf816e162c137826d117e233c60948bf84da09bc2fc88b304da09bc05b858b1d221c047df88cf1f9d21060c88701016e09e42c58909065a3efc2fc8841117e280c5178215179a2efc315c6070c5522fe7df85f9063209a445f8bbe90831c047df80b704f2162c4848f8103220cb4748816f00b217f42fd8ee706323b8c59e8081029605a412688409dcf3b842fc8ee7140628bc2bf8fcf18253b8e05b831918263b8c1f483ed1ee93b8e18c8e910e023efc770816f00b23a245f6c20b17d909e62fd82790b3919ee7718c2d07ca30d213ccefd04f219ec1169024a04f18f405550258e0206345c78a2b17f92df674e8c088cf71c0477e8fbf0c5706345e542798bf61c0405b858f0a563bf42c88e911f7e3b840b7805916fa093474e827917962f145e3818f04220f947c08e8884f317ec3808fbf16fa093474e80b70b1e14ac77e85911d223b840b7805904a618ac0c78ff704f20c645a08b4307ca3b9a315c701016e163c2958e911f7e3b840b78059042230a461883e51d1109e612987011f7e3bf42c88e911dc201647fb831905ae09e433e867b0e0a1c4c315866f0422086480cc00700cd2df677e819116fa0cb47fb83190422221a7fbc18d182124a618c82d712513bf638080b701663bf41f783e707d639fc7fb858e9dfb164477e4bed97da2e0277ece910e023efc770816f00b208440c58f8101563bf431e87110cf23f845f6ca2b17d93e067f68257177d3bf60558e890c7a1c4433c8fe1177e08b45c04e879d0e02aa515c2b31ce51c06748816f016e01640c6818b02fe28ac2c585911dfa1c045988b4b17422ecc7a08073018602ac31e87110cf23e045cd82111fc13e0605b8f9514551c06515817f031a02cc02c85f91f021c045b480c30412403c5f38319201606e40df822917951c0677e80b71456163c28b817f1d2205bc05980590bf208243808b2b01863bc47ec8229005206e41df81e900ee2d0a7eccee1166606fc0f44ef187ce0fac778470184123bf405b8a2b0b1e145c2c5817f02de016403990190e0240740f483e707d63f6280ec0c50b322d4a380c0b30bf206e40df8700a03301cc1048f811dfa02dc515858f0a2e) (ReplayFast.packedGroup 6 0x9e420184dd08ae01647cc837505ff3bcc5e3421d88063e52096c12d0ce208745218c2905fe2fb45c78c110c2205c47494611987a184412f83ed00e601640df86450a3e2df40f44b8f97da01cc0bb8b8e97db02f45f64b8f987a097c5218c2907da01fc02c80ab0c7a1c443198fef17ce3a741f88b7516150bfe0968671187a08745218c2907da01cc5e58b8f062a30440bb82fe971f39ec10e4b7d840a2f9a17fc07f05fd08760968671187a09e42de85b50bf230c410e80bb0186031405e8b6917ce2c2c759807918223f1c5e5855705ae02e41f98c290a5a146450e48bf976630f42de85b50bf230a429b84c78a3e287210ec12d0ce230f461883e9043a304418a8bcb0aae131c308cbb3117e2422263c12d0ce230f418a8bcb00e6048c2fc864517ce081430884c71179191613c85f916fa0c3218ac07304f201642fc807d1daa3a845d9822906220c3411582630372070c1508313171e08040f686690cc21b5c38886450cf202ac13a817117ce3acc5b4421d825a19c461e83e900e601640bb8265015618fc38986510cde0c547df8bcb0aae0b5c10e821f001e04ba18ac12d0ce230f41f4807302ee016413280ab0c7e1c4c3378bb3062a2f2c2ab82d7037e087a18ac671176604b461e83e900e605dc02c8265015640245f382050b260994055863d0e2219e418a827aa01301f431f87130c2618f438886330ce201cc02c85f91f8e08941148b0b045606e401783a79da602141d38127824e0052338d0090ce12dd61188b74a01301fc13c83f10776105405c4b7596ea3b4a7fdc51917513fd67568b9e9fd701fc7f54fef80fe09e47f5c3f11fcf036c05c4fe59d9a2efa609ce6918253c3e7568bbc983f01645db8be9183e08147b84e7b80fe09e405d8e7a9da700bc0444a03818603145018b628ce304b42508c351da62f1c12f8fdb02f201cc02c86710156030c0628b6317be3acc3038c088ce304b42508c351da62f1c12f82790bf2190438286651dce3024188830d054219c415e8bac9dcf181c61a4ed3825a128461a8fdb02f201cc76980c5017a2f7c7e38b069da701642fc807d1daa08a45d681c304c63b4a338c0591d1e08145fb831f17bd04b613c812d042f0ff47f5412d87ee085c618812d00e609e42fc858b0b322f9c31b8211179619c40b88b6901b21cd405c467184a60844062858f0a2e01647158c291fd22ecc0df8f0103d219941d587050ce2087a715c0c507ca15e2117c5850b2208bc7444bfd840a09ec7158e8e96fb0c7c5fe42ff80b217e476a82291766070c13082ff171d279e06280bd15f11a0606283eb0a3a15e210bc4a102f201cc13c80590bf2279c1fb858b0b1e16442cc85170c6e085c6048bc717be0c34062825304220c4c13d867d0d021c1436b86650c8a3c040558bad07d63fa46114a039d662f7a4f3c4a1025a09e41fb858b0b1e166428b863713ce085c3a5c27907ee162c2cc8637140602e45ef85fb0bf21d2a4f3c4a102f201cc30b89e70e020fac05e82570af11d2e03c8b07049a08c43a54a0397be2f1c17985fb0bf203640678b63065a24a6583824d0e2b08c449446378bf617e403e8225045202e40e18fe48c6b0ddc30ac4570221085e03f8f0f077504b6096821718223ab45fe421784f217ec2fc82d7179601f4112822903860fdc7f3412d84f201642fc84a1140604b47738311061a0a8415e831307ee3fc42c5858f148616442cc8517175a08245ef80c504aa1c52096ca03094204b4094812b00e609e402c837507d63fbc1fb8ff116fa302405e802f00fe0eec1df83c10662021c31b86350e0a1c4c30a863f002a085c0554ff187ee16f42da85f90622163c15e85329fdf09e41fb8ef3178e3fae03f83bb0b163c3e20c80b89407128413c85fb0bf20b5c7878a0300fa089411481c31fba308c1f98fe78b1602e42cc8fe5819e09427eec5f900fa08a401483fd077d3c3e16b84a104f20dd478780d907ee3bcc5e3807f01713c3e1f58375094201cc02c83f71de62f1c5a789e700fe0eec061802f07823c6c12b8fee9de70fdc2de85b500fa3b54771c5330b1d3b4e5c582ff81560804019902084f302dc7488279018a02f417f8b3715ce3a747ca8ee29d07162c7f4859917b90bfe0bf82fe97db3a745854b7d98222bfc2508b7c93cf2f2c57a84a11fe11c062cc8bba85ff09e406280c30e022d4c17f8ed316ad0bfe13c80c3017a2bac74e87011f7e2d3c17f8b6d203606345b442ff84f2030c05b901d0b1509e63808e91016e0bfc13c8b4114863fa4771427982fe09e2315c2d7026909e60c687011f7e18ac4f380b705fe2fb4734825f04f23b4c5de462b93ce1c0413c82ff1e1e3bcc7488fbf1dc205bc02c80ab031618fc38986a50cde1944770816f0c5604cc09880111f9a0b5c6038c1314862ffc604462b82de02bc05981471f9a3a0c3158c0716b6290c0a4814b18122c8457f855700960ecc1e080968c5717e416b862b142e290c7eac6071fcd3a0e5b68c131d060b5c1158135001e08627e6cbbf1eeb2f2c3038bcc8c8f191c0554ef382fe3bca10ec2d70aae0bc410e4efd987a128473e4ef3831a3bca740cfbf178a3fa45924bed97da097412f8c071fd2304a5f6cfbf177e2f147f48bec964b185c1f48bcc945f2fb4517462b828e2d7c0a4814b164a2c147948e810c562e1a779c70104f2))) (q (q (ReplayFast.packedGroup 6 0x1a6c60681d90cbe020c1fa817700e6016413c821d174a02ac32087050d3630340ec863d0e22196431384d909be382c2758f1f16be309c08f819f200e051c0a58b871e522c12606c27909ba115c02c8c0d2051020e7818f95206a05dc03980591e063e545d280ab00ca17e47f883751486020c81982d71faa285a819c279075b181c78a8bca810705dc0398059015618fc38986a50cde194403285f90e0239f406d82d7037e0eb41d7877b026608641e08083028e08ac04d8b0e9fe32e9403282790b7a16d42fc85371e6640cc28f8a91142a0b5c303857517963fc454950338c7e1c4c337865102ee019403990329e070fdc5d28f0307e63cca781c5bd0b6a0dd429b8f03206b2ecc3038bb69e0705dc0398059015619043828665016a01942fc90350a3e285416b82fd0c0e2f2c78181f2a06b05dc0398059015618fc389866f0ca20194819c70105ae40c60df902fa01e04ca815c07d01710eee03f83baa0030164055863d0e22189c033800703d13fc62fc807d044a3f9614080b89e6730a43038c2c9dc72e5c7e38af29d8b14745db4c0d86ea0ddc1be8331066e40b47998c34825b2bfc7e38bbe80cb09e409680650176030c05e8ee300f2049e1fa80b880cb01940968279024e3c7c7568bf28d2f09e42fc830d1c163b12093c065025a09e409381259e3e301a032c12d04f2400426e845709b2049c0398059024a3f9434b8c1312120fb45ea8c0d1d2609640b8811f015618f432087110e0a189c34d806500120dda34bc375025a09e409380730b1e1a5c28b8e0b042e3f4c7f88bd51fda38ac6044fe5824a0dd48008127025a01cc02c85bd0b6a17e47f28c130a6e0fb40ec90250d361c1432080ab02e204ac5058e0b1696147c10288ba981b13ac6064fe586ea400420b4e939c162d6a092c375025a09e480084dd024e01cc02c85f9024a3fac7058f95182619ec34b825f1fa602ac7498ecd18113f4e2fc81711d9a2d6a749c33708ae016432087051fa51a5e7df85f91fc904961ba9001024e04b4039827900b2105c60983ed2056076434d87050c8202ac0b881251c163fac5b14125824e0dd4800841718260fb403982792056016409681d90d361c1432080ab024a04ac0b886970e2218cc09185fd0bf20e8474988cf010200bc04383a910ca382c0b441d987da0dd413c84dd08ae01640ec8331066e40b4799837ca05b01fc1df502b84be098c5cb8f1580fa3f9a0ecc3ed03b1287e2fc8f15143d409612c826317353f8e78f8b5e824f04b409380c3017a3b8c03c80bb04f2400405c4ee39c162baa749c3750b7a16d42fc84170a6e382c5b18b6d1696155c2634a0b9c162d4a467ce0b169e3f1c5754783979a3f1c58744178b7a16d477143a38ca219bc4674127824e01fc749812c824f049c09682791fc6404c80d812d024e3f8c13c83e309b20b5c2fc83a30756282c3c184170171408618c8a00a0270b5c1ba83e50e9619ea7f1c12704ba05dc096807304f20164055863f0e26194433790131fc6233c80dcf1f18453f8e809812704ba01cc0bb8059015618f4388867905e604b480d902920423fa42c5858f204a2f7470582111fc540a613c901ca04b099c7415021825a09e480d84d9024e097403981770cbe06fc80e90150836161280ac0590a2e405280ecf1f1859406e1ff84031859404e093825d00e605dc02c80ab0c821c1434d863f0e260b5c09682792002137422b83770cde19440398011002604bc807c2f1043140061fa812c919f0b5c12e817700e6233a093c12d024e3c2603f8e9387f609e426c8ba988220eea093c12d04f218447848e9304ca05dc096807304f2016405586410e0a1a6c0938fbf178e4004322c33707ea076613c8059201d049e749826502ee04b47fe81270c8a04b40bb807303b2197e13c8f1f175107661328059015601f413c85f9044a08a411581b9038607641ff863683b318f4388865f17ba2e1c102803303b1191603e826500e605dc02c80ab0c821c1433285f906ea404c5d68f330c8a2f7a809c07300b202ac1d38fef1735403e26e845706ed3fbe03e863d0e22189c02c85f90452070c5b880330416019a1d3c33700b202ac32087050d3609e47f7412780fa01cc02c80ab025a09e42fc8fbd1f8e0894114822b0372049c57783a718452bbe1ff8fe6874f18fc38986130c7a1c44319807300b22e1c5828033074d049e0398059015618fc38986130c7a1c443198aef006640245d68af3066e049a804c0590a3e08040f44aef8c7e1c4c309863d0e2218cc039805917162bbc19b802f024f049c0424ffd84ca01cc0bb805901561904382869b04f22f1c5cb8ffd20033c7c5e24ffd84f2016419b8fef8a3e0dfc22b8f9987ea1372749c12d0c2209e47498f099e3e19ea749cbcd00fa3b545db82f3174a05dc0398059015618f438886270e022fa4102807d00b217e4033802f00662c3c7848b928e0319043828665179a01f476a8bb705e62e9413c80590bf23ff410081bb045207b401286718542043a308c17700e6016420186711f7e3fa42c58bc517da184434d87050c8202ac12b87008ce309e410e8b7d0ce23c7c5f6c2ff1de62f1217fc37507ca0bfa5bec25704c22e6a338c279043a100c0bb807300b202ac32087050d3619943088f1f200201642fc8ba9178a2f7403e8645845208140dc81ee8c23) (ReplayFast.packedGroup 6 0x189c0028e7c96e3099417a8065179a185c1d08ffd1fe12a4e03e80ab0c7a1c4433c85f9043a07a415081b913b2089c115827484cb2fdc039805905ea2e9405586410e0a199431f87130cde194431e87110c4e07641ba826515260b5c5d08c13040a147c7804a938b6a16f429b808300ca01cc2fc8a170ef604d40998a15001e037c0a3857b04322ca460f822b0462014c5878681819e0252132c5b505ea16f41ba8537174a2fdc0ec806500e601642fc826517422efc609820500fa147c54881e9037215d4113822b1d11099617a8bf700e601645d280ab03b209947f78b9684cb019417a85b50b7a0dd429b8bf700e601645d280ab0c821c14332863d0e2219e40ec85f9040a09945b8807d0d021644744827b0456276411382a1037207b2340c5b50b7a0dd429b8065152601cc02c80ab0c821c1434d81d9181a1a0461e4b7186ea17e45e68f530a3e0bf450a426585ea2fdc0398059174a02ac31f87130d4a07642fc80b507ea2dc4114826504492dc65e68f57171d2a4e28f8fa115250bd65fb81d9010601cc02c8bd105ea3fb4055863d0e22189c5b88e81980e2e84102838d1ee2300a5b8c07300b202ac31f87130cde19441fb81d900ca17e416b877b026a04cc0078147043208ac118822d16e2016405586410e0a199431e87110cf20814747901505f23de217ac3f7010609e417a8637177d0bd65fb83f703b2020c12b82f497ef05dc0b88e9302492dc65798f2b16e12f461ba83f7082d09960dc822b1fa90766041806504f217e40ec826517d224fc5ee8ef507e618dc80b8bba927f24245cd8be90b7a16d42fd85f906ea147c29b8a91142a23cc1008ebd0426155c10a8bdf127e3a74126426583b2020c039827900b217e41fb86370622163c5dd82a10a2e09947418b9b0d2e082412d8be702f20872132c27907ee163c2fc83110b7a16d41ba8533055e2f420ecc083200e07645ee83f317aa2fa47e98e8083b3020c5ea817700e601648038be904ca02ac32087050d3607647df8bf683b32fa476483f503b1401e0418bd502ee0fdc8038fbf17ee3a0a803c08307ee2f540bb806500e609e402c8b7d173602ac31f87130ca219bc31b8bbb1f8240c25fbcbf717753fd61028ff4813b155c10488f4800b019c0398059015618fc38986a50ca201940168009000a001c01783af02623f5458783c1028e08ac04e4fd580e6016405586410e0a199403282051d1607b415089d89fa709e477c42f585ea09e431b4fa18aea2a42764cbd517d23a063038be697ef01cc02c80831fda02ac32087050d3618fc38986510426019413c8fc1026a0374008863485eb01cc02c80ab0c821c14332863f0e26194431e87110cf2189c0328b97177e081480080670a2e00140038585026a07b42c882f504f52a5654a857b15251ebe5d290251cd118ae05a85f9045208940dc822b1d91020e032827904ce020c7df862b07c62fdc7408e831f42304c06d80b90afe1eba7d0cfdb00ca09e42fc864505ae2ea43bd8aee97ef0f8c1ba8feb1f2a19ea315c08304f218ac0bb8fd31d66382c092462b810609e42fc8ecd0c56020c7df826700ca09e47758e831faa2fdc7d090069fab304c06d8feb1fa93e862fc8fa0a00f3d5c5e64eeb87ea0fdc3d48eeb1fe3181c3224eeb87e6301a3d4c3f707e630b2380c3f3178918ae04182790bf23b340418fbf00ca01cc13c80590f523e5451780ab0c7e1c4c3528eeb0c5601cc02c80831f7e1ea47ca8a2f0156019413c85f90e023e8616b877b1fcd1ea60418fbf00e601643d483f7145e02ac7d083f518213e8631f87130d4a0fdc0418fbf07ea2e3a3d4c0831f7e0194039827900b20fdc51780ab0c7e1c4c35287a91dd72efc6098feb16be30223d4c07300b202ac31f87130cde1944032870105ae1ea2380c6070e012fde7df806504f217e432284dd20523fac5f982d7142e1dec2ab8aef18452fce2368bc48c8b17e46148bcb187a290c16b901f186118ae32087050d3618fc38986a50ca2020c7df806500e609e402c8b8f09ba115c7f583770c8a00443154b8f80ca01cc61e8bcb171e30c45afc33717fd191632087050d363efc3228bc68f5304cc09a800f201d04960bb81791821020e13c8083024a2d7c7348fdb07d23fac33d8f1f18610496041827900ca04943d480db1fd63e5405c8bad1cd201f43d78557172d1ea60418065024a3e5473485f904f20c3418f87a917e6290c06d8bf7017201f43d7855717791ea6092808304f201942de85b506ea105c73485370a3e1ea47f3412581063acc77583f502493bae04185f904f20c3418f8eeb07e62fca18ac31517952d5e13c85f9061a0c7c7598b569dd70fdc0418e690bf209e4186831f173e09e404185f906220a84039805904c6147c104821d9dd602aa092c17902e22da2041c06504f2020c06d812507c63e547b988411f41049604180db00ca09e410e8c1107ea3e544208124843b020c06d806504f205e410e8f95182621046038a431fab302405c8f0380fa40343d7484198262e842de85b506ea147c29b87a9017108760418ba100e601641f883f307ee30246038ba518260cdc28f8f0c810709e40418841043a309e78f8ba987c609e426c867b170f01fc5d4484196be3f6c61e83ed07d221047994b5f87c63e52041c17700e6016404183f5043a2e9405586410e0a)) (q (ReplayFast.packedGroup 6 0xeb60028e7704f22d1c7f58f6e874b00141fa80b51cee09e42fc83a50f520eb40a28025045215fe38085571fd60fcc61143ad87e62d021d2c2791fd600140308f97174a3a441f180b5000a39dc2fc8b4716622d0c7b780771f7a3f1c1148b2f15ce06e405e900885ff2f3428f8b96842b09845cb41d980f63ac40a280e30172033406b816c813b0ddc041cebb0c4d019600282790bf22cf45df807b1df60512030c17b1d222d12002c27900ca001405d80c500c2020c4f380791d3a280c7b38e69121224fc5cd8bdd07e618dc04e8bba8107018400280c316ad018600280c50186076417f821504f201940ec8feb0106304c604855711ea0194002821503b2020c60982791fd630242ab8061103d0c565d08c130b7a16d429b8c070a3e2a42041c5f900ca020c10ac005018a0764061821505ff282c7644215800a02f40ec80c30f06233c09682151f7e1a2210ac005017a3b8c06188cf03b21e0c13c83ad00ca07642de85b507e614dc799851f152215d42068a9483b30fdc7ca8005018a09e42fc806503b22f54041c2d7116e001403285f900c2200a002c06504f2020c00283e301520bfc1d28e6912120c541f68f430c6e2c941028214874b0bfc00283e30106019413c805f0bf20c34188858b06260a842c883a5042e1ebc157832f01b2382c05c857f1dd21cea3d7c0a90d2e15fc3088f411765184602c8bfc8aff2f7c1f38be6874b09e41328217178e0f9c34b8bca85ff001404180650bf20bfc1d28fdb062a184416b8a170afe30f4705832d16da1d2e18c89f88c2300141d28fdb1ee630445218ba8874b0bfc00283e304f218447f48217074a301c1f28c08874b0f8c2c58279042e01942fc82d70e96285c3bd83a5017210645034611800a0f8c13c87af0c223ffc6088ef9180d18463d7861105fe020c03282790bf20b5c4ec8e0b065a27e418c8fe293b327642fc806505fe0b5c3088bb3040a22da4ecc0050c223d0410282ff05ae17e403288b68f5f184417f800507c609e41f283eb0f5e30446048b8709b11ebe00283eb07ca020c03282d70f5e3c2480947af842617ec2fc8c311d3a09345858681846224aa308c083000a09e43088bdd1dea0f9c78f8be68cbf27644f04611800a020c1f283eb17be3c245f342ff800a020c032827905fe3f6c18a861107da0fa46138a2c8c2f0c644f0461198262f3461e807d1daa382c5db832d16da081418c88c6862b3bdc5f442ff800a020c13c8265177e0bfc30b83a107ce18445e542ff87d60bfc7848bca84cb0f8c31b41d98c6e2eea002c08300ca076400282651cd224243d783151fea085602c805f0b7a16d42fc88b711ea15ec10a85570aea23cc78e8a430a6d0c56041800504ca24243d78e6903b2019413c85bd0b6a0c5431b8b97040a23d42bd88f30a6e0dd47938616862b0014041826512121ebc734807300b20fd432f80ab02f20c5232fc279000a17e418882a1061a0c4c0ec808304ca24243d78f0f1fde18ae02c82050c55099600281d90106019413c805f0bf20c3418883f704ca0abc1978ee90e76036405c4265800a020c13c85f903b20994129865f07ee162c2c8830d062601cc02c8697176608440bc8e868cbf0764132825304f200142fc857986220a84186831300b2081474786610e2219e413d83b38b220bd61fb858a84cb09e400285f906220af40ec8279010600141fb86370422163c28b8217178e16f42da8b970a663d94793400583b2020c032807304f201645fb80051f7e3e04055863f0e26194433786a504ca0bd42bc865f1826301c5218c091e06155c5ff83b30022004c1e081310436051c115823115fe033c04d465f9dd63e045fb80730bf20b5c50b877b026a04cc00780df028e08641158231045a3cec32f86070aae406c322457985ea09945fb807300b2076404180051f7e3e04055863f0e261a9431e87110c6601942bc8c1316be302403f8e9d07e22dd457f457985ea09945fb807300b2076404180051f7e3e0405586410e0a1a6c31f87130d4a19bc328806504f217e416b8a170ef604d40998011001e037c0a38219045608c411685790cbe181c2bd8b8f06fe115c26e465f96522c3c5c980510d0115e62fc806505ae1dec03980b107ea0fc45c78e790c0e0254594805117250bd613280051f7e019413c8bcd177e2ef417a8eeb0af213747f84579979a01945f98ff085eb00147df8bbf04ca2f345fb807300b207640418f81015618fc38986a500ca0acc4ec89e1065a382c3038b8e84cb2fdc039805903b2020c0028fbf1f0202ac31f87130cde194413282f507ee163c7f485170af2301a17ac06500e609e42fc82d70ef604d4007821904620fdc10b858f01721d2c28b80cf1fd238ac58242659f7e0fdc2c78fe90a2e15e45e2400597ee0764032807300b20bd45d280ab0c7e190438987050ca219bc352866504ca001432f8c071826290c6048bff066a0e34601465f80ca084c7758ba517ee01cc2fc82d7142e04d4007821904623cec32f8f45176d197e5fb807300ca0b5c09a80dd04f2016410286711d1d00161328bf700e6016417a8ba5015618f4388862703b23a0413282f5000a2edc32f8607176500161328bf700e6016417a8ba5015618f4388867903b201941028b7100fa2a4c00285f90af615dc50b82f704f500160ec820500e60164055863d0e22) (ReplayFast.packedGroup 6 0x4b604f827918122e8405b84171826301c28f85b50b7a14dc2fe817f1fee2d6c25083150aae2efc0968fc7029605a443c4279813e09e405b84170c6b30d40c68607186109e604f80b7082e02cc2fc818d0c5609e431a8fcc813f18dc002809f1599198606d83f30171027e04f807d0bf218d631a82288c6f027c03e86370c97036c09346379f2e17e404f807d045218ac31ac0d3045d18ae0028ae1077f181c56f422f803601b2095cf190111027e2de85b50bf2027c1178e7f02ee04946048ba1177e304c78f85570a6e301c18a851f02562872117c3bf167a08bc03043bf824a08be78f822e85ff00141ca8acc813f027c7cb8e7f05fe0efc1ca82168aff052c58744c7842a38821dfc5b50b7a14dc10b80d30bf20efc6048ba1180e304c420851f0aae2874094887f1e2601b21dfc5b50b7a14dc16b83bf175a308c61a851f0c0e287c618841b09b10efe16b85b50b7a14dc2fc827909b20efc2ab8a1d0a363fea1dfc5b50b7a14dc2fc8bb7185a147450a8a1d07521044504427985ae09e42ab8607117d09e62da85bd0a6e30b461e84a104f10bfe04f8f9707ea0fcc17f8c09074b3b9c61842ff85fe304461e82d70aae22fa17fc5b50b7a14dc2508eeb04f20c542ab8c1284f317e416b86071d8a285210bc0050b7a16d42fc8abf159a2b5c57082d70aae285c7038f1f0a6e131c56a4145828a043a10acf131c29051600c8e14801f19bc32884a1000a2b3416b800f205d027e7cb809f1c163f3204fcbc71f2e2f341f48b9700b6001456080d3013e3b845a78145042a02ac05f8e9915e908565e683e9172e016c32087050d363f3478f84dd178a115c19b82ff06fd05165e683f51eae2f2a052c0431d55027e04f825d04b62e8204fc215177d019610c800f801e06fc09a8bad09422eca002c5f904f201947668e91074a01fc0a28217013e0294032800504f217e45988b370afe2ccc186831104520c4c15080290c560efa2bfc145000a2cdc5988205074a290c5a083a1042e029c04f80a500ca01642bf8e691e5a186c780457f842e027c052806504f217e41fe830d0622162c18982a10b2218421d2ce91074915e637b864a874b051410b809f014a0194002827900b217e45988b37040a0e9403e8ea1045208ac186831103723b421d2c005042e027c052806504f217e42bf8579166508be2018416842f019410b8e7b045e09e42fc8ecc845f3a4410b81451486019400280590b7a16d45988b41166e081412a83a51cd214dc1f6851f1fb21cf4767421780ca09e42fc8ecd042e3a4406280c300ca00147ce8b2a842f085c74885f900ca09e41868005166209547bf8b36842f3a440a28065000a2cdc5a18b31042e0f9c34b8b44842f08140028b4300ee019413c80590bf202ac767864116661c143328f2f06210516032800504f217e4186831f1f05019600280651f0902761f183e51fd2301a032c065000a09e4117809d1f7e076410b814502e601841fd84d91d2213b45954145948601fc00282790bf218d40a28b408c6b001413c80591d222cdc7708b47018a0fb405586410e0a1a6c1f8902d004e0cc431a409d845e290c032800504f2016431b809f014e01841fd84dd205a115c19883391d222cfc59b8b41166200d4102809d00cd18de1178a43000a18dc7488b408c6f0194117807f04f217e431b8145828a009c7ae463796fa0e941d0800500b22d1c59b8b311e5a0fb406282052002186c00581ee874b290c002827900b20ff47ee902d004e0ce47368b3f166e2d045988b33006a031410280670c4e1c44330851d1e0108be1178637074a08bc0328ba51d22001413c8b470afe2cdc5a18b41166201dc1f4867b1e3e018233dc0c500b202ac31e86410e221c143138665040a031403e85f91df609e402c810f054240640f643a5845e0e9431bcfbf1d2215fa1d6c31903390e9e5ef8bbb0aae2fa21d2c22f00ca2e9474883750cf600145a38b4316620e9403b8005166e03141d38700845f001413c85f907ee0eb41178fe9168201ec75881450172038c31b422f875a0fdc03282790bf208bc03d8eb1028a038c344473b910e0bdc442468984f202e431bc5fd0d1108be5be800504f22d0c5a08b311df2001413c8637166606fc03b8b37040a031402c8061168a3bc480a822e875b0fdc13c85fd0bf20eb403d8eb1028a038c05c868981b2033c0b643ad87ee01940028b371686095c03b858f0a2e38ac1d2c17300c2382c59541d99fda3e045dd4065800a39dc13c85f91f2e076459e8c1300f6051401380650aae3d74604406580ca07667cb8279074a1a247df81d907591a261d2800504f217e4344873b00fe290c1df8b41004e051239dc6891f2e0e9413c81d9000a09e45a08b470afe01f457787008d133e5c5d283a5000a09e402c85f90d12137422b873b074201fc1df8029004e0cc47368b4716623cb41f6837f0d3e1b5c3348229000a016459982091e011cee1d282790d12137422b8f97174a3a441ba867b000a01645a38b31168615fc28f83371f7a0dfc597869f0376080436b866903dd1a267cb83a5000a09e4344807f077e009c7368b470e03181c5a246899f2e0e9413c81d904f23c542bf41d98bfa17e40ec457f800a39fa1d2c0051cee09e41d28fbf0d1215fc3d446899f2e3efc1d685f9016a09e40a2802503f216f42da83750a59)))) (q (q (q (ReplayFast.packedGroup 6 0x2e4c0bf8e21037607fc0da814703da137c33486d70cae1b5409884cd01ba185210bc219001e027c5be817700e60014189821715ae2eb45ef8c31025a016c7ed8b8b03fe09ac0528b06842f027c10c800f00ca085c1128645062b00141df426b846a03047454217842e0c4c5be817700e600145708c3d025a3f6c13580a5161d09ae5c980c1046a09aa10bc07d000a17e456280d1025a085c132c01b00863e341134217800a01b4562406580ca05fc10c4065813e003c10c8265098a086418a800f013e17e47e6821705ae155c0328a16862b027c10c8265001e0c547e644c5800a17ec2fc8ae1179a3f3c61e812d0942092c5c9822d125509963bd8bba8433003c10c863504320634132426b976e2e4c02d81ff1d15099626286888433027c0078b7d02ee01cc002821915ae2eb45ef8c3516c6016c18c80c704ca01f47738c31044a02041fa84d90b0a197437b86431eb602aa132cbdf16c60c640028ad7065a2f1c10a82d700f20324093826a8433027c007821904ca13141128637000a029455c463780fa2df40bb8073000a0c640638637176e2afc7a183f509b2161432e86f70c8602ac78f8f048c6f031c18c807d02ee01cc02d863707d202ac31e87110cb219441fa858509b119460bb8073018e016c1f480ab0c821c1434d800507ea137422b8f1f1dfe2b5231bc05b018e0c6403e817700e6001457083f509b2161432e86f70c8602ac1f2901c8b0b137c06480430342051c2088096898b027c0078225014a18aa132c783044b01f42fd85f91d7e089210cc09f065a003c1328689074e086403c80c9024d086604f800f065a09942fe85fb0bf209340b484c504321a2404f832d16fa0fd426c84df0e0113162fd824d0bf22d3c57a8319029620f4174885c874f00142fc8ae115822ae42ab82d7204109965be85f9074e2e6c5dd8fc117d21e04500860705f20e8c5f387130cc63c7c7aa8bdc801f003c0bf8264801f17ec04f800f00fa17e411282290386094413280cb1ecd099604f800f00fa17e411481c3037216f42da8265016e163c2c284c5000a2afc55c8f391e9e016c18c900a8b0b00142de85b5098a2b12132c5fb00fa17e411282290386094400d822b04ca2df40bb80730b0a3aac0028abf15723ce47a7805b06323a2a2c2c005158a03247b3400f813e003c2c28bad02fe2f1c0df805b17be2d8c18c80c7040e402a2c2c00f02fe003c0c68688898b0e54299421996961c54579400f813e2df40bb8073000a003c56b8bad178e016c0df82d70b0a19145e38bdf0bf617e41268b070462030449582190cde1c4c31f80ab098a3d622c2cbc705ae001456b8bdf065a2d8c18c826b08061364138c5bd0b6a0e5420d858484d717e44fc85fd1862130c25e89f713f6124c2794215978e2f7c2fd85f91251003e04f874b1c1608543bd83150c8a003a032c77b05ae03647058b7d02ee01cc2508bb300b60194389863f0cc61a1413580ab0c6e194413882f91d1d194616b80d90bf228041d48f3713e918de1ce8e0b16fa05dc2da85bf062640141508ea284d7382c1f283951851019603986510cde18dc032400f85ae382c04f8b7d02ee01cc00285f9157e381c56f805b037e0f9c00787130c7e198c34280ab04d6197c4fc82a104e23a3a135c2d702ee01cc2fc8313200a0a8408780dd026a195437b8673043209ac45b431585ae027c5be817700e617ec2fc824d0d020c5411880c112561d2449684a107562ecc05581bf1fad1a0600285f91c0e1a04558477b85ae036470580050bf617e42df8ac517ce12843bd812d04962de4495823315f2010c04c8edd07320e747318b1d17b22f8c21d8a0e842b382c5be8177000a2b045dd8b971796016c1f384a10c8a00145608e0b179603640398af5018202ac32186f70da608540d884df09e213345e48459072a2f123a5c3f7013e17e4196874b172e2e6c5a582d7063228044fc83a9094227d45d9841109b11d2e04f832d07ee2df434484d909be1c043a582d70f52029400285f915720c6450089f9075210444fa47a9813e1a245be832d07ee136426f87010f0700140528ac48e9700140528ac08e03016c0bb80730bfa17ec2fc824d02d21cf416b81bf0e961c043c18aeb04620304496821907563ad23c1c78305ae1c042fe85fb0bf20c6450083a913ea0e641f04783800a17e455c871515611d2e16b805b00e600142fc8ac516a62be406a80bf029620ec432886304660ea41d58f1b006e2c5a39ec17700e62eec57a8b4f0296030418c81a110d6219c32e83ab1f251a5e32180aa8d13027c196867b014a17f42fd85f9049a05a434482d70d2e1c042508b690e2a2c2a380c5f913f224ac18c823115d51a5e2fc8b5315f22f9c0a584a110c51a265dd8af5169e2f2c0a583190942219a33dc0050bf22b045628ab91c0e0b5c3a545858a661612322c0431c2918de1158f171dba051c59380df025d0c562fd824d0bf22be458584a112563cd4096c0471c29027e2fc809f016605bc0968b3d16862cc403b805b04c23e5c73f8b471f7a3f1c11283e9165e2b9c1158039062a04ac05f817f16550c560028ab507860e6459f412d862a00145668395025915fe0238e2e882f010c71743159f2e04b404f818d072a18aa13cc5f91eea0b5c13c86450c0e218c2bf8b6c84f317e42508efd16d22c2c2ab814b10c9) (ReplayFast.packedGroup 6 0x184e3098014874f01640b880c5023208140188149074d0e8e0b883a28c7b17842f8463780fa38fa04cc0790131143e2e6850e877301fc1dc43bd80fe0ef2114c07d0451088e03e8222844f01f411342df8bf20b7a227c5cf089d025e03c8096812b01e404a409b80f2026a286c5cd0a1914562e685148a23173428845138b9a144a22ac5cf08a911462e78450889b173c22644538b9e114a2f9c5cb0be517d62e585f485cb17e417242e18bf20b8216ec5f905b904fe03d813e827b01ec09e414380f6050a31ac5e10c4118ae0028ae08c2f001456f4585800a2b6a263c005158913160028abe877f001455a43b387be18121d5c11f033d0e9e7dd8062874b05fc75343a380e6037c0a4812e86370f7c707431582fe043a17fc2ff0296052465c42ff99aa0534686427984ae031c18c8274828b05fc0a2427189da386a135c4f103650996130805b02ee401474786650e0a1a1a10cc4bf12750856388864e83b300940fb409d80e2030411a803901090196013837280c30014564400f9d22003c0308065013a2cec0028ab501a201b400c8216813b2cf45958b3706320cb40028ab51eda2cdc7df8b330bf62cbc125822d041a221a032c061001e3efc7cb8e7e80c30274007806500c22f540028acd01a23efc5df8c090bfa17ec096806d1702092c02280431e2601241168b2115fe07646014061800a2b340688fbf0bf6018204ec065042a0274263421782fe0acc087409d842a003c03280d1013a0ca4036801b04c9085610b82d7013a01940078fbf000a17ec2fc8ac5042a086413588b713f209a44958ac91456092a135c0051c250866007832904ca006c7df8219019601e40028ac50bf617e413281c1157a092c11680951256069470f8e0684cb0acc0fb4219800a2b142fd824d1c161a0210bc065001e3efc04e8005158203445e38bbb0bfa17ec096806d049601140218f1300922c6457a8f35178207661f0814d078620fa04ec065001e3efc2fd80d71f2e0854030c12d00c2035c14481d9013908560028ae11c160c520ecc01b002e07e476580ab82fe02e204fc02906e5027606b806c80cb003c7df8ee1013e08546048bbf00ca304c2ab8c1317aa001456685bd0b6a17ec1ca859d0a5a301c2c98aa680cb2f545ad80c702e23efc0ec8065013a301c02e833701561904382869b07ee3f7c2c74215813e0cb40078fbf000a085c56b8b63014a085210bc00f013e0cb4132821904d60cb47df81d9179a0e547df8bbb169e0c643038bcb07ea031c1f481771dc22f1402e80ab0c7a1c4432c827100f2161410b427187d23b840bb8bbb169e031c02e80ab0c821c1434d83370632181c5e585fd02d22bd439e814b09be21ac269857b08ae0dfa10cc00f013e0cb413281771f7e0764770806507ee163c28b821904d70b5c7a585fd0bf617e402280431e26012458983e110c621941d4885e84332eec5a78bed178a031c10c42659f7e00142fc8ac1158a2ae433d82d7074e0c642018a0113f2162c1d4841313e9027e0078fbf000a16b42de85b50bf63e5c04f8acd18122efc6098557072a301c29681f90a3207041cc8b810a1e300c2838a9e813f3e5c0078fbf000a16b42de85b50bf617e404f8ad7178e30d416b8395184614b40fc851903820e645c5850f182e141c50c409f9f2e027c0078fbf1dc216f42da8265072a14b40fc8021031a192a132c1771f7e28bc00285ad0b7a17ec2fc8ae115822ae41f4855705ae1e041d187130c7e1a6437a80ab017602fc558826515aa09ac2c885810a2e07e41c681c115a2143455e8507143509ae0028fbf15820b5c2ab85f9144216b42de85fb117a0a242a382410a1e286a132c3e9066e09942c885190b0109962fc8781144215dc1bc421980ba0cdc786409f801e3efc7708005024a027c5668c09177e2d6c60880d307ce12847cb8c13145e155c3d582ff180e2d7c35287130c7e02ac05f8e9915fd027e04f8c311f2e3b9a04fc00f1f2e18ac0698fbf0bfa16f42da841702d209e41ba852d045e07e2032c4011fd1018674c824e801f01947058065001e2d0c03b809f167a2cc45be8061166e001455a85fb0bf204b41328b2f1666092c0ff822d0e75018659e8061166e016c5a28ef1000a2ad4189812d165e07fc13580a515cd01960078b3100b62d0c03b809f167a2df459b8b110bf20cb459581730632031c03282191cfe2d1c03e83e9015618f43888679040e3a2c7f0822b0ae6089c0dc81e88433031c59e83191662016c588821907ca0eac5a08617040e0a848088f1e843301dc1d980c702e6016c055863d0e2219e41038fe080cb027c0078b3d16622df459b8b2b018e2d0c03b817300b62d1477880ab0c7a1c4433c82071fc2164417a8593168d003e04f800f181201940c88e93174230442508bd5000a2b340968b8103fe09945ea8b810bf62efc125822d11110196007809f18120cb45ad806518262f542de85b50bf61674297859306362342032cba1000a2b34032840304e2085e0c684d880cb2d6c0b88005159a01cc60883e700ca0e547794065800a2b345ea80c700b6095405586410e0a19945df82071e0214741ca8c06801f0864705800f074a085c10c800f013e00141df80650c0e2b7c132c0d100fa17e4096826500d90efe5be817700e600145708be9176e30f4068805b1fb6128432f812d0542)) (q (ReplayFast.packedGroup 6 0x39840fb43b18762160432786a8826b128409a4bff88662ff61a385c883e7096c0f94bf78cbe1b3a5f9c7f510a203cc4cb4bed8222007c05c4be98bf218125f3c42d0bd6172236ac6d5073d2f7e24d8e628b4b12f45ef85a50b422f8e2ad8e970c112f7e25e8af317a12f76301816902ce012c04c4bd989f614325eac5eb08e12f4625e84a2979b15cc27c855a979715b4049824c97930d6c1b5802a80cb00640324bc78a961cca3bdc77b00cd1d1e3a3874e978b03cc5cd4bc18bc217ca3a3c2e90e8d2efe03c801f002e01ec081816a977b0ea46f74bbb9a1233ec0a58cb096eb01e403e824d049215ac5ba4bb7893211325bec07900fa09fc5be4ba980f201ec5d44bb38956123c50d4bad9a0a052c6544ba9895e06b40b44ba58752128a5d0c72f0e4a03cc3ad4b9b884e11e421f4b978bbe11e4079845d1c8a10fa5c9c3a90ac11b0603c801f002e01ec3608164971f180c0b44b8b802e00840ef4b8780f201ec6968cf9029e330a5c0c8b7049d2df62b3824c96f3093c5bac01700420792153c2a70e3919a6334870f1be92dc625e84a48d1f00bc7fc8fb10d1d2db600f80b3021d2da62f185f496c71a1c38e4b5f829a335a5adc61f06ed2d5e0e481f896a7073c0e885c8969f17240e882e2969712ec5a2c6cb0db6139259fc0db08452cf628f837c967701dc1f38680966f09840bd8f10965f012c595c0cd04760262594c5d90c152c9e0c080b8964b070c11347178e2e1c1a590c4290949142627b850885530b3c2f181810551168e7c784a4855306d424a82c70be90a9615285a3055119de25083ae8caf195c33b4b1d80a2040a370c03f0dc12c6621d848a962f0f7c04c856708452c4e30283df1561184e3098628962301540154b0f8a022c2e2f485c8960f0fb428c8378960b0614074811695ff0b6c1134af98aba2bd6179821305b92bce33787210d9e197c2ba855b0b3f167c3044aef848a2bae066809895cf0cac0af860495c30c0414a82dc95bf12d4049816c9393272456dcadb1152151c4e54adb8a96151445049c993ae229c2a489c895af1be41974ad59bf61822568c42708ea10fa564c42715912b3625f8f7709ca19cc3904ac988ea3ddc21f86b50e392b1608c8c94958312ac22641058bca17ca080c1050032040255fc5b50c092af6286834b08792ae62e1850c8cb319641e44ab58b7a1812558c0cf01312a9e31085b70a1d2a7e32e83c8952b12f42724a93884e2a46359843c945f17343024a2d86ce28862168450943f0d9c22a4a1d8cbe158250dc42d089d157e2ba855e942f06b419546598cb21aaa50ac6db09c5283e1b38e36941713fc0154a09897a129a503c7090bdd280e0cd84e6940303ec22949fb89fe13f401549f982da064427341ab8356069c05c49f784fe0cb24fac07713cf01c41e349e180ee01d449d49d98d9a24fe38585ee927713dc2b04931885212a2496c05b0d3e3c2c74d8f11001607ba495c07707d21a02494c01903bd2426027809691a33cc434c48cf86f2020c03348bf8306036409348bd829e021245bc5cd03c9222601a80c510ff0844033487981820f0c01d808890d712bc0b64867806a0de40418ff890cb010c04b485f8b320fdc2c4485d830a0502420c56d07c120fe058858a907b0614087483b81c605f40a8813c8a4f05fc19181b48a43148429385c89007166414547af81ae3b740ae804b048a025c08287ab89621ea62e786048f0701e40b54343896618121a0c343068217223c0c07504ba3ada3bdcea503dd0f761ee8161012d1d2e1ff838a8e93052c0ce473d831602e239dcff90e333ec40434715831a043a389ce95003201b2184c18b063e0ac418447118b361812386c2d702ee04ba382c30d061e1c0e14a82e28e030a1437fc28b0ace093a37dc30301711be60c7864a8def12442168e628deb0ccc1bb46f183163d9a0f8c2a103e10afe15f82b90b911bae6f583ef1bd11ba6258844e82c7033c0b183dd012d002634086470c4e1a84033800906ed1b9e2e586048cc7095428d85931c5a07ba2a7c1ef0cc619ac30e86a10caa0d5c1bd84770a9d1b8621d80f68dbf07140ef46d7848e18120f3c1c703cd0b2e2e582ca8dab0fcc1c546d3880202e2368c0cf07b6026219ec1610c090cee19e833b0b911b1e33984e28d83040c25981688d730444357c5eb05851ab67838378825701c409541e980b607a210ec05b04391a9603b8e2a8c230954308461b80ba186a351c0751f5d1a6e12b8fe08d2b01c47d946938b96388a347c0711da51a2e0028e068bef172c2fb406780b2019a031c05900c501a602c8068825f01cc09741ed80b607b2044c0710111086e03a821a826301cc098413580e604d21bdc05d06f50de602e8378810b01c404243b180ee0ec21bbc05d06ed0dfe02e837e86fb01741be413380e604ca0f9c05b03e507be02d81ee83e3016c0f843af80ee0eba043c071010d087e03a821e876b01dc1da4689926237ca343c70d0e051a1638686c08d071c3434146818e22409a33dc7110d451936347864c8ce71b8436f466f8dc21b42334c6e10d71199637086ae8cbf1bfc378465d8dfe1ab232cc7190dd5195e34586fa8cab1a2c37446518d161a52327c6d70df1191636b86e68c871bdc36946418dee1b1a31fc6f70cb9184e38986128c3b1c4c34940158c3a005230cc6190029) (ReplayFast.packedGroup 6 0x3de2733c70b1ccd332e6658858a007158c5ec4fff897a1b3438e8a091e2f3c5c72e4ffd8af63e8474b8b289ff7172c2fc82950bca17227fbc993132a266425e8f9485cb0a541724ebd88f63af27cacfa11d2e3fb235dc6bb124520e67ca88389feb25e417689209fe317e47024fef9fc63fa45e884bd1e4e19bc4e887211fd93fa67f489749fdb15ec2ec8608940f16a4503493b885213dc2e98bd1097a1b34367866f0d0e197c390828d12762bd472e4feb85da249a7f4c2ed12393f8e4b982ed12353f863648bd09fbf048c1704fdd8b5616bc2964fdb88263f661f883ba9faf084c49d4fd58c8a1a7a7e9c29515c20c042f282c51cee0b0a7e7c2ed12d93f36298850303ed3f1e25f86089f830bc44284fbd890226f2505c5150a1e0dbc5054fbb8b8a38ca7d9c5e30c411aee176897a8c9b0bb448f41218d7619340904fb18af62742423c5e7070a11c241cc83905da211a7d7c49d0c412ff61a28bfc94f311dc2408a789f4313e42bd855a9f3b036c1424f9585de3e527cbc29506020b7a7cac2f112253e4e02680969a2315ec4bc4d039a0634440a58cbe9f1b2f242864f85869e38d27c1c54910593e064e3854911493dfe192806d00c114de2f385369ef312c42e78be89eeb03e40154f7387e240b27b8c0b7061d3dbe013902c94e312fc5384f658ba624fa7aec02504513cd605b8f349eb70b9c4af4f5985ce25927abcb1d1cd605aa7aac12302d13d4e1688b7a9e97275c78c89c29e8b177417c860a943b272c50e89c29e87009c00e81029e830d1c8164f3b8bf228ba79cd02d068e0ce42864f3783a2070c2874f3584523cce014902c9e27264c789899a9e5f179c2964f2d8b8616dc2384f2b86ca2f62793c481097a2f44790c6cb14293c7e0c280e9027d3c7617c89509e372164177897e9e3316944dc4a1d943a2f4278bc2f302460b7a787c4fb1e1d3c562ec85770c113c4e4ce85a513293c3e2f0852c9e1b12f425f8a4497ff009c2e585f90bc62ffc14a810e9da315d47684bd188522f42784c02b053a3c1e21a85c89e0b10a44988e4708793c0e2618a7a9e0301540f24eff8d921b6277ec01d03c9287627b8a1d0d9d3bee13e82509df3256c173896e8e2f1c5c2f74ef79eee26a277ac65f0e3e182a779c17d035d3bc60be80b89dd72124774c2ef12dd3b9e42a82ef12f53b8e0e482289dc30e4c2984edd859a0caa76ac47b100d3b4e4b082eb109d3b462bd89ce9c37211470d4ecf890211d44d6484585de0b9c4224ecd92ce0bac42a4e1b908e0bac4ab4be782fa06c21d8c3e907611e060bb8780976f0ff48164b97818e386a5c0c5ff17011aa603886a8966f016c59b43ab81860eaa331c2070cc5184606286108a4f035c29340f781be03da044c039011116962ba85a4826b05e409a4b478b9e2f9a58bc0cf162d2cf61f68b3c9687109c5cb48bd806e22f2351c25d0d451a6e063869a8d2b00bc34a4b4189562eda599c189027d2cc60bf8110907b0be472a47a381d220f21eec0cb07b9050e03980771686290c5a0807516663efc5988fdd168e16f42da87a2828317e40a18027028202dc8168187001d058e02581629d9313e42b04ec58a3e186a4fac5c705c5279e00e83bc8f47147c29b87688edb01dc3d18def0f591d8e2af86f30cca0f1a3aec29505851d5603b807113ce1d543ae86cf0cba0f1a3aec75f13ea1d8c3b687590932180c03980770952129c212842b09722b04743875d09e63afe1c68bd50749279e4fa84110ec51db6039807712621b3c32f876d00e601dc49886cf0cba279a4fac75f00e601dc4fa86cf141127d632e865f13ea1db63aa85690ece27843b64ebd93b237ba75bc49108993ad62268eb18b721882755c02500320792752c1c103f53a8e2e285329d43031430d42a986420aa274cc33306f5026e067809a9d2708b413c461b919e186a747c4031a6b063c26c41f3837e07ca665c2f1124d2d7e6658b5f1a693a1e255844e9d0717a427d852c90cb03244324e81808a06da73fc1c303c539f62e4833b1cf7140c0154e7985c60c4273bc1c9044539b60748e949cd320b441c81d710a1391614285670515334e06b81af036a0a1414584af19a538fe00e8339181938de0c5830e9c5f11e423e847f14c138b678583769823147c6084e2b896a05b270dc14f1c35388e25884529c43054c04b46258c4a182270fc4eb09a9332e0a7814919951a36339868c87a70f4c3024e1b846a021207bc037029a03da709c50d0b86114a044c2350111381e2ea85ee9be706fc0f44d3184b63c82669c5670c09331e22b84da925713ec28745359256189a298c5350b6e14c2629cd9f046236b2625cc4b1a6205346694c4b829e05246634c498ba61822621cc41189630fc0a58c4898833104621814d18a531060a781491881233e0098007119d37ae2b1850c9bd300d47fc8d9786aa364630e86289a1b09fc19748d191a2021a684c5e5058a17ca433c33310cd33ee801827699af335c6c885191b2d335e28e851b1bcd3256271857115ab2b5436c4c3d8d8e183261ac6090d8f1b1c3904c23984638f2618c51d189930b610282011ab930a62b58514984f13ec2994c238d7a1b6230dc61b03dd307e1148c17852a0b7a609c1bb1823098c0f74c0d820603f4604c4b30899301e05b80b10369300e058858e8d5309640608f108c9f))) (q (q (ReplayFast.packedGroup 6 0x144c4db906f1c96048c4d08475084e1b0c81e8fd316091b0e36d8ff68a2715d47f18fd31c9625343f889f90bba120c61a408f8a261b0c047856906ca143427f84fd209d1b0e28986691fd23f4c72586df208d144e80986690a2624fc72586c31fa61b7c78946c393f23f4c21486c3177a1b7e58286de8d8716941d489470fd6260c4fa86c31c792ef63fd89ab12a640445de45138a26399e1b2808f0ad23eec81a850c8a2719a449f90570a2616ec2e28e671dee18846f5847306963f82289c51308ea392c79d4513897a3f84289834b0e363fb47338ff520063bda80ac3fb07753ff621985c88a2710a435986cb087a10fc1b7834b01e2048c2894f139302264c4cd83a91e251ad636686b51f553fde25f84e29e2b12fc78a4fef8aea3d127d0c10320c13d2e18782de9e6f0dac28846dfa0b2158c7dd850f00aa1b7a790c1c10a652af62c38db293eb15d42ee86088ecb0fec1dc4669927e19a44c989af13723f8c4da8765136e15d481089a10a7e26cc27d85e7070a14cc7978e770b162b8483880b705c60a74087476589021d842b1906d129a1d944d9900306960dac1ad8f3720620b741798df50e121c1c3598dfb087a3ddc212904d13411d962a1889c8cd319a44ea9013131e0ea44e1893f133e3d2c25e8bd11f2a1b3c4e8865d20d51d6e27d90668cd3404c49f876513ea3c843ad866916e21204214898d097a15d4624853f0e361c844c486b30d9619cc27d843f157a0dbc27280f10c06048c80a46698ac641b45b884810eae251c83784bd024619a41b78fab0cde0d2c39090031fda26223adc93f0eb626041d484bd1fee3c4c801856320de0dac1ad812320623cdc50482dd0cde0bcc3908e5c9e43266c3b7904b0852120479089d309c614fc36d86d9139a1acc3658dfb09f610fc7d58abd06de3974078834b0c06048c1798511203e05aa790c48120de048c790836e93eb404c49f87650d76415c24089f50b8a3f841a58deb1f413f867d589150d620ea47f049f5927e404c82b89f51f433bdc733cfdf122927d62b1905d02460dbc36686b51f5624541a583a920063fba3b2c93f132a10a44df898707523fa47d09047138215d4821907120b21d941798ffd13ea26f474790668ecb1d9472149f58ba626fc7fe860b137a1c7473389f4a0e304dc09c810ea08726fc7cb8ae10246084c8218bf70abd3e864df89870eca41bc09190430d9e197432f8fa1137a41ae8359002a0df158c82e8fbb05360a745e4506d9e6e2b823f3c4830fcd41ae1a583c4a0d313ec2885067870a3cba4fad059070a179c29984711cee27d2832c5631255418e2b185149c77197435b4e339c7617ba289d0591c66401c289801b0c0641860b3816b0196026282fc4291c01417682c8e330a1d2c2e2e684fb16152dc61d48f2686df10a45b8408f896a15a400e808f06de3dca82dc29b05b940d603d84ff09fa40d282cc5c509fe401a82bc91705da25ba4f6cf771caa27b282ac07b20753cde79b8222a0a740c416e505180f60084803493f86ce24fa827c765206941362b185cd0bf224ac2f381c72069412e25e89b49dff0ea477f4eb5897639f427183a90dba1a1475a4fcf85da243a75ac9a90ff2254475a842b1c7924567e78914a09313e42b9855ca037175c2ea894a9dff138c77f84a69e77246417689709d6b26d425d89a8927f24fc2598eb493f312fc25e89a0927f12cc75b89f901f6406c49f4bbd935626344db8bbd13a524fe79d9013208e3d2c78c893f0a96227444b8fdf114924fe4d5898d136e274c2ed83a9127d411e4d789a3130e26fc4e090178752405a80dc5c50536406a822c89505da220a78ccdf90fe611fc4d14ef7924a0bb44be4df9890e11ec3f749f9a02612cc22985c71bf23bdc09189f89def401c0b3816b003606a404c49f99e7637e4259845508a6170c21284732026143428889f91dee3c6423990450a96229444e8897204e226a77bc9af1346261c4df89c120860ea42618af293f31c2438786cb0ce6410c77b82f3203e27e2821c9af130e38044df4df98966114c2e390131e76410c0918f4b084a40f438490450a96226c6fc87cca08b26ac6fc87faa08740a416f818102cd410606682889def1c1c6fd87090d963bdc8208f77134141067d68e0113053c664eb89d51372263c1d48f18a07f152c2a189ce9e9727544dc898f07523d2a81ec6cb207a0bb44bd896d1c0225ca81ec923122a380448d503b85be0b8403e9030a07301ec03e82e0a06f02b405981b50d8140d6818802b206704e4803503185360a74015478380f61e0a817c0b1051140a60b3816b019606d2813c3a91cf93dce7b983e0a04b18dc2e44fdf8752169275ac49b1d6939f625d8f211bdd2ca62f38e7c95f313e42bd8af9165116862d082f30aba12941098fdea04312fc23d86c718913ade2168eb6a03f013404c8aef203b06a419644438b72110c3104f758966170c27f84fd1eea114a7ddc50d1f76145279dc4b30ac63cea80dc1df0a213cae2b48f2aa03315a41b6850ca02f10ac2618af3094512a609184a8a02b06440b350138b9a17e42b48e049cfb17e4015829b1cf9397e25f8e5ea0231b343428e3c9fff1a14366493f927e3ffa807c5650dcd29c625e8a70a01b38f43fe4feb9fd625fa805c4c3097a29fa804ce7705b9401e11182e2a00b159c5f44f798aca) (ReplayFast.packedGroup 6 0x104404742938966113a148cbf71c01023e1488293011e26ea149c08f0522271c2ae85c705260a4404785550ab212cc1a68473090e286c226872b01f60d64818434d811e0d342ae829505260a443264559811e157414682930522190c4d88997097a10a42ac4555811e157414682930522177c4d889a50ba629c42f7842b0e121c1c36586ed0b5237ec2aa8dee8ab3174c2f78f270e121c1c37685a91bf615562ac85550b3d157630c834d0bf21b34570855d0c6e2d1a366c08f05260a44366808f05220a4c1a6864d936219343a1455d811e0a4c14885df136226942ea84bb085615722efc47b0bbd18661498291011e190c4d884bd0ba618644cb46cd890e1fd2321c481132d177e24388168af30be4807456188f629221a6c2911d690a4e04782910c9a272a148c2930c9a0a444e142939d9e0a46148864d011e3e044ea429185260d3414e829b0b8e190c14884870e4a177a148c5610c860a44149834d052a0a7414d85c70c9a1c5c25984bd0ec212442bc46438526190c24089348c870a4c1a6828d09ee174c2a4889d113210a4503429185260d341489037052a0a7414d85c70bbe3f8c321854905da22522efc4b308e615e6227844d01f60d640154291869a0a4c14a81470af20a4448b45798526404c2a282ed12fa25bc49d83a90bbd15861a6856113f20a54149901b0c9a37e4366456185260d3414a85611236246423d85788ac32454149834d052a1584809491585260d3414a814720ae151477b829120262bd42efc41312290a4e1a6864d13720a544aa87750bbe0a4c25984f7097a177437b898f07523e544e88be30ae20a8c14e829b0b8a16ec07d802b070e14b22efc64d069a0a3414a84f712aa26b42ef89b9097610ac2d486bf201928762f385c913eb140473d49ed8d7a243e21584c308b90d361a68ecf121d276624287d6921f0d3432689c28fc3176c2d0883c8abb1f842f7434d869a1574243848108e63fa4828890f1bf124d62a48898921f1fb42e784b3085a286c22680fb06b214ec59487f68fc31c2438386cb1bf63c5c2524743897a1c5e2e986cd8d9a17ba2aec55d069a1bbe25e85d31c651b36383870f1bf619cc72e84e505e6064476e46878d661b0a321c9130fc2066c4878df50e1e19cc54a46198c1e0bcc16f812313b1183e2e987168b431c74342845c8af3246448784bb085637d438386bd177915862e7901b05da25c475e83a9122a15942a2897c8abb0d342a4889c8a6f3ddc7b2871c887f11ec2408934869b19342fc82930b9e14dc2b0842d087e0d3457085eb16a6088a1a6c5cf085a12f44ea89550bba15e4091834d04260b74179860d0e361b2c50483a90dee263a1a6c9d509ee255425e834d0aba275c3798f790cde263c1d48a088af3275416f82e3169e0bcc10985e71f62183a2b0cfe9087e15847cb81370221158629b82930c9a158409184bd135a403c7d682f30d9e0b7432f82130ab9158625e82df05c60bcc10989ed0e361bb42aec9d512aa13dc2b0834d0752275c7bc898e8a6f19344dc42a38922286a149c2930c9a270c80482a3052a16cc146864d13aa255427b85dd137210a425e86870d9a1bbc38e84a30b420ea44eb8565131d0a8e21f90090c9a2754326808f09ee0a8c7cb812315c2084c4dc8a1d06de0ea4367898f0cbe15742ba841313ad0a8e27b864d011e25544dc85dd085212f42bc812306de190c1a886cd0d9e19bc17986870cbe1c8416e82a315f227d430482131cee27444eb8571143a0ea44c785650b5e2ec423685368af312f427b82e3042628741a683a913ae104c4c7443f8c9a2c844934351897a0dbc7c78e54869b15d44fa8e970ab90a4e326808f13950a46240891b12461d143a18913121e10a427b85d71bea1c2438786b30b5219cc7d5843f05220a4c1a683510c3215e450180f4a0270bb44b94b2185da19344bf46338cf618ca4ecc9d9164123ee29d854911f53b3e2a4889e8c8726b44dc89551d9e109c32150098c9a267a7d0c48508ee20522b2c5651fe1190e2ef84bb0c85375e1d48dd68dc71b8c28446439f421292266c6970c861332326ce4b0c993f4e14a90090eb919367e9864ca01f176c21584c30b4618327f4c025206519367f48e4b0c9a3f4e7e9900ea0230ea44c1500f960a044c012829d200d3ffe36e84e29f7711d47c24f3b896a403a307cfbb1d2e183a2cfc59f0ab9193675a864d1fc6392c7ff8915097a0bb435d8f3b07523e546f789210cde1b2c31a87210db611cc7bb831709c93ffe4b68af58d763cec27b83a90bb610ac6f786cd0d9e19bc343865f0e420a342b08af51eed1936047864d096a17e48078fff12fa17e425a900f05da24922d0c4bd09ee15d430785a10c113ffe2a390449fef176c2ba8ad595aa139210cc4bd04313fd62ed85dd12953f8625e84bf10253bd677a8fba9faf00940894fbb89ee15725a7c5f9169e401a7d0cfff08b913561fd84d49e272fdc2ad4eb5811e193632689768d6f0ea41a78fab1e0a1adc091865f1fae0b8a371c6c90dc50d061a0838a9ccf0d2c6f54dfd803600947d04a9f953e1b3a61ac16702d2308e0258102977b38f43f0493f9bfa17ba36fc0ed022519a661184e28a2702dc211408f811e26fc733808f0cd226d449f898b13361aec7e98e4b0ff226a42418eb4811f023c4d78e67011e19a449f89930ec2)) (q (ReplayFast.packedGroup 6 0x10ac5d249079f6a241c55050378ad2145281ac4b308a540ce03e8ebc9f6b053c5504cc3829e052466149ff9b7e14746be49ed8b7227b24f2c9ff05fa2792762c3ed1d89365e01a83350786365c697c0bd00cd342e685820d040635e2685cd5d040e355a680c4b108a933166628cb6954b2a946554cfd997634040a58d0e998b342c0a58cfc954b33e40a58d06954732d46558cb707da06ec19986ac954333440a48cc4920f0534697490192022a8c481890d0a72241a482c1d7139524065508905120214fc47f49058a7615144824aa18a8615242a58aa095473ed4552854115453ed629e854715553b3e108806a9cc300cc7fc41a1834218fc33f42b583fa07e415a8e60976700bc042444789562ecc22484470732173c0c884f309ae3b3c0308fc9001d3b3e070818d02221c542f58053010206447da807b1d1a04fc5708301052a2d4c19d8da6993b32742508c9a976706445d984ab1d9d2ece5d984ab09d606342278431022140a6104851d0c35408e19b83e506f1407e0178ff8a027063408a500f9dca1a6a31dc6510c75403602381e503be402e2b5850ca0130344704c17f036921ee0c68e0890b7216c41981eb10f53ff60e481f69fd340a47f1c17f02cd320e0748c82808b01140814c139532298c2408aa28cab146c609866b0caa15327f0c92d06f20036006801303d13ec6070811296c7062c08a4941818a33ec033493983ea077a29bc47b0a6d1f965b1860c8fc73ec43f284810fc51f9e49c87e712813ec62438485126d132626486969c7711d41e28e3b1c692a4e23b8a929f4f40ec074802a9f2b128469b4ea184aa3a82721c2df0b660b8403e8ff10ada390a7c7c8bf07e611c27c5c157027d3e2602c90229cbb39840fd41318062037c0a480c3026239747fc4f8187d61bd2093c0d5031e049a7bcc3e5066e0dda39dc3c30e750eae270817507553d960748b329ec3025c00e83b89ebb03140334f5786ce15ac5ec42a78bb60a9c7bb4f4987da06ec356445b884e116a79acf491ff13c9e1b38dea9e2f12047c546138c26019a36bc3dd0dad3c362b3827f0b392a4e72c8a930e113c1e2b18c1f86ce2f625cbcb53183d00de01b8b969083024c42040898182022245ec0bf117937f62b58dfc9df703845984af98bf22be271fc3451c7d00f601e83330a0e10ec1ab46ad8a3e1ab46084edd9b26023a13ec27d01713b3e24c84f29d7b03647b34eb58452093a045c08b1df53aa605b858a87c301e403f83e094ef1b4453b43898712160c7974e9780f601f4059870520a90326064809886c313f41b0850c9cf73acc0074e6b82fa06d272ecec30c51395629485c89af706b44354d758bd214ca6b4cd691af635d2700c4311cd537f627f81db0a1d37e60be8e6a951b05b40b480e3163929c68058a71151937d605b8def8776003a6ddc4ff19c9369e015813920750d26219834897a317ac7fe46b58d6a2f4251ac4871469366e15b85c892230b9c4884d938bf21c926afc5e71e0d356e03d807d05c533962b1850e99bf063c16f4cd999b2366c67282331abd336666c822d046a337a66cccd90462356a6bdc6071ae534461fa84da994302b41424c898c0a3e9c0b44c83830a0442616c0550a192f8e79a8f5d1ead2f560c38e6a925300944944bbd9b2632841028db897631b24504433982d205b403d8af901c63d84029800f067200aa5a3c5d31f112ca613f82509643155c10d4af9805200947358ea9016e2bd6816800e93d30d141dc491b8586062c08846119946369c6dd86111b2923062f486d10b9122ce48d89e88763155c1d848ad85d22302455c8b3115622b20ffc1ff18ce30b46ab4a9781da172253bc5eb1e0d1b4614b8a76809f013c3684a85855a17224c6c46708c217220ffc1ff131929de14c802a94eb29d46bd821118f129d61038209191122ce17c82fd116524fe2e9893e8c4b174c31249e9940a0bf44f44a71897e29da4efcf0d13bd29ae688897a83ff082c0ff8c7294b33844528c5e5058d10d62f5843505321722522c4b31be200ac07c844e940f2f542f589ed8b8e0b0a4efca470986294240acfe1103a130c40a498d9af230b4641493b80a6040a49ac97f05ce25aa48dc2f905ee277a48ac4af0dcd039607280e70b911d0e3a18d790412320a420c4b51081202616882c28e87081c1088c728e570be41a84725895e1812321c64308ee1214409471786e60e7a321c80908fe29121e7c3cf0c09177e38a84708b3f190c2cf85cf0bbd1b8e3718e008d6f02bc18746b18bb627b22cfc59f0c87106c047459f8c86167c2a289d28c87023c20d86b7051a167c32186b1085213dc2e98a068d9b10a42138a748d6f023c20d859f0c86023c35886b70a8a10444c646b18a8a26da326c01b020621aa321c545133918661c28493073d18262f4852e8b3f023c20d859f0b66177e04784af0bf20d342ef45a9858e17ca2cfc59f1c9627542cf834d1c9618242d445df8ade18122d4c59f069a392c04784af0bf229ac51b8a590752124c20d840b0ade0eec6178604892b178c24a86208b3f0d342d485df0c122a145208a97084e0d3c261843d0d621b2425281230b3d18264c786b71371177e1a6899f0b53023c25785f90dce106c2b745a38bca3eba2cfc08f095e37f4803455d8bb6168430445598bc23eba2aac5db098610ac2d18608869b) (ReplayFast.packedGroup 6 0x14b404f81f91e022e445c28b6f04c60824762409f8b9a173c00d809e8f43098c10490008efb173414085671fca40ac03c8b788ec303843b0827f0b960b443bf85cd1d562dec3be879b97f21e2e13f85cb05a2083c3c5811916aa1e360bf8f3e8f1717343ec8507072e2fba3bfc5cb05a22c7a3bec7610b9a3aac2e5827f05a22dec58f820f023a1f323abc7570a891d8600c828104fe1d823abc5cb0b9e1d5c23a847b133d1d5e2e5875711dd1dc646f890308ee23aa3b7ca830a9223b23b5c76b0a361474615476b976a14645d3476180da1d4a3abc47713851d4e2e582d1158d1d3e1e883b68e8f00a400e8b808e831d04104820318cd1d066ab820f18e51cfe171818705b91bfe101820918dd06560ca86fe8e5f382c747832c832b06540cd819710610656464819510651bfe3eb87cf03321f0a362c72f0dfe1b1439786ff18c91cbe106820f040631c2362c20718c51a4e02980e102050bfe1c6850c8043008417f86c487c315a41f042ff8d261b042098693003e005c07e87610e5e1d5c3b783a905fd1cce5af8cfc85ff01fc03c807b05fe1ccc699814f19911cce03f807900f60bfc67f472386ce2ae45a043e189620db41f046938d261b14010470386ce3ada380c4ab0932287a362cbc70ee11a4e05980ad083606d40d88b7d0e8e2df4047402180421dd2251c3a91e26128a010c021016a008c1c986928bc715b470241f38b761714296402183e6001405980ad00f2007c00b807d00421dd42e587010bc617943998209075e1c0c5ba8e45049e17cc0f28cd30d8203f4362874f0e461cfc5d08d1505ae0ac468c473f8bc617942f8472380f634b45c38cf902321c8a362c0ad0516008436281f88e071ccc2f18701015a0a141078211002e00840ef87030566357239bcbad19ed1cd66668d2b029a34122f1c5e30e020b1a381c0ad002e008414281df0dfd178e059801f0be6178c08b47019a122db237fc2090422083c6aa41f396da07cc3ba80b31a1217947b486211e7e1b043b58017003e03f401081f90e5e01e403d8c4118621222353c14d199d07ce5b681f3015a3a0c35386ff051634243ba46ff83e62db474186a70d8b166474146a780f201f4353856320ca09345c546a7816a162a30acc5319d112266258cc4888f16ec751430d9952141c65a41f39ed22db40f980b3088e12243de877f1a120c343c682f7002e00840fc873f03ca31d41018c688913111c5b681f30dfe1474244853d0e8202cc0108d09061a07e439a873718e9122605980210f761df4684830d0f160bdc0fc8c74888f2db41d7c07d00f61c0a0f9c1f30e021bfc05a80b300f201f403d83af08ae11a423184d90ea6137c3d9861508221a9c21c844d14363f247058489188e31842238704891301fc24486c51d763de464747178296067a353c023002e1c5a30ac4ad09561e6c3e043af816a02cc26e41f38e0201fc03e807b03e6315c63f8c81094218520f9c7010166007c0f9810f00fe0ac464741f38e02185437f80b3003e0ebc1d481f3022e17a415885f30f8107ce0f986158166007c08785e9056217cc3d941f3866e0f9428b80b300fa008403d84570bce0dfc34f8e9b03e639e42e28a7c875f1bfc19b83e50e02145c059801f00f60ebc1bc869f1d36043c0f9c2a1057a07cc62a84a118f10ebe19b83e50166007c1d786a71e1618541bf47018eea1c045b64753816a02cc26c849509b91c0603d807d05ca3424380874f0e6f0bdc3a94701802e00840f2807b00fa0b9438087370e691c0603e807918d202b4106870119091cde17387368f371e843dd807f0046005c3cd8373069e0ea464c46ff8dfe1f0403e8c7d00fe326c2ab8c9f016a3164398c41b0b151bfe03c80ad002e01f40108b6d1a12079463587310dfe0922398c079188a01f463e823319421cc41068c8698b302d405984d900f6316403f8c9d0f65282e2b48a0aa0af15a428650518ace1b9a517c56b145d2a6e066809694cf299c4cf4a69880202aa533c34f131d29962d9802100fa005c03c8d5b17021d1a0ebc89f1376075c48e4a63865a0b22524cebb0d8923be2e789949047104c1b9481781063de2406c1ad09e51f7606783db12111e7626884f28f072974243880c8e73120424288228a8b15143ce87830e711e762e585cf1492293a3c1c5cd0b9626b42a48485102d1ce62e585cf0fa6236424288ee8a8b11cc2e687390f3a298c24287d90a8a14ec3ee87830fb5298e3ce85cb11511e7623985cd0b961e7429e854914c627243c1c5ab0b5e0e1429685b108e2100c0c6841f0f05298e2e589d08f3b17342e589cb08e61ce4240854b0f3a11cc39c84850a8617341c288268f3b16c42d5847308e206342e6879d07ea1e0a3cec41f083a2a6a3c1c0f10c02173c05c878317411ce62e685af0b56172c2e785b10e7229a43ce8a670a86152c531905120ae2992534c5af0b56172c2e785b10a7a15242a38a690f42416453647398b9a16bc2d585cb0b9e16c446f873911ca151429d88e311c241661c290578a5a11c40c6840320ab107c05c50518b9a173c1c28a62949317342e78a490a9223621a1c5cf0685413e2b58250a09b15ac2874a7794ee00aa66fc18919bd411e02c80c504a61a5a821c4610c9d168621385db1eee12fc23a85a0a07b12bc09f40c9808603227dac04d15612e96029844c9543))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec29481ee8cdb19ac35081cd187e000c655839d072a0e6465d8cb7196a147474c84590cd91f8e0e68c3f005a329c0018cab02de081c12a80c7072a32dc28e87e71fc114a628e8126839b14a406181cc8a5314a40018cab041205bc3f18cb70a3a3f8413088028fc7290c65c8077000632ac104818d197a14a41c987e300d63d1c59b8803831632ca294c18d197a0fac2948cb68fcf0fac33645298a5219b60c68cbc8a5302dc1f38cb9067e40b2117c0c7018a329c0168c3e8007000c61f82fb045d000e5728ae30cda000c3f18cbf19620acc0fe83150a52410a336c80302fe329c0618059031a32f40c28ca5031632cc3f3816f015e018c313862f1e8e19b477282fb03ee3ff40dc81c1195a32a4749867d0d4632bc1f7822b0512166465f480381662b945718033006a32a465a81c103f207dc2f482bb020e195a117c1f7015e08ba3f3c0af0fce30fc036801b05f607da3f3ccb11456083c65447e39976047c0e64003800607360bf8ca68007047c6588cbb0fc615c40018cab056607dc0fe8315039a119479747e387da1f8a001c20904c605bc0bf8ca70186000a3f1c393196d1f5e11c82888f9f008405c4663831e198a3e1c40107151f0617d8ffc8a9f036c7b343159fae07da0a2c0d70155034619b8378805b00b417d8144805b32ac0688315197e00b4657857f00da32a40248203072a2a8a016c02d196e164c103812d072232a41868654862b32ac18a8caf024e00b6103839d19760e6465a83330a3a0954068806d025a00b4654830d0376153a18ac0d1062a200a3dec4dd19791eee0b982bd19651ece0758a96822f115c08b47a18176036406a8393194e30fc65d811f1d9d1e6e06980b88d5b05cc12b86808cfb01d412e8f108cc70fdc70f465786762c422c0c18d0221153628e8378849332b46548caf049208b4106888c86fb06046694315864a32c213bc27706f10bee1598cb084ef3f542a6421b84be086c32b858083d301d46f9400b8016031c0968ca68017164c13183ed0a3e081c18a867d01aa099c7f0827b02de0bec6598277001632f435683f5066e40ac0f48cb8862b147c1f68f0b1ea20de40098c1083d332bc656825b03d230fc0628ec483d30fc46578cad04b606fc28f81ef1ea219f4335807f01aa164c0f48cb30d36181c05c8ca7030632f20f4c6a10a3e0fb40f48cbd073a32ec22c837c83d30fc40c781e9062a329c3cd83ba862b1a8418a41e984a606fc28e820703de19ac350818f00ea164c1f681e9018e0fd4653831589da0c52265ca43197109de12a82070a36002c0f7866b0d420fbc33184cb06fa049e1ca8cb68017164c28d8207004209540dc800b000e06fc6568223045208ac16d8277194a19f47a38067187e049c65e83ef02f207a2331c5930a36081c0f4807500e6002c6568ca50cc60b6c1158e9e83d3095402d81e91d1206e40df822b044632b2001c51b00061e823bdce6d1961000e001800b0ef51e6e0c88171194a38ac7b24315998e2cf2154c16f0f36329c18a80e9022a32940bb8cb306421adc154479b82e21e8c652478b81ba0c5213cc2030afe32a20d0c279063205cc0d0477f8482013a3bec485090e296a3b5c2e905da255a3b0c90717751d5e17b88b48ea71d4c4f182fd13f91d4e17c82f713b51d3e4f282f905ee27723a3c52b03f91a3e3f187e6894710ac25143b1805207346728372829b0ccc583409f829a027c13f839d0ea505363b0827f029a173c02285cb05a21dfc5fc841b0ead053604f827f0ea5027e2e5827f05a2106c0a6809f0ec2173c13f8c230efe1d5c3cd414d813e00cc2e585cf04fe08ac0a682d10e9e02f41078d2f0c523cc4042814702021dfc3c5811d17f105362e585cf050209fc11582d10e9e1a540a3814d02021dfa0a6cafb0d2a051c0a7814d16aa3bcc59c412b80aa0dca04fc3b1025608e43a385cd0b9e027c02a88228a6b02f4347409f8762027c29a85990ed610343be476b961a06040c18afd0c0e2c2229ac27f0ec2027c095876b045602f429a868e8ed7172c2e782d1163a1dfc08e878d17f114d61d8827f0a6a1d3e2e582d115f514d61e083b1025608e43a385cb04fe0ef429a83c305a22fba29ac5cb05a22fd204fc27f013e030c05e8b491f3e2ba2095c27f02550ec613f82410257172c7a9409f80b209fc04f83b116922d747cf8239006a1d1c5a6859916d6097c5748b5d0b322dac1158413081a0ef43be8b6102de0fa41e1812a8763027c2cc87610b5e16ac13f856704560ec4297852d07e61df42098381072614d45c18c191f3e070445b811f1602014434a814f164514d60b78059006a1dac11d824116e62e445c6825f0e9e047c5c485351ff11dae2e5876b038222dc02883bd05a21dfc5fa8afb023200d40a7873a8ed702cc02f85cf04562e341278aed023e072434a802b028e040402b43b180b20ec473881f916ae00a40dc8b730b322e4412f80750456104c20683bd0efa2e240b7855707d23d321d8c599013e1ecc11c827f1f3e1d1c2c88413081a0ee43be816f0b960ec460e8bb5161a30cc1048d970786228c29d88d687631dac451820917462bc45ca8bab04be0cd41e183b08ed701643b5851b07262ebc5788b951756047c80f825f0a691ece2e685cf17222dbc5c1851b041223fc4708413069e235204fc5990b9a16bc2d58413071a) (ReplayFast.packedGroup 6 0x32ac12a800b187e08140f684570006189c75d8ec70a3a07bc009837a800702a4001810f001630fc65781cd195608140f68457009202ec05680a915ca2b8c2f5800d197a11a42318cbb037e019c6548035024e071c32b8cb4801b09540058c3f040a01241f5800d02ea0364653400d809202ec00641cd8152000c17d810e826b11ec2408a22824f02a4001810f055a32c2024c0031dda32e40938049196d049e00183f30f9d01260018049197a0fd43e740498092002c61f8003004202e41fb8cbf0a3209643bd86a48093012465741178aae086a068c3371e9101260058c3f0152000c01080490a2e049c0688cab03b239c40e68ca900660fcc65b8519197e019c1fe862719723aec08b8f7881a3012401080030a36147465f86d3196d01260058c3f009208241078cab195228ac6584049809232fc0108003026a03446554135809232fc01080a9000602e41fa8cbd021e0af409a41cd801630fc05480c30a52329a08bc2fb022d034605c82630042002c61f800307c6034430d8661196d0346054800301a21a7c74d81f1021d01260108048824f002c61f8209041e32ac7388ca8801703540058cbf0042000c7b340498006153a016c04900d9002e0058519024d002e1ca8399005a32ac0058ca904062a8a005c395196e0fb41cc8cb506660de434f8e9b005a32ac06a8003001632bc0e68cad04f234c20e6d02b04721034144402d84161da41ca8cb707da0e6465a833306f21a8406a805d004200b4653800316ae32b412f81fd0f76191c1178caf017239c420681f9039a37f4144420b872a15c401080a90a62082c02381c10056140429685e91ce5082e2b883950a620e6483487c1039b0e641868ca9072a32dc1f68cb506660de434c8f2501aa00840018cad049206f405c83f1081a32e4144822b039907b6054882283b3000c7f341bf806602ec3368067194e082c06b8cae800f095405480031e8e3d44338800682ef0444087846108ce2a1209ac6071965034600180bb004208bc6578f67197e198405c8cb707e22c1c19b8cb8816305d459d400d8a3a24b4006837e800f08143f3800703d902a60548cb901623dba054c21f197e0fa400f8003016202e405d817719660764655805b01d2329403980a901ba087465b80d1021611b41888cbd05a605e475c813481a3087465b821f197e0fa4068801f000602c405c80bb02ee32cc0ec8cab01d2329405480dd004e0e2c28b81bf0f79087610f8cbf03b232ac28f821c843f02c407680eb004e2b94571858f0a2e148465b867f043b034400f8003016202e405d81d9195603a465280a907ca3f840b88ca7005a186c61f41bf80b601cc0bc821d0d2e0a8476c883281a3007c05881d90cea32aa058c1771966076465580e901d602c406881bf040e32bc65882e3061106fe05880d1195a03a465281bf196e0ffc1fc8401197a32e465f84a10aae23d20dfc1d9195602c40688cad07c6016c0748ca500e602a406e81bf197e100c1fe8cbd197205e434b8ed905aa04d20dfc1bf07c603a465280a91822147c33581e90d4205e41608cbd066e0fec65c40b1816205dc65981d9195603a4446821f194a0fc465c83f5197a12841f98cbf0a6232ac1f98cb70a3e23ca10fc209187e1c4c65840d182ee32cc0688cb105620aa2068c3e303b232ac02d80e9194a01cc0548ae515c61a5c7888ed91e16087c65f80d107f232dc28f82c1066632d4013802504460ef42b683d285830f8c1bc40d181d2329403980a907c60764655805b0d2e3b6410f8cbf1e223c2c06e8025197208a41698135197a0ffc65b851f01a1087e06e802508060ff465e82c1197105de0748ca501d6037401282f3043e192c76c817708060ff43338cbc82ef087c44680e9194a0bcc0ec8cab01da03ac00f802515ca2b8c2c485170a4232dc33a84cb02ee02a401381e907ca19fe8168cb88ceb000c1038209195e1e6c61f4589804e087c44680e9194a01cc054817703b232ac02d80eb003e000c05c85891f0e19d417980dd004a200c65681bf0f020bc43514667997204d416b84ca8b13162465e83e7176e32e22c4c667196e16241f28cb88b13162420c87648ccf11b43e1464b81d6087c31680e9194a05dc03980a903b232ac02d888d0d2e007c00183e301721e8465e867f0cce0bcc01280d90c9603546538caf187e0c64102827b0b22162428b8d3109951e861f58cb701b61e84657488d803e000c05d8f66843f007c0018cbf043e02ec05c83f51119132e4018cac843f32fc0748ca502ee0bcc0ec8cab00b603ac0548027004a200c65681bf05ae132c10f85571972389c446c6071979132e03980a91e4a3f0c1f683e9099632da401c2df0451076617d81d8858304d41698228815302a401281f701522b9457180e901da0b0415e8cb3172e200a2a6c5231ca902a600f8025000632ac131825504b632fc6578cad0152088c7f2858a815332ac12d8cad004a08a41318cbf07fa32e42008cb7066e100c65e825b195a098465980a901ba0b4c16d8ca5026a194c785854c906704d416983108ef705e40bd8ca50ef632ca411c0030221200e12e8cac8fcf08147ae47e3853203b46cd466d8186047c7fc4529842e32c20e6c25f164106ee0e182390445000e0018cab039a30fc3f18caf04f21f8c65781cd187e19b40018cab031615fc6598ca904c2)) (q (ReplayFast.packedGroup 6 0x126c507473789fe0704287443f887e24f423b89368e6b1cd439b487590ee130c43a497b80f63bc239ac735029e0524660483793f220dc4d7494380e201dc664426984d209cc4a149679be2114a117cbd114ed086e117821a92af10ec265495185ae2812469c43b007e0d5a291ce710732070446985232019234e4a88e73008e234c73849519ce20e640e08525201924b623b848111d1234e0e08e8303c909be486888f04de234a491c04d03c9243e1758858920f0ff41dc400184aa03140008940910303141088cfb111120de26189a2906b220441b853b1069220629e8549110123fe3d0816480c700c4061811900c523d603a82531e2123262b588c91bfa2f22477c5bb0b8a14ba476c0930ada3dca218c43101f923562ec84bd0c19232628689fb03ba1452436cdfd1f191fc6418854b10d9133603984a107ce133212dc25b0fe122d62168ac0914b1ff442c80f3133d22362428a3490d301b41cf4855953a120c53648338336065c434426194320b9c514425d84c209746bb46b782e21ada34fc0d90d3d04c60b88130904b176c7e3482380ea411a19cc5f90671167e282859e903708ec820480d817a407a405c02f1a5d1fe622c8f808fcf124451646d380461b4a3ddc56716510de60ae83788f43061474647838b7a16d429785f91d96104c1dd8ed7001d0a6614c8a968e2f176c48746d3802e3a5a065c0cb1c411aee0288e568d6f02fc38b46a584622eca34bc187205513960c480e302b204fa1a1c0fb01f227d20f7c6a5137e412c0f789d50d4a26fc3dd83430d4a26fc27281ef168e2752201c4250b86399c21e4343880625ec352880b137d07be36986bb139a176435b840312f61a944df84bf03de0d0c4e985870aee3c546f68721093619cc4cd87a10ff10d0e35289bf097e1aec4e685d908063b9c4bd8fa90d2e1adc79d85670d86262c1a189b50d661b2c4cd8e351f763eb41a589c7024630f46f585c50f051aee35d87e69017066c3fc479b897e30f2397c56706851ae635c808e8db32f7c2dc85f08d7315b47f846b78f361b4a201c6a5137e1ae44d4872f08061adc4ea4403880634244a844038d7226a420189d30d4a26fc25f84e30db237ec78a89cd0dba1a143fc8e3d084e1f9e31e899a8d731ae435bc4030d6d1f0e0fc8e7109fe143a385ce391c0d100e3528403135226fc25f86a50d2e1f0c10589f70322100c4d4879b137e139436e870b0d0a381c4ea82c512a21fe471e842b13691f0e4da840313521e6c35289bf0976138c20189a90d4a26fc17986d91bf63dda201c6a5137e392c4ea87bb08051f062b3827f0c3e2ca2201ce4b13aa1a9434b89bf0ba6412c20146bb8d761fe236dc5e1184e39cc49546bb8da61a944df84bf084e1a944df84830f82271c27186db0dba1acc3428e351c7a0d2c4a88bd91a1215ac35d47c18d4a26fc24187c112f61e8436d86b317363e1417680f101e6262c4918855096a024c56f84151cd605aa3e0c4270d4a26fc2418d090cd225423dec6851ffd1e6e35289bf0e5f11f43fc41ef8d4a07bc22b84d2851f0bf414782a683df07bc3fc4403992a3c320f7c1ef0d4a100c3cd827f0e5e3c323cdc6a50d2d100e4d48403138e392c4bd86a5137e066c4ea82d1090e3c5c307899b05e63c7417b842d0bd6259c2fc82950eba2c2c5ab82dc88072294725854913a907be4d4879b138e392c4ea840303dd1eee24387f88807179c1c284fb080614b23d0c19b090613923cdc9d30a8e22923c1c2f305ee0b7c4b3473195ae285a352c41b13a61a9424e87308ef70e142f3842d08e11cc620d89d30e621a9635289d48ecb12bc40647318836274c31085e1114a15044e647139c22294431046ff8ada2fa2369ce4b13511ae672589d48d6f274c352c54b11491a7e1fb8b268d2f248c17482f112ce023c42a467f8cfe2aac2bd8aac8cff15d42bb8aa8821f1ae408746778a0608a233ac41b093d19c61b28dea8cd712c422646678616370a148c3a90522156a31dc03b06a618ec0434661890e3962184c05d0611192e024852e8c3f07840f285671f95100e201858a8c37100c2c745899d1e100c3984131823204c2294c463202514862e28299052e2f246f5451f86ca40da26ac853133203cc3fb44cb87d6138422c83771492122a253c6990c520ddc0518ff8894b083c28380691b220d5a1fdc3e70ced0f4e0b4804b02cd0dfe028804d02d50dee071813e86f3032c1a3c04b012d0c4625e8ad4861b12f45a284a4861305341f6861e85f70d1c1de42d58dfe31ec1078d58858303a47cb42a989f63cda13cc385184d098e2b6825084bf009c00e80fc84b7264c079884c845f38bc1178485090e291a124cfbd0f0508be7178a7f1c5e120c527421f94e612fc543421b843620944088475103508760c484d48437086c7d0880a8437120476a420b84fe0ca20f8c3a915e6129a0f7c9cd0a7e274a0f4c25b03d107b61b18d0083b316dc2dc8a0e839b152447441bf8b562afa093c4b3089e0e5c81a40a985d2258204ac0cf0129019e2fc8342809317142db82c28027033402680991c0a3ca2006c0e31f15002e1e889e71561001e0e086568007012406d800b187e32bc0e68cab000e196c0f68003196e11b465e8465197632bc0058c3f009202ec06c8ca7023e05d427081a319620c4c18c8cb305621ada001ccaf039a) (ReplayFast.packedGroup 6 0x26e45a841b013620cc093877b0fb20a8c229866103361c3c3398a95106a026c3bd82a310661f640938453033619843878673152a23c23bdc09b1066049c29d854911f61f6c466819b0cc21c3c3398a9511e51a3615188270d1a1b92130c77b04c10bae17582619172150c13048358a862a3a175c5ed0a76152441a82eb117506660cc8833906614ec2a488fb090e1f6a419c7d9090e0a8a0ccc5ef0e1e19cc0cc87d9054620cc273419991f60664273478391f60d0c23d8782904f209c15184bf0dc9209e47d84bf0685140628088fb104e38ca280c5ed054638cc24085011825211e3c188278a76152447d848111c1114e51485431195078e014801d03c506662f6853b0a9220d40cc88cc824f22d420d812708a51df61fb8599083e25ec19645018a86237a229c8b5083622d401082bb08a615c404d85010efa23ec81083428efb1b9481082a28a031df445a850113ee107c705810d03ae12cc0d842a3854623e23ecc7d90a86209a3bec09b01f622d422089f703221df43c1c53b0a9223ec37788f28efb3964387867309ce26ea3bdc53b0edf152445146e591d6150c540450181361102229c09b116a3c34220c64b0a92150c4e243438bda14ec3b742a38a862a620ebc491085a3adc75f82a281f709242a1853b0efa1f6204dc895013603ec45a81d706020d0c22980211e1a27dc2208ebc88a7023c080434381f6075c7cb8301116a114c0be89f70685114e45a80fb0136075c2fc89d306f63e5a220c30513ee069408041d7916a03ec04d8501060a11042298101034a0cb42cc810d0bda174c10d849f09a6075a229c50101f60c1445a86e5021a114a372c5cf0966069419685990f061c42229cf1908a5140642388b4813703ec45a809b1f2e2b842808421081e320c086902a8a03026c07d8127916a049c1a1cf970602107c0478c83021a385c3bd412795c20c0414a80211e1a159c11089f71d7a107c0d28342813722d420d8a3509a622d407d8441108e026c28081a5024d140604d88b501f6110401082bb0bda086c2e986e5065a16640ebc1e11ad214040eb4847804229e23bdc40d00423902220c0210576107c78689f71d7a069422046e5813622d42f68021093e043453c412789a617b424f821b03c2049c3278507106e35ca325c89305d2220a2c1c08f14091426646820f1ac5026e04d8a7f1169049e72c864f1d9a1c242a486e50a1239a417582f11109026e07d88b50836026c3bd812708aa281478c845508a7174c29244419c2e27da093c021116a03ec15d84131fb2003c1ac8369071a049c6ba81f51505049e0108369013622d43bd841f081a160c4fa409b804222d407d82bb0826173c2f483931fb2003c04d852d1aea165c2cc812708821812093c5cf0b920aac194409b916a104c1cb84910ba60e74239802101f60aec20f841b0b86049c229860301350aee1828a788137140c2e288b501f600841a181e10136015c15d85248b07041c5f645259da614064fc8e32868709fc49189f717ce200a15dc5010a063e9a07dc0fb116a0d0c2c18021144503ee45a834308263f64007841b0a4a07d450f884713fa15c42e78021057615342178df101f611cc52d40fb86d2008407d45258bda287c16885e900420b0c3ae84470702280443143d38836134a1a1c3d3116a287c42382bd0a49049e2e18343024d14962f4852f0a62170c0c5811101c23b841c6845087a722d450f88470bd2008420d83d30a5a320c4fe886309660d0c7f443d3916a17b4168864b0f06287c01081f5070214942f488b5108e0f4c4fe88629507173c6f888c087a7173c2598a010b9237c464187b302fe0f4a07dc86301f61152325c5e90c95211e2168491108e29fe20d887a94fb106c0e6862494f3103482a4863908a218a52dc8370c4915863598fba839b073453b85490ac2296a53bc8d908f62372528c2e712b528b64ef8c48839b29e423b84810399287e45a840d145a287c5284a73831a136a536c01900ca21a2528ca35112a17b410d8a4f893e0b4441b8dd8948f0c1c05c473d8e7a0b0a51ac8b5081a28b645a8a2b8042043482a4a23883e1cf244ac41b1169218e44a854912ed218643084c310c5287e0c684dc9247092c491824c889f2e942274a1d8c061672235c5c308d635d250cc6bb08a5283e23b84850fdd117e72c87070d7a37ec2e98825097e15c4298837508bd1ac63fd847f0d6226da502cf1f1f2d280625985c70da20da450040f981f21aea07dc0fb148927f614a89e799060b7a4f2c1f51ae922e645c82e71195278e070873293bb17a42978d7512370e0c2c542998532246a4edc305017122d62f689c890fb28a4177887c886710cc50e448f891e22d2398c2cd0e61275604984b502d11cc60d68ba90e621d92254c4b50951274e397808e939b08a412649c782fe04521aec35d02d51b9e37f834c8d470ac45b146398ada1b9a254c093108205ac1d084a886bb37e40b6423386ba19aa01cc039046606f404286390d450df6191837c8c1307d430449bf81c204423d9c7b3022126d61998352935335cc65182011b291f0604b87c0933711e471a498b8af63bd204cc09902c91c2e1f28ea08d1b11ec38542638126098a18ec68d063924f6224893a8c9f3f0448f45c18b8a16ec2e085c70c9e14ca49bc56906da12c470944558966115243bc5b70b72))) (q (q (ReplayFast.packedGroup 6 0x1eee3dd85430efa20b23ddc43f055d1df617888828c9f16f403083991bd5189621f864b0a860aba151c8fb054510fe20d843e8bbf023c3b5443f8c9e023c21f8f070bbd10fe20d84130c9e023c009877d0ac6400c832834b06d6077c39b82790b0a15c4312843f05d22564413896112be2dc40f74625a03617bc3838dfb0fb218945168429084e27e4537477d8c9e023c2ef477b8b323f3429645df8c9615244b182e9123d0ec61c285e714da177c2e18df70a66006c1d888688ed71dac48889128ea7004c45585490ea5193e3278f07200641941a5836b03be070413c877b122e2a4c48c477b85e2212c549884884f3179c13c464f8ef6193c2a488828ef7193c1788f828e1f1c3c12547398ada1eaa399c4fb20311b5e49282e912d11ac649282f110ad19ce17882ef110d186673985848c1f0b341054585871a14c2297c1ad011d121e0708580883b0d7c82b40e581ca03fa15dc08f0ed60aec4894403809a01440b642bb85da0b9c442854b125d0abe49082e905e22594047885281371ce452f8487101d004e04d82bb055e14bc009870106ce12645a0842f0daa107477740138136004c15782bb0b0a15ac380836720d23d7c2014585983e026a297c4ab0e06026a290cfab0faa266c47342af80260abc81f82af0a960aec009809b133a148450785d3135617bc35887068a430e14741840b0b150abe00982af0c1d10de470853f11c5100e27d84018bd20dc6613891b0a5d0abe15d809b0dae0abc28580130bd213ec20186190ad624a473785fb06e210dc585437181360abc2b58400855f1b5c04d84fb002600841b8886d055e042c212c42511b211fc3e8442588ee121429042af8bd21b5c04d8bd900aa1734010835b09f619cc1c8834b1e5610942c283bd071e003c1578c26884b23042128e590e121acc21e889886e32f6402a84fb03be18241b8858a8ce7008404d8bd906b61b5c02a85e9072213ec00985cd0ce62f2403080ed118119ce27d86728daf026c834892b0bf613ec82680130b9a0084154835b11821b443398bc901de401c325467383ea2772235d05708d624da330c0af051111ae0708111031611aa15dc0130576184681f860f914e14fc451452581b60a22290c8190a961f4a273ca4d0a9612064968a768807011c0368523107e14ba200c2950c950dc627d85e90e6e18242008c268577026c27d801308060aec2b58f2b05fe108c41f8e828577026c20184fb00263cac15d8603084620fc06c80cf13ba3a0c1c6851106e23d7c0b6883886e3108c06c8b3f1f720dc2201c3f307ee3a0a1b8cb3f1c92108a15dc4fb0bd224ac28682ff06d624e461340138836004a10cc01906e219cc1b085cd004214342e185bd0b6e286207ccc8313c501260108bc913f61432009c09b0ac6173401080490432004c1b38f2706c2170c2de85b701f240d2009c0130432012404d802108060aec20c808f119237f40ee80271b4e11ee1838a788577012404d802105763e5c04782c18272232215dc2190136158c2e68021058209fc4648dfd03ba08a415d840d065a009c1268af50dad100e04d80490806023c16044038042100a160c0130092104c124821912523ed41608b1d032223fa20cc3050ba617bc3838dfb03de20dc312860f1fda29ac17b89648583192c2a189bd168e139a10cc049002617b404d85630a2a0d9c23d830509a6293c2b1851506ce120428784ff0b7a0dac2e6841f03f2127c036840d0626134c2c882a100420aec08382831c821674362833d20661eec66c86110432222a024c013013617b401082c11e4e13fc0fc841905a201240c58a7888330b0404d83671e4e170c2b1877b08a21f9c64185d308e63e5c29242c1881a004c2f68413004228ac24f8419083e0b047c985211e1a09fc3788e170659148664185ed093e09240808929022205fc399882d0a86214a20cc2490bda1062160c09b0ac614541b58413090236ec0098021083e0b04484806d1d6a07e408382830d8a192a240c563004214546dd8bc88807042c46442498492150c2408403090e1f42240c48113b111ee2b180210a2a143c1b5810b13f50c16290830508f6100a290c48108ee29ec2a188e888d713fc0fc804888bf17bc38486b31c6a25c4173895c880729742a188dc860b292c2a188d88027026c2b18bd90bd241941c884fb004214842e685ed0806004c1688061161611ac14c80ed000d004e2b18bd906b60dac20690651e0e173420f87cf060a069457a832d13ee004c4948fc5163a2b8447f44038136158c5ec85e920ca0e4478380210a4217b4080840305a206cc030846b093e086c33084d3102a3762201c09b0ac62f641b5840d20ca17a478385ed08260084290841f0f9e2424182845f03be100c39b82790435117e2b18f0d04fe37f43be88030499100e206856317b20d6c57a8b0b083e2424783810106d641942f481df1f8a1cdc5708c27070a0e3c6418e170e6617a461383851e0e39643848ed30d66117c201886e904f283423d8a1087230e442918c26826b04d4513847714491f6672c86250e122a444ef477b81c203f402886728e1f3e4c126467380421454287837113f519866488d210232353220cc2d1036604046908d4d09aa150c0ca420b9a1a0084786869f0415102620c8409017111ae27d85e90b9a00845858435000e11aa093c2e712c5) (ReplayFast.packedGroup 6 0x1efc4f087b8837312bc79581ad1e4606e449582a915de21ac0b480e3020506e65468403033309045754015802a19441ab4195832a06642a5877d0a9620b20d9c2f50eb5066600086b1032b000409a801305ea015c3084135800222d208bc6cd087903462ea85d713d5015e6fe84fb0ad607dc17f85308003000421f840d00ae163c78640578002034402b844108360984084c5f913a5015e21f80130bda183c2068001087e008409a811700ae3f9417588c90afe04240688367087e159c1b080010daa11cc22f4057822e104c20f80130bda0b2409a8f9300023a9420d80d1087e08ac2c881cb10c60d9c0ee81b3032a01b46a38cd118ba350c6a5803b00ad045e09a840d08360004068843f0042066441382770536232422981e5022e0da402884911441066621f8413083e004c000840d01a2159c010870f0b1e088450e819906ce08643818fb112cd066609a841b0002034422981e506d23adc08b413581a204d40b7c36720c504d600085d30836066208bc2a30f060d0c34683170a6d015e12a89408003104c21f80d1002617b402b80010966045c7ec82cd001e082c18541178ace1ea2000c057083e104c068843f0ace307c000827f0dca006c3e0400180ae103420980d1087e159c60f85170456164400985ed00420b243a9830b000216647f28dc702de045c6be8531026a0e541db8d63191a37047cf823904120fa46738d9d017a07a208bcffd03ee367401481b9077a37041f48116826b371c2c885851afa36f410185070ca900060098057087e0c2c0688567183e1d4c2f682c90826107c28b81351f2636a42b3822b0b221c3c30f8ffd008e1d0c00041358026015c21f830b01a2159c60f87530bda0b246d48413083e145c2c88d63041a36a4115870f04a23ff44328001800235f202bc41b01a217e44e9843f081a03440098021039a16641678fe503e604d41c9838d072a23bc39f88270476088402b8df11f62114202bcfb100ad07362b38c1f004229e41bf81cd1d56044a0e6c567083e104c12880970032044a068c41301a1072e009830b0a861d3c6be82071b5107160288164826b3ff40fb81cb0e7d034621f80130bda183c21f8021026a2324013840d0772004c2f682c9038a0344206858e81a3008421f840d026a23240e680270772004c2f682c9083607146fe81fb0492034413b8fe50212106213bc29d104d03468318399071a0e5c3a08dd11baa376c6c280d11acd07163278dfd0b9a106c2b380130a2e13ec801906505fe0e641cb85c11bee17242f381c50b3215343a184811ba237546488db10e1636120e2c0130c3104d621f80130bda183c20d81350546174c28084bd108e20d40e241cd887e159c2ce41c5908e23c209ac5ed00260b24206841b087e04d401081c51fca166416781cd04ee39cc77088ef104e199a167c5e7070a1dea13bcfd90a2e17b400982c90836164416787530616199c3538dc11ac60e4c1cb839d07d236fc6de8509066e141c13b42cf83e604dc1bf8393071a0e542698dd51922359c69e8dcb1bb2083c250850711e1071620f840d004210fc09a82cf017215c420d85670762071435381cd0bce0e1437285031e411b9611489228d4f1d4c49f41c58ace04dc0e2892303ca08fc028817f02c90ec620f841b00261a9c23983b103991a9e2f68013059210fc09a856704963ff468582cf0a2e08ac2c886a70ea60c2c3338da91afa0e74000c00119191a9e20f840d004202e42b8841b00260dfc41b8a7c86ff0e143dd42cf8836159c00982cf039a0e1435342cf8b22159c20d80130bda0b2437282cf04560dfc3a9830b0cce36a46468dc7072e09644408dbc86ff2874206841f00420dfc30f81e5047e0a6c39f80b886ff0dfc4bd84028dcb08ac009824b1ffa3b842988d0b070a0e341ca84810ec10c167ac8978859f0e542918530826b107c20686e5087e004c01082cf119204d45b1860c826b10fc16780130f9e1b94182841b02690b3e372880f0836004c2f682cf039a127c0d98d4d032a152440c48279fca08e439f481982022fcc690480f802610fc2f6860e8c1b009c00c903b027602e2182c41b060a117e009901b087e106c2f787071bf617b4164830b00422324013838b1bfa07ec22f860d13fe087a22fc0130e9e150c4554135a0060d2c22f88450269117e80d845f1dd51f3e01088c9004e00646fe856704fe104c04b824d04521f3c37d813b20751d866ed8db11b96324412c88808dcb10fc00985ed00421b94464841b059a082c3b0829d02121e8c7a54761802617b4166820b0366008446480190fce01b40808dfd03f6217408484131fca025c3a18761105e0b9c41847e79bfa1dbe0fb82788dcb10fc00985ed059a082c37280130bda0b3410583850f9e106c3b787bb8f761f4e2d985c08f77062c3d182de83e707cc2988ffd0e7d1dbe0d980130bda0b3408087530616352468f81950a922fca372c5d30836114c00980fb0bde1c1c6fd86e50a8614ec3e988b08dcb1dbc43e466780261d4c33346a79e5e14c42818ffd12450d0e1a186e48c4b2a9466186a71a5911062b1802109663c9c1b382191ee910fe20d843e843f087c25e8f02887f10fc2e687bb0ac63b74312443f883610fc3dd808f08811f6e1db84d7073d1eee20d87ba8fb312143ed445388a614ec2a488cc8fa73d143e8c57b03dd)) (q (ReplayFast.packedGroup 6 0x3d1c444409d81b635e412c80d518e601640678cdb005e01c406c8d43017619b4313809d1b0e0fbc0ba8680813b02ec06d80d5019e336c06c8d4318e600bc336809d0c523cc46bc80e31a6e052c16780851aee08ac71840e38c523cc431380db1af203546398059019e336c03880d91a86038c0ca8d7d1eca1e840a382cf05b635da071c3ed07d236046c18415076d02763178ee50c523cc47a38d7904b231cc02c81ff1aae00dc04e82351a2e051c0a582751a6e064c07186a916660fbc6c341c781b635e412c80d518e601640678cdb005e01c406c8d4301762e745cf838d1b020fb41cb8d850cda189c314862f032a1a047988ee51afa05d40b88d871a6e071c6ab809d046a064c0ff8274838f03a40568715190617ac15c81c70cad0d7e6a18c7302323a9c68b42bb8b961ae213ec6d10d5d09de23482618b7a15ac1b2850c844b15ac2e68093044a178c2de82770a19089604984b50ad617341128261004e00741af88411c1e13c41a285f9181a0d72130c225012615ac2e684071c1e3b0457a4225844a301c39182612059089613e84b50ad608942e9427d80fe1c8a112c2610576089456f80e313a9089625a85cd0ad606940968225179609fc302832504fa18442da85bd0c5639ec2f983f90a5a1c22112c093096a15ac11c82248e470d9442042258b9a089430247179bde1812333c1970ccd195623e86548d8f00044594633897e1b1c41243fb866a0f0c1fd8633010d1c2e23c84750fe51c26000867e835339040d480b88c271c2445444038806077a2ebc301052a175c3094709920a249a383cf27093d0e1e01183870865199e24186668df70e3c36d41dd9e4e086a0edc1dd03b600aa373c2c70bca0b42372cc5f04123512356c3eb0d59114e22987c48a9b37ac27e83bc856b0ad42a682ab0fa51b8e02e807707ca3c4236bc16d02d2038c02246bd8d7a2b1469146bd8236047c62746b188ca044a346c00114e115760f085cd0ac615746c98b248abb023c592449389261d92237c475097e109c2ae44698b9a1a320e3c46908de071a123cfb5048e3832060c0c111e91ab6062825520511a9e2368b04879f044c08a8019015e01b21e6c3cd079d1a9623c847d11b9090e12182868d3f35ac64b82011b190a2e06b828a890b3ac4228413f890a04fc803468d8ad2380a344c5e50be90db61b69036853316e414c46779b020fac6c346738936396a15dcdfd0056077415d4667952a3944727436786ce2d02117c97703361fd202ac50d0a1e0154117465596963eb2186c4290619144e5688e510a250afe23082be8c9f2ff41de42998b86171c14c4625921e25aa174c92705d225aa207c0db0172103c14446238cee3b8c6ba461f8442416a30cc0b70b1d184e180875c8863398c21881ec8c233aa42a7460f80523bf2251cfc91cda059a217c4c309450df6759837c87fb0ff47a04233885e08ca266c8770be111ae1b6846a82f305e4266460d8bb61e6a304c14704b509b60b4816d01c62f52033c067060209b457045ef99be136a2f6c2e712d9177e5d48dfe8baf17ac4f345d5801e0c7c03045d38b9a2ad428745c186d60d6c6d345859ed63c32054c0a9123914fe2b5892a85e3213c178891c8313062405c45378bce0862290c23519d114763ab88c28a2711f472f426f815e144a134c26904dd146647e87df09062392284c0a50afe0932136c23d1ef509a61348a3104d209b20ccc04d0331140651d8a3709062012136c26d12651396272886f085621c2273cb63022a05fc4fb44e58852109c43944d188220ef2267ca61069e28ea254c4b511d912961a786e2890b088c39f448199be13947a5447f85ba1cfc187447789a629c46ec445f90aa20a21c3c3870fa50a0e26884cf0505114e17e87c6887f10fc62144339abe10cc0154441865e1a7c194443f8e6a08043124437886e146c28e8dd2886f360428c8d88884b0c7c11182dc883b0fd4279441991ae0ea447b43b181b2108a1c2cdd30a3a36221bfcb0f13ea23020f9ce4f1f5603c40f9437389561c0a1b0c7c908ee1f2a1abc0511cfd0d0e7e78944867704545828fb11fc5026608a8b051f6202bc0bf8098834302f40d043398bbe20e2185c01f0c190bae25a86e6859f02f435242bb84c2282a151c5030c1109de2fe833884c313f420e424980e6250a004c05d001108662fc8f088407016430941cd804e38fa019c033094906e605a8f8e834300ec39d4195818e1ab209ac0c70341045e81c905281a3034423b8485100103463ff847f1419024600e809100a63dca02bc33b00a60dca000c0010c22000400981cd026a1f9c7ab85ed00ae15ac0ca81b909ce2f641a5820301a2045c4ce42038bda004c09a8057039a1f9c2b5819503723cac5ec834b1eae152c44c889b03de227c44b889d075238ea0e6c057026a000400985ed032a080c0e686108407192c2a586d6839b023c0dcc203059a06e202bc1350002004c02b82190ad618443918bd90fce0d2c0e6899d152626aa0e6c013203604d42a581cd0bde1c2438386b30d7a148446c871711b508660008ef70a96411202bc00100ae184208bc623022d015e09a80130432000417a80568433000415d86890a9619cc41582ed0fe1081e37d8f7a8407126439841f3869612a20f4c7a305c1049e0938976839b152c29f8001084a06cc3ec84368397) (ReplayFast.packedGroup 6 0x35e43a18d7d04ae25041158043846208d46bb855d1aad01062098d7f1b02051c00a8cdb005631cc01780bd1b12053434c86a11e6218c4043808510160f0c11587411b0615340f183bc807b0e5c6bf83931b020ccc0108147001a350c278801519b600ac63980bd00e200dc5ce803d0112202c6bc874105160df43eb81a51afa09742a78d89061205ec060403d802a336c0158c73005e02f401b86270c523aec7988b07010e36241e083f7084500ae1ce800d1a8600ac2768d871b0a0e646bf83951b021fe434c861d1f4a04b468b803d1aad00ae0068d4300563e9468b402b9b0a0e646bf800d1a8600dc078843b02fe386422a802b096a055469b80e51b0a005466d83c31466223425085011b0e38942fa402b81e200346a18e19201200540b580e90f46175c1ae4015802a0f7c0068d43008205840ce4015801a350c020815d1a2e0054639811d1b0a04cc3c6809b1b0e05fc03c802b0a9e0c8c6c486071af900ae0068d430082057468b801518e604746c283931b020e5c6bf83330266026c33b81531a6e05fc018807301be01e46bc8743018a080c4678ebd086d0056099800d1a8601040a98d3700e6057468b80df02c200dc021839901920e741ca8d7f08aa36146c0843b00ba0ccc00a8fe91af2082c211802b07ee164c6c44133801a350c020815d1a2e13c46c2811d026501060068d43006e02946398135036213c46c2811d0082345a09ac00d02fe350a099c0a518e503f624c81008183361c04dc46309a501060258a3e8057026c708845e802b15fc5958d571aee010428381bd002900360068c730056345c08d839d1b0900ae0068c73002300dc777400d823e36141c9802b00be064408f8d850182361c08c8d1701c2030c6c0800d1a6e04cc0088101087211246bf8035066603f412f804b19b6052c1fd863b1b060f041de40118316051c05b8d371b0e05d407080c3127a35fc01a801102260b0c2f281351e86308c24f8cdb08220fec1dc8d82826b361c24c8836802335f469b867700b22e745cf845708c2119c0088b53100504ce006805f0322047c6c280c10232345c07081110266336c2488c22826734dc6c380c3029600bc0708037127a35fc1fd80e59dda360a006c11f1b0a046468b80c3030a003466d80e5028e3c7a072cc8308ae3604070802f01ca360c49e8d7f1ef20f0c46840e5830a027601b8eec8057017c0c8811f1b0a03046c381191a2e038406185c70b7600ac66d802f01ca0ae414a82971afa24f46bf81351b0219dc04e87a11a6d02766c381750186052c0918d7d1b0e016404e82291aee0974099413581c22e745cf84650222320c0598d3702960fec6c1833f0d76355c11480391aed03960158cdb00be064408f8d850182361c0ba81191a2e03840618fb70f463ec43588d3708ae360433b814b013b027469b8d7d005e01c46c38059006e0fec37a8d830d323c2c7988f11010a095c1158d791fb60a22015c5c50b76017c0c8811f1b0a03046c381750232345c07080c300b22e745cf804b043a062c0c28d37026a3ec4358802b09220392015c6771b02115c0398d7d009601e40a38011039e00ac19883771e163c4412b8d790476088a008cd811aee1e0433e80111c5904d60c28d3700e6062c6be804b00f2361c0ba80e1052a0a5c368810d01fa0cc40a381351aee097416b8133142612846c1833f1b0219dc5ad413389860b5c03981331db2132209acd7d0322089c115823b047e35e419381ff063204d446384bb1189087602580790b8a16ec0608b9d173e0d7c3d982b9052a0a5c13e845708ca35f41988d810cee0ddc785867d045235da10ac1311a6d07466c2811d0f46345c14a883a833b2e745cf860481c7051c0a7814b043a345a060cd4304ea31ca05dc5170002154204ec93d1afd0226108880a806f02ec06780d519b631cc01780c11ff202746c480d91a8600dc0ba81731b0e16246be40378c5a18fc3148f310c4e085406080d518e603646a180cf19b6036c6bc80bb0112345c0a78037117a06741678d5704560c646bb8b25038635f41698aff074634da044c0e30c523cc406080d518e6033c66d80db1af2074404483c10fb508761bd8d36811314d4044822b0462355c7188d7683a318a479880d518e6033c66d80db1af2360c0e88d81071a1d0c6bf83c310f2365c044822b046214146ab83571aed07463138ebb013a362481185171805038e04e8d8901b2350c0678cdb01b635e40e381d11a2e0e4c07141d18c523cc411b88bc838f05d40b98d871afa118c33140e39b0218b431f80c1013a362406c8d43019e336c06d8d79017602bc07183e50cee360c23184eb0cc608746be8d3706321d22071c6271d76038c22b89be81c70ddc37a8f79066235fc6c183cb120d030606a8c7300b2033c66d802f00e203646a180db1af202bc0568b9d173e047c08c835f1b0a345c4df80e108ae11942318d810cee361c0ba80e30c4e3d1c75d819501821bd41bb8d7d1aee35fc19882bf03a2014c01540e3817621fa04ec0d518e6033c66d802f01b2350c05d809d1b0a071c6c380e31ff209d608c8463090e345a071c2751b020fb40e38d8701b635e412c80d518e601640678cdb00e203646a180bb0c4e038c34081711a6d09d604e83931b09071e0e38d7f01b635e406a8c7300b2033c66d80d91a860fbc0ba86a90327)))) (q (q (q (ReplayFast.packedGroup 6 0x14c6c140858022345c0bf8185042a350a029c0111a2e31cc018800d010a3fe43138ebb09ae36140298d7e810b2e745cf83cc80a71fe41db8d80807300e41ce8c728073014c6c083f10022345c01b80c30136189c3168ebb0c7e00e40a3814f1ec2336a01cc3f1001a00dc1cb8d7f0182108c0a68d890b32071c6bc8eed00720212060c00d09be13ac0cf81751b0d026e06180111a2e00c40068ff880a7004468b800d073a31cc01880c31e6a36041ce8c730186004468b80311a6e05c40a48473074200340cf83971ff204c46bf86271cfa3aec04e86f5031a19da01dc3951b0100e606383ac802b00044084011807636040298d7f002200541ca8c73006a021a00ac6290c3a00ec6c080531afe00e40088015006e0e54208841b18e60d1c708803519b6026c198833f0702360c1e18a3d06a9026e01d8d81004200e4708839501c2014c6bf8b9d173e026c2e385bb0b8a1aec6ab87410a2200042838902813700ec6c0803700220054208834719b60084316863f07e6137c006809b1a861adc69b80c108da1a9c3a585e90e79030600a80e1030a40f401b80390076360401084f301370fcc055403d806a19b201dc015007612ac0298039089a039c24784391afe0ccc6c2800d1df6350c265803c807700ec2088014807700dc008834719b600e46c280531afe004400a800d1d0231cc40686271d761fe46c384ed031a3d946a180e3007502160c38d7c80a70e6463980110fba336c1c68d8100a60034406862d0c7e19040428439036d021601c8d850022005426f800d0916115c22c80e11df6361c5998d370d6e350a01cc01501fa00460428d7f0072336c0ae8d4302ae34dc0b88015028e137c006801118e600d40618f35033d021601c8cdb02ba350c0ab8d3702e2051c00a838d010a02261cc8c72810b137c00680c3033e196c31f8f47010a39846ab4085809e0f6c5ce8b9f0efe08fc1238d791aee19dc4114039813634dc0448d43010a31cc01c8d7f002a03041cb8d84818301ec05e814709be003401b880d0c5218b4798863f033e0eac0b98d871afa0fd434b86f91aee0b3c6bc409b8112020400a84af1ea902260428c73007235fc00a81511a6e3bec22b800d09da135c6c38d83005e12846c0872907e606aa042c039073235fa01dcd3708e600ec00a84df001a010c0d0880d0782360c31683f10c7e1adc6a184ed074a3bec2f589e9076e11c201cc14700720f041e18fd91b0500e601d800d006e010c7778c72802b2e745cf8015079a00e2021c80d017a1c6201cc01507e200dc211808919b600e40a380851afe00341db8d810666026c6c2839d18e6203434a862704563aec5838d890b32010c6bc409b810a005401b83b708e63bbc1cf4089802a0fc40604015810a35fc00a80371b0603847778c73013603fc02580510112336a04dc0851afe00dc7778c73006a360c00681470136336c40680bd07861c6204dc09b1b0a03847e88d871b060e4c6c083e5006e3bbc63980851afe00340ae81571a8634dc06184a110ce1f5421b85410e861664410409b806e3bbc0428473073e0fcc04d8cdb0183012c58b81630339026e01b80151dde02146398d7f1b060cd400681a1017a0f0c0a38de90a0e355c02881b68113355c3a085071b2d021e639800d00d220343a187411e52336a042c0150d2500e60808015807200546c180411afe0cd421c800d08ae3adc0b18cdb00760f0c1a986910ca23aec3188f79101a36041ca8c728083003426988151b0d005600a8fd8807b16046c3403989ae005401b838d1b02360c19b84491b0a112c21c800d000200e421183f507ee361c6c48459160e29242464039973a2e7c01c85970c0900e67088531086e00ae00089d0802b2e7c00a802b1b0200e433585b9085a17d4714868d1b0d00ae00a8d85087200340158d4306c635fc3358333085a132c6c3840514e500ae00a8b9f005600e61ec87aa805f205c406402b8cd610b477d4015878210e40068b9f073a11246398d7f006a00541c98d81136a1944318880d1ff2336c06287af1af100566bf839d18e6350c0618035001a0e4c7fc8d810c5218744da400d801a350c0158c73007a361408e8d17074a03840bf8037005e102c020801500f60544523813c802b00e46bc800d1a8600ac639803d02fe00bc2058037205635dc12984ed1b0e137c6c2811d1a2e3bec22b801519b602f402c8d3702f2360c0e684d0808300346a1802f09da361c20884df007235e40158c73007a361408e8d171df6115c1d280e102fe005466d80bd00b235f40878a0704ae0102017c00d1a8600ac639803d1b0a047468b803702fe06c40a88d3702be051c77d80e1002a336c01780bd1dda360c7058d8703ae0fec49d8d7e807300ac639803d1b0a047468b800d1a8605fc01b8b9d173e00e420d859b036206d42938ae6807300346a1817f006e2e7401c8411081640ac1be800d1a8613b46c384df005631cc01e8d85023a345c77d8457074a03840bf801519b602f402c8d7d021e281c12e804183a20edc69b81791b0500e60068d43005631cc01e8d85023a345c77d83a50bd603840bf801519b602f401b81b10a4e051c0a88d7d13da34dc0dc902b076235dc37b8039163a355a01ec00d1a8600dc2788e17002a336c0158c73005e00346a1803707260e5c010803d0b2210340208599164e) (ReplayFast.packedGroup 6 0x3962cc852481ab15d431940c981a2035406484cd0fe9032606487fb0a8e1f3206ac0d101921fec3e68e4b0a82035407240e78836392c07240c98192106c07380e4819303d406887eb099a032207ac6d901a10056168801481cf392c06840e58fda1fcc3f7870b084e039407387f501ea1a1c21e40f5869e104c3f540e78fde158c36186b31c6a0d2c5ec87f703de15ec31940e58ff61fb43f7870b0fe6030431940e39f5e1b9c2fb40d58ab21fda069c4ad0dfd034600087fc81931fd43e680c90a7a1fda064c7cd0fea15243fe863d0ab2392c3f687f30fde20543858e531f7503062ba81ee817f3ff4739824a8163271c5b1832c815702ac1f383ef1bc902ae6f183e91bcd02861568112813b30b4287409b84c228ba044c3030659021e2f58808805f0b2401740858c262dea017c02f001901fe7d886df1c4501ee23e84bf1fed01a6079894880a7254c0f588a68087344c68e820118a1010621481f2807326fc08880ed08a100be01789d0802b392c00988a90072003472582790026274428d80150e86082442f8c92807300842e6803909f600cc0e0876f002a018421a8bc9200606ca01cce71006700cc83183970066418c20d8ce5071a21ec79640338a3e000472585cd006600e4485890d11ae223c0d989d109f215cc02085110a2a170c2e285b70c061c0c47288f708520a440918b4f11590106725851f000200e40d989d111ae0d2c485890d08322f343798665078900e60d980011c9619fc00a80410b0e00e2020c0011c9600cc00a8287205e163416a8e7703fa2b841744039807208441068c6e8073322c1078d608067392c28f8001002a37f4614904d069613d427d89d103f200e404080331216243446b84190ae619642ad40398ad637f482684fb03f200044e8904f049e099c10980331216243482485730dda1bf42ca40338cfe161c16a40158732005472582d11eda1454301851f1852032472580010a2213fc2e2801501aa01b47778041064200cc00c8039044d01060b68cca807314bc09f403785120cba00acf6d002a0e64288906909fe07e200ac0151eda000472580d5005a30a41448d0b115100567b680011c9617348318ce520ca05bc1b5839b0b8616f42db8e15002a27ec08580e101d2397416680a500da059406988a51a16106c28c8d20802b3db42b1801f002900c600082c9006100ce16e82e88063274445989fe805f146c1c240158a2a143c1b5802d015a27ea008c6bd0dc90036017807f00a636140088d17008231cc018802f0072350c00a8d83001a2e745cf833508760fcc0198d57006e18a44068069010e336c3a1804d067a066418d8b16806f004468b80531b0a10ec006804118e600546c18335006200cc6ab80391a8600dc30e864906a60f041e18cdb1f26051c0a980430dc1014e1c9802e80830e54017c0391a8600546c180111a2e00346c083e50082014c0a3802f073235fc1ce8d8508aa10ec37a88070d322da432488110dc2004c3c5402f98e6004468b803100a6051c02080151b06360419b80391a86003401784a719b619240a98d3701be03d2029c0391a8601ec27884ed09de361c02980391a8605fc00a8d830022345c08a87a3143634dc250825a80a700e46a1807b09e22e745cf80530072350c03d801109e21a242778d171436004c452407b8072350c0bf80370361014e14c80111d0e361401c8d4302fe345c0068037035e04546418f971cb634dc45283610c8604a4068404188ae00e46a1805309e20102029cd811b0a11646c38457008200e42768d42807f0b6c1144039807205d400a8d830022345c006807b1afe00fc0428053073a0e4c6398d8101863fe47a386e280a7361400a8d8300ee01ec6bf803907ce05d4042805318e6004468b843b066a00341ca84cb1b01021601c809b010a31cc1ca839d1b0211646c24085814201ec6bf80151b0600e41f3800d013a36044338089010a35e4010854f086d027601b83f3004202e4042c0151b0606147ca80848137028404d8c730022345c03d8d7f007e00546c1803907ce00347fc86270c5a3aec32086f51b020e4c6c284e11631026e00a8d8300f635fc19a80390022345c0068395073a36044ab8d84811300dc12b825304b235f46bb8d8900fa1bc203dc09b013a34dc03d8185011200546c1803907ce05d40088d17001a00dc02c803101863fe4313862d1d7619ec058863f033e02e41fb83f31b12360419b8f79204612ec2be83b4813b00e400a8d830022345c25081310111026e0088d17028e053c3ee8cda80ff0e346bf405380b2030c742803c8087037c69b40398072361a01dc69b032a19e201cc03707ea00840c680b8802b00541c9803b19b601fc6a180111a2e053c0298d7f007e0054006803907820e740218c72807700ec03f8d43002a0e4c01c407f87e201fc01b80aa80a70e5c00a403b87ae0f540ce4015802a3a7466d4015802a350c01d8d87031a027200ac01518e600346c28a431b02203431686410c5218743138ebb0742014c6c380111a2e135c1388d7f08ae10ec1998e99091a14ec4694015948636046c280111a2e00341cc8d7f087600546c384590ff21a6434e86490c8203dc2468d3700261e8a00ac4ed1c32384422a801480770e8402980111a2e361400680bf02ea053c270819f0732196c6bf8f0b0ff200ea029cc73017a)) (q (ReplayFast.packedGroup 6 0x4743558bb10f5906660cf81990f1d067e03b8071078e047435586c90ed9066603987b10ef215e43d241958b9601dc03a87890f6a1edc2af865f0e3e0b9c7f789610eee179414a864e83231e3c173878482f301dc3cc81738f2e16943c8415b82b6172c0b981758eaa18120b5c16b02e7050c57c85f904523fca0b6c49d002105ae3aa891482571dcc3af812b0022126c3ac412b8eaa0044239807300ee01d44988f050d9e0d2c32f81ef13c21d9c7648bd90ed1047603b807100ea1d8a07cc2ef0e5902462b6809081633f2c12840ad80023c6a04cc00113950246258809080db0004312406989fa0d22029c61f011d010e0d2832c805b3ee419740118c6a05ac72d8457079e00b4008819f02d6115c72d8115016202dc59f402d9cb605ac0168563154e115c08984e7125100b6016819f02d6115c72d8069032100b601681a1008500b602980430966396c31084430b7616dc2f081bf0526113c04c80a5005a3e8c7d28359015a40745c781fd148a01b416d81d28133396c04c80530c4217841ac816d008612cc221844f0c4206fc2db85bb0b6a014c008819f1c22396c2e583250366036c38886c1084640bc522823d03a5010e0218053899a0652021c16b0086121412f8f6308ae18d436a40438732396c708819f00a606cc192809906d22a6c0b580f90c6a004418f8457160a3ec405082df087e047434f804308a5047622b84bf10e9010e22b89a9008611f408e885b02e5014e0298e5b0365014e1cc805281f305ac22b84d30023396c0b58457079e00440d784ab0c061564205816b08ae396c07c8179071503e672d819f02d6115c553839f00d3019408940538d8a0262008c1af09de05ac0cf81af09d2026472d81b7065a115c06d8199095612bc30185590836102c3eb858d0256106c2ac8ea50202115c31085bb0b6e0b7417f8b050226032400881b901f2214c029806905fa2182029c10100a605d20dcc10119ae135462882091a3903e622b80f908b212220dbce1102d6115c35141af9cb605ac22b81ae833f10440b5845709a6067a0d9c63503f9067e0b584571cb60f3c0b580c901fe11f40cf809908ae396c0898025125220dc0fb89a8833f06cc25a84b10822067c7128620833f05ac72d8101019203fc23e8457106e34a4034819f02ad06ce0b580c9082203fc23e84570c7220dc2698c38835f271c80984f283571b7c05085c8833f115c215860909c9061e23c847d132905c608080a51f4a1b5a0a7c0a51f4a3e6c70081688133053c0b580c9013211f4054863d1146133445085390836229a04cc09902d6115c72d8fb0813305c40a7809902d6115c72d86df0dd2061a0b8c0991059053e04c882d02e205ac06486a50132053c0808e5b0192115c07f8197138e343a0b8c0c9013205ac22b8e5b02e22264448882d168612e40898115138e067a0c3c16b08ae396c08989c7030e03e20cfc0f909e6006405784ad012d05c6064816b08f2226204cc17102d6115c72d8099033d06867588c088133044c2738098833f05c40b584571cb6045419d80b1016e12bc59f4099803202620b8c5cb02e2178c175864a82d705ac7d9889a833b106c25b41959d56392c72d81128323392c72d81790da9061e08980b100322a6a0bcc027022505d606481751899014e02981eb108615dc681405380a6273a0bacd1b023e341a034c7e900d2210a0b9cc770236271c62d41718b6a18820b5cfb302d618d44d3416d83fa1b12095c60f02561b520b5cfb30a2e396c0fe8e110d4615044d586211cb6252c0f580c902d6257417e8d8b0a7a269420d81d90152120c4c8416b8c4216ec72d8b0505bd058623e860c82bf29642f8415d832e01ea0abc47d0cd101b673a806c829f2264079882c829b11d434340e7914e039c239814d09361b0c359814f069638d444c414f8bb612fc2b184570a2a183431984e305e615c436e859d0d0a320c0dd845d05ca109c28e414d8936158c07384730d861acc0a6814f1c6a0d2c28685b70b51053e45782f911850536239860c81cf11cc2668d09097e22440738899084e19a20a5c0f30ccd028607580a08293140c4f241418002275a04dc5ad028217ec2fe8af90806090464481871f22079404d8df4827f1ccc235406786023e5c0338f7b026e103a09ec2a70b4e1f8209ac5f909f617342b58dfd013a14dc2198295070d04ce11c8f6b0b39043e0878584825300641fb827f13ee0c2c1ee89cc821f082c2b59003059a0e3436d40ff81fe02a6054810f01fa27046848e4b09cd03f607e810f1a1203fa07ec89f01fa152c4e140fd815203f44dd856b113e04a42f08bd90df61882094c5411379043e00089c31c9607bc0878987135e0ea409489c1134620dc5798aa0821f043c44f41318d661b2c020410f8252270408789bd0a8e3cac4dd412983de043c4de8129137604c44d180ff0c6a18f42398995082626bc41b89871542391c7c241319c9603fa094c10f137a02a46fe812913461dbc00ace4b002904a608789bd0152159c60f899520060d2c54989c3072e18d2087c10f0026270c44f85411382392c4d1841303de13e42bd81ef130e10bc4d7410f8252043c4e18e4b106d04a64ba894f05f220f438e8683113e07ac152410f8a86227a054c2f1011e02a207fc001138503f62a3889e81ef18d42b186fb200503d60f581fd0019) (ReplayFast.packedGroup 6 0xebc01d8071816602d426d402f8bf237f42b585cd005e01c41d7829500aa13f4055810b03b502ae019802e80e300bc019802f00e22dd409a856b02662dd4051847f014f0a744644071814608e471b81e8807711fc2e285bb0432045c059830e805f15ac017809d2016143c2fc8dfd06b600ec03890392076045c464903101de2d5c5858ffc80e307e47398edb000d00ee01d802f08363c9c33885cd096e401201dc02f201601c401d80a18bc218d41c785328077402c05186d31bfa170420d803b060e000416481dd0e0e11da01dc0a300760c3a038c02f20160d6c2b5809d0a1e028c03886d3119240c409c813305c501c6017900b06b63c9c3388dfd0146106c05380ab1ee20e2c18780a100e102ae1d7802f08f6029e805835b0ad6027481c903b119204ec53c402f8ad6171427d802f05ba04cc0538001014605bc28f80a11e35029e2e2802f05be356c160402f805e02dc2e28d5b14f100be2e284fb0b6e17e42e68341005d01c62c78307000207ec038402f89f617142c78d5b0b6e028c2b5859d05021f0c52380010b5200ba04ac41b0b22025407f40978e1e08a400d80970161028e0878b7d0ad617346fe8f0d07ee232420f841313b604a438b40a18bf20674828409581ce226a03ccf9d0b3901be52a857514ad01a62f6895880770b440034003800600ea004c0030011018e0018f88809f000c59b404d8006191a025c0031e2101260018e8a803300645fc4007809613ec003900b00922c942868bc11bd6004c0108f2b009a07d40318383076e14ac76f804f057a0ca4195866101ae02e2031c4fb1bd60bd4741404f84d2090c6d58d991b5e36cc67083c30aae2902026c4fb000e37ac200404989f6001c6f5900b0bd23f4c15e8370800f0d6c010836b0da217a4003814900960e440308b0b0a1603b40244007870600842f485cd00960e44030835b06d61b4458580ed17920a8c00382c3031602e420f858a8097008427d85cd0bd23394834892b05520d6c2fd88c101da2f240fa8f7c805317a42c5852c803b28e451b8ac9147500662a28b1e800b08ac17680ab01ca0014025400b865a0b2a002c3eb07c60f9c00c8393003a001415b84671ede044a002c3eb07c60f9c00c839304560074014800b009a001402782b307fa06ac23082b4809f0f8c00283eb07ce00641c9801d045600a4005804d009e14cc03481ab131a03ac03140698fc6018e30c8176809f0fac1f183e71e820062026cb03178608c45ed40299e66088a00ec22b1b5a0074718800b0a42359200ecdad0456367c30a822d00de359200cc0190726373a00cc3931b6a007400f801901ba03ac07680e901c234fc6928029056e119c4e38d4f074e0c546c740299842001411585c90c6e36841188ced019e013c04a86f11bbe051c6ee870d0326194a00ec005072636d4610822b1d2a377400e8029009a320c0508b31022634fc6a782a105660adc6c78205074e09946928da10c6e38742e4404d800a0e4c6da8c210456118423380631b4208c41168ced1ada01e40268e5680c73a540028393184218dc0aa8177021a125c531405f986a0402014c3930456124474a8ddd1842001464180a11662044c69f8d4f05420acc15b8d8f040a0e9c1328d251b421114812401d800a0e4c61080290046007402f8df109220284088811306fe186202fc005072608ac02f846108ce018c6d08637072e0d22031c01d184208ac118822d19da35b4027806903cd017e00e8c831662044c69f8d4f0566363c1d381031a49012e002805f07ce0fac1158131028637546178db902560564678804b1a4e018c6a881551b4a08b46b8804d1f6a0f741d940638146029c08c80630c5a18fc26081a2809708ac0ac8cf1185e00140258163162505661158235046235c47188da4825704ac5de415582fe40ca0a1c3eb07ce290c09840ab89720fbc1f583e7000a02ac0a183cd1fb102ae37583930155050e61d8393185501be026806e826308ac6f08db7026233bc11a82311ade38c46d141318456002a05dc591017504ae1598746823b0fd40c4411b860604dc044816702d2390c59782e081f312bc2978ba90eca10741418421040d01de1a78a9f20bd01d65fb8b9280e704c450a407194e2335c4e84003800204ac3a880f90ee604ac0b580030ea20bb43a2406f87a22ac2001c11d05763f6403980710286000c03b807519ba092416d8ceb00de301c66a815519e6134c08d83170e4d055603b80710c0e0fdc67a406f80e601c403b824900ea337416d8ceb026e17e403784d902b233cc8288fe502aa338c66a83190f0e12f43c4411b80ee01c408d846319e1056603880770b16136467a860719e5050e0a185f900e609240ac85cb02e9050e2fc807302860eec05b82fb077a0d145ff8ffb02b605a42598f4282b705648288195033205e20a1cc07077504763a882e70e9901ce0ad8143012601cc03b811d0e5e06440b987950f261e4450486cf0cbe27843cb417382e61d9a0c8c56700e601dc03a8fdb1a7208fc5538397185105ce039807700e205cc3d3899512620d3c54f41738ebe01cc03b807114121b3c32e865f079227841a7879e823b056c0c88093015201dc08e8172832301cc03b87b70f1e1ec40c88a09097a1b3c337865f0e4220f43bc8295182e0b8c179823f0396235429f8768823b01cc03b8071078e))) (q (q (ReplayFast.packedGroup 6 0x11407f403d807a00b44a685a31eb6000c02389b701fe00b40028565021226144c98e4b134205347dd40478a8e2272022c46f134100f644e853d136600b404a8bc0806b000c2b38093096a0a541d785f90e2210245e580b1026e0c1c401402d800226e2010c11b1f310066180808f142e3dec297829515c23e5c212881b0272019c326400b93de00344f940098006034a002c84d05de25cc00089b90022126c24e84970192264c07f80331341000e00185cd0bfe001402381e1116e070c284400580060e7400480190a8a115c078800b000a172c2e788a50436000c2e580a51af60b4200cc00b0006017c2e685cb0bfe2e3430980a504a1002600186010b9e05c42ff805f0012094400585cd0b960152005c073000900260528002800b000c002839d17f2000c2e585cf0436115c00c80e10089001620d80030b9a16bc2d585cb072a0214001802107322fbc1ce8bf900be2f3c2918b7b1bfe083428380710b9a172c2e78770800700142d785ab001214cc001861b00d5002600480750836000c1fa84b900be34d426c8183065a002c03c400980ea106c20f800307ea16cc69a800900fa0282004c00307ea01d420d841f1a6a017c2e685b30b9617fc04e82dd0496008400988bf023a184c0168b49165a2ddc5b98b7f06322542002c00308da063403a841b1a21000e01e804d00ea164402f85ff083e000c1cb859d000a2f9460d80c5111208443178ee500be2f9402e8c0f04ae1a6c13d8b6706261e32002c05f0bfe16741cb839308e6104c20d841f0b22172c2e7867508ae01740028bd717b62f4c19983eb02f60ddc34c8f0b1d860024061809f16a2385c0aa8379028e054c5dc8b1b166a0b5c06f812e801305ec02c805f0cfa013c5dc82b31ff9001600283eb0422002460086f501062222004c3eb018a05ec12b8008800b031402c8c15180a22240bd82571e8e2204002804a800701d42d885ab006a11c40518063006a01d4209803d009a01642c8805f0b9a173c61b8be1181630941f5839f00ca08443568003175e085c5b2406b80be01d42ff859c80c701d420f805f0bfe0084378859c806b01d402f85ff0b3a0e3420d841f007a01342c8805d006a2f9460d8c0f018a084412b88890c5e3b9413d869b062638245b3405d85622db4378403580ea1644026841f0836017c2ff859d00ba103401a8b5902fe385c01081a9036900d603a8591009a107c20d805f0bfe167402e817b00d600d40438be1018a084412b8941000a018a043c04d00ea017c2ff859d0826106c20f8021010e29a45a84087806a05ec2c880c50422095c44480630c5e191405d85cd0b96173c07d84c1099e154a035c38d16ba0084534405d871a017c061805d17ae30640108211023e1bc40358c01201e18ba02ec05f00ba2f84108802111121bc4317900f1815017627080fe807b013403a859100be17fc5e78bfb00ba2d5420f841b010e2fe427080a7071a2fbc2ce803d0042084431786f11dca1a6c5f540a797f22fec2d585b117e211c422c89a2810f107c02f8bcf00b216442ff83930b3a2fc4010821107d61bc40018bea80bb01d402e817f01b2106c0da405d8836017c19780d90652062c30085cf0bfe06c45df80870b39013656e805f158601d42e585cf0bfe029c56c867508ae1194569805d07d6107c1cb859d159e008437a86f10d422b2c12b817b009a031c55b817f1d79029e02f8ac300ea172c2e785ff0146115c2a28ab301c2308c58e8aaf04a22aec11a841b0d1d028e2e585cf0836086a027c05f02f6013c02582571731027602f85cd0bfe070404e40a183920474401409f80be031405e8af6813b248c0f0409585420c4c16340878882017e532805e80e7172c043405f8002025405b8145012a172c3fe86010b9a173c03a809f03c201cc309805f1576105c0b886d7114a2c5202fcb490b960b3430085cf02322c540c2810700bd025604a809f01b602e42e685cb12020e0c2a78fdc812b036c53c8288810f004c16640858a66240203cc5b30b962fac5fd8cdf0d8d01d62e585cd139101ce2e685cb03c20212038c60102fe1e7202ac613162900ee03a836e806703cc2894031897a01ca017c3a90d69008e25e84290fc900562578bbe801b392c20d84d3081a005400680111a12392c07b839303fa106c2c7883719ae0aba00ac00d0ac600543e1873717b241941b581de802b158c00a8bd909f6028200ac00d0ac600541428c0300f1005600a801f80221c4a00ac5630b3a0fdc1cb90030b1d003600a8e4b13f2007c0118599001a16dc7258621073a37f427d81f914ea0252011c01f09f616dc310800d0146005c20d8e4b072637f40fc883719ae0c1200fc0a32016007c16383971c21007e80585e5072e188200ac41b01fd003600b8dfd014615ac2e68015003e02cc05b818f07a63ce40078e4b0046000445982c903ee003401784fb013a10ca017c61913a2146c6e340238b9a015404384fb03f1007e20d84d30836007c27d838909b1007e019841b0146005c00a801f09b239941ff8e71010e00c200fc4631f65005600b8dfd0146106c011801f00e2005414f402381d6232200bcdfd0146106c2e6802f002e029c0178cdf0046173420d80a31bfa005c2b5813507ea3f942c7859c8047106c017802319be3442011c02f083617340518dfd014e005e03e80170046) (ReplayFast.packedGroup 6 0x5b400d80191a1209bc08a40198002007425a8018803b000400d801d0046007c00681ef004226ac4d38541113500860018021133222642a0899c804300040b680ff0042215c429857308dd008600080c902da03fc00884730041007e00080c902da03fc00d8003003d008e00080c902da03fc00e801b00063cac00fc9a5132e00cc428401d8826000400d800302da03fc064801d135626740198856803b007c00e402181e6065c0908bc4803f0004064816d01fe006c2a3889b006620b200ec0010192000c00d8991109205b407f815d03dd006e027800080333424027833a8007000c000400f935625f40078952802f2f040004015803e0002003c635000300040388007000201ba005c34f005d001e000801b0046005c047802b0ac6180c005837306ce1c0424c85c70042177c168815100ce0a1c0038f4a801700040058064800f001c00e400b8002005c00d808f002a008c0158563035a006401a800b171d00d600b801b0ac6000404781ef0046048c002805f028201242aa81f100c212e4249401b8002011200bc01b0046005a015c0af034e04dc5ee4021805613ca00bc0010132167c23980170bf200e42b784af035a1d9407c80208057107426e402380020d3200dc001011d005e0008064801706b425782cd142e3abc197800b019a091401b400f88fa12fc17c813c8007126c00840018002005c0a040018b22272400d80030002050400781ef0282017c031813500c2004e80b800480030004001400f80aa15040154003800600142b58141002603fc0368073001e00e200dc277002e050407f80130009005e021800100e5004e0f78fdf00be2b6c112805703de004c02c814b01a1004e7ef801300bd000602180ad008601742b380010bf200e407f807500b2001400b82e105ba048c14a872b00b5005e0008005008601742fc8567007201d402c805301fe07bc00b809909ee084c00d805b0bba0be40118351051a048c401401b80020014021805d0bf2159c01c807500b203fc0f78017013213dc60b8035024600ec02f400380e6010c0384001800200f4021803f0159000602185670002006c1278081000607bc00b8099000a38dc18387050246016402f83a900ed006e00181d503de005c04c80050036048c02c805f0852129200dc043015a000403c82e3003602340e2401b802e0a6c0f240038bf2012c03f400180a201f423d8079003608ec16d807f02ca005c2fc816909660b6402182f3007a084c0f780991fb60004001800505921204035804c8003001407885d1010617a42f382c909021a346eb80008107262c015405185b601e44ea807e8037010c0568017044201f403c8567003611ec0218567017e0b246858054803708fc0f28051003500f62b3803d00ff010c05640798836060402180d90369010e5be827f1e1a107c20680b900f21bc402140798ace107c5be840d017209fc209841b012e385c0444075807e0c4c056403f807e0424039401d8e122af2000c001003901ce000893480e30004174406f8002332a035c00114cd019e000826880cb00047f5406380021dd2030c0011359017e000898e80bb00044bf405b8002255202cc001133d015e000885880ab000445440498182050201fc00f0e5d006e126803f02c9003e02b85fb0036094405280570bf6006c1258fbf04a20234131822b098e0184262805b04aa3d3c0078ead0659003e18983210196003c1df83bb202a3cf409283e30091006e2fd8057011617e402a8eb500b2006c7bf40558126029402a8e91000a3a7434540598bfa17ec2fc8eb515f205a202bc0570afe17f42fc812d065a0294136405780c2015c00780590bfa0c94120809b02d101667ec85fd0bf2004c0498be31795015e2fe83210945015680a85d4809f125c008404d9b9a37242508d3a8007000c02b404b8006178a022c0031db900f60018d928073000c392401380260d8c37b807e805b000c35c4013802600b426682d1007900b637b802d0826004c1b189c917be126c2e38c830072062c16f876a802700b4208836309621bdc3398045009611340f6804d011e053c0f084d300261ff43098a7118da35cc08f8efb1a8101360098cca809719cc016841108e6160c00280ff0dde0ba2023c2ab088d01161b68003082a10141f089db0ad200b42588e6f15ea181201ec6f7027d00b6001803d008a0e7424d82d100c2178c258856d005a386a022c36303da01140488430808b08cc254403d89620d8c022803d089901161ce867308221bdc022801314e1011626986170e7100f62df8738805b000c5f4400b80061812002c02d1c9600b400284cd007a3424008849d134200b40088473008a002c31980fe801700b4006800b151615d4544400b805a004423984bf0f7a12fc016800d0a0a011c02585770016295c3668e3c809727c47268a52808f15c42ed802d001a3c3c1ba845b00dd0116016800d103a204c41080d5103d00160168005093a3844002802d093a00442d182c6800b000c4d8802d000a011401e801108e6126c4d080a9106e264c7fa894d051e109c4af845d05d61afc2b08984807b00f44b94045807a25cc684802c807b00b4725803d136200b42668993008a253417c800d136e0c4c4d085a101c603f2022c03d005a011400689b0808b00f44d8802d099a07bc4db802d0bca264c2ba8faf1c96)) (q (ReplayFast.packedGroup 5 0x74004819b08e61b0c56686b305e6104c00c8fbb001e0032004c009000300040014009806e005400e803d08e6013c019800301fe00fc36186b31f76104c01d4003819200bc00e8009005a000c01180ff05e6008400b803d009a066c0074017801200b407f80230006008400b80470071005e004802d01fe008c001802105e6066c007802d01fe066c00482f7002e25a2007c295001d008600e82f3007e264417b819b12ba009460b400381fe0084001802700520be401f4029808e03fa013c0351296066c00bc07b03dd002600b80088047007401381871321002600e8023001203fc4ce85a1005e26aa011c009002600bc07f8161007e00a4139889a8027007c02480428013002401180608013016400480231295002600e800900462522004c1ef0bb6002430580531da1002623c80090046254c009894680131c6c00480630d961acc020800480430074010405186220012015c01b0055013600e8a50808f0304237404388e6012a015c02b01fd00b6011801e8053066c18e8a02804f120c07f401b8092007a00bc0170542006a005c00b0826007c00384f100da002c016806b0726188c5e5805c8017005c00384f100a2060400f839302fa011c16f8027008611cc00280ff00ca017c006800b03dd009e00b800700a6015427d80010036009c1c78028804f014c27d900b00b90096091830d0009007e00d8017803e0134019804f002e009410f8025009a00cc0898115016e02bc5b18529002e3714185805a804b01340198113004a005c08a81fb016e009c1c5858f086d003e16f800502461952001c003001d0036001806880030034000406d800609aa035c0030515019e001822e80cb000c77c40638006386a030c0030685017e001812680bb000c19c405b80061d3a02cc4950001015e00080030b5101560018c0680a71564000405180063cfa027c49d0001013670880008097188400040498bca0002022c5e10001010e24d8000807f000c4b8403d800625ba01dc00312d900e6001897c806f000c4bb40358006251200cc00312de006426f847305ce256c14a802d05be2604091800503de12f477f4033892e0002017ce4b000100ae7d780008047168c0004021800625bc17c894880330064424401f820a000200ec0010006126c0af401b80060b1a00cc0031dd100462ec85db134d000e00080190022000c5e0801d131217944a380f5112d000e0008011003203240b680ff0006260400d84bf084e0b140ab8946803b17cc0004011800207bc00d816d01fe004423990270009006e000816d01fe000c00c801b002211cc4c88983003a00344d2834f03de00bc002401d8002) (q (ReplayFast.packedGroup 2 0xb9c179800f12c50016015801d000600044cb802f134a1f442374003800600b406480ff005e0014004819b003e006c0258473002200344d387d100a10016003847303de00bc029800901fe0114064819b00ba103402b800b05ce00344ae82950bde3f6c00e899100120bbc002884b13f200c48088d52801b) (ReplayFast.packedGroup 0 0x480030026001400089c5008a014c07f802f00ae26940648067159a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30334 : (runProg 6 (evenMask 217) (s30334,get4 s30334 0) p30334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h63 h64 h75 h76 h84 h87 h90 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s30334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4817 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R Z5517 u117 117),Z973,Z973⟩,⟨(R u71 Z2022 71),Z6570,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3205 126)⟩,⟨⟨Z247,Z5049,Z247,Z247⟩,⟨Z1224,Z5802,Z1224,Z1224⟩,⟨Z2254,Z6826,Z2254,Z2254⟩,Z3550⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5180 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1580,Z6070,Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z7064,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R u71 Z739 71),(R (R Z5363 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1794 100),Z6368,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2848,(R Z7590 u28 28),Z2848,Z2848⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4880 u76 76) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5581 u117 117),Z1054,Z1054⟩,⟨(R u104 Z2076 104),Z6630,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3333⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,Z5854,Z1341,Z1341⟩,⟨Z2310,Z6870,Z2310,Z2310⟩,Z3651⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z5203 u26 26) u90 90),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1638,Z6136,Z1638,Z1638⟩,⟨Z2651,(R Z7133 u28 28),Z2651,Z2651⟩,Z3885⟩,⟨⟨Z782,(R (R (R Z5382 u26 26) u90 90) u109 109),Z782,Z782⟩,⟨Z1871,Z6416,Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z7667,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5748 u117 117),Z1114,Z1114⟩,⟨Z2163,Z6715,Z2163,Z2163⟩,Z3385⟩,⟨⟨(R u7 Z337 7),(R Z5113 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1387 75),Z5984,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u63 Z2409 63),Z6918,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3719⟩,⟨⟨(R Z649 u109 109),Z5296,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1700 65),Z6268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2673 52),Z7408,(R u52 Z2673 52),(R u52 Z2673 52)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5400 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6464,Z1924,Z1924⟩,⟨(R u121 Z2960 121),(R Z7735 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z158,Z4970,Z158,Z158⟩,⟨(R u7 Z1146 7),Z5772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u75 Z2219 75),Z6789,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3498⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5152 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1497 u94 94),Z6028,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2461,(R Z6982 u28 28),Z2461,Z2461⟩,Z3763⟩,⟨⟨Z693,(R (R Z5333 u26 26) u90 90),Z693,Z693⟩,⟨Z1746,Z6326,Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z7521,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5435 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1975,Z6518,Z1975,Z1975⟩,⟨(R u121 Z3046 121),Z7819,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4860 u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z980 52),Z5537,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 Z2059 104),Z6580,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z270,(R (R Z5065 u84 84) u109 109),Z270,Z270⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5819 u109 109) u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2263 u36 36),Z6836,(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3610⟩,⟨⟨(R u75 Z532 75),(R (R Z5187 u84 84) u117 117),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R Z1600 u87 87),Z6090,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7072 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u71 Z746 71),(R (R Z5368 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,Z6378,Z1808,Z1808⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7596 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4901 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5638,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u57 Z2089 57),Z6644,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1366 u11 11) u28 28),(R Z5864 u117 117),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6887,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3668⟩,⟨⟨Z609,Z5222,Z609,Z609⟩,⟨(R (R Z1654 u94 94) u128 128),Z6168,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2657,Z7167,Z2657,Z2657⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨Z798,(R (R (R Z5386 u26 26) u90 90) u117 117),Z798,Z798⟩,⟨Z1879,Z6424,Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7688 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4942 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),Z5755,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z6732,Z2177,Z2177⟩,Z3413⟩,⟨⟨(R u71 Z361 71),(R Z5120 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5992 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 Z2418 63),Z6926,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3733⟩,⟨⟨Z653,(R (R Z5317 u26 26) u90 90),Z653,Z653⟩,⟨Z1706,Z6294,Z1706,Z1706⟩,⟨(R u52 Z2681 52),(R Z7444 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z4197⟩,⟨⟨(R u65 Z849 65),(R (R Z5405 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6480,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z7742 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4985,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1193,Z5781,Z1193,Z1193⟩,⟨(R u75 Z2228 75),Z6797,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3505⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5158 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6042,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2482 104),(R Z6994 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3800⟩,⟨⟨(R Z702 u94 94),(R (R Z5337 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1753 100),Z6340,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2815 126),Z7535,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5441,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6532,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7837,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4866 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 Z989 52),Z5544,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6592,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3318⟩,⟨⟨Z292,(R (R (R Z5073 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨(R u57 Z1250 57),(R (R Z5828 u109 109) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2270 100),(R Z6844 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3632⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R Z5194 u26 26) u90 90),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6108,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2610 u116 116),Z7081,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3866⟩,⟨⟨Z758,(R (R Z5373 u26 26) u90 90),Z758,Z758⟩,⟨(R u100 Z1848 100),Z6398,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2878,Z7615,Z2878,Z2878⟩,(R Z4523 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4908 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5650,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6664,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩,⟨⟨(R u71 Z322 71),(R Z5096 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1373 75),Z5956,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u126 Z2391 126),(R Z6891 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨Z621,Z5244,Z621,Z621⟩,⟨Z1659,Z6244,Z1659,Z1659⟩,⟨(R Z2662 u116 116),Z7300,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5391 u26 26) u90 90) u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1894,Z6438,Z1894,Z1894⟩,⟨(R u121 Z2952 121),(R Z7693 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4946 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),(R Z5761 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z6745,Z2186,Z2186⟩,Z3443⟩,⟨⟨(R u71 Z365 71),(R Z5124 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6000,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2434,(R Z6936 u28 28),Z2434,Z2434⟩,Z3739⟩,⟨⟨Z679,(R (R (R Z5323 u26 26) u90 90) u117 117),Z679,Z679⟩,⟨Z1732,Z6306,Z1732,Z1732⟩,⟨(R u52 (R Z2691 u36 36) 52),Z7475,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5410 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1954 104),(R Z6496 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,(R Z7750 u28 28),Z3018,Z3018⟩,(R (R Z4758 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5013 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z5790 u109 109),Z1199,Z1199⟩,⟨Z2236,Z6807,Z2236,Z2236⟩,Z3521⟩,⟨⟨Z440,(R (R Z5166 u84 84) u109 109),Z440,Z440⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6050,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u104 Z2498 104),Z7023,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3806⟩,⟨⟨(R u7 Z707 7),(R (R Z5343 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z6352,Z1758,Z1758⟩,⟨Z2825,Z7553,Z2825,Z2825⟩,(R (R Z4304 u26 26) u90 90)⟩,⟨⟨Z942,(R Z5483 u109 109),Z942,Z942⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6542 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4873 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z5572,Z1044,Z1044⟩,⟨(R u104 Z2072 104),Z6614,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3323⟩,⟨⟨Z296,(R (R (R Z5078 u26 26) u84 84) u90 90),Z296,Z296⟩,⟨(R u121 Z1277 121),Z5838,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2279 100),Z6857,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3644⟩,⟨⟨Z557,(R (R Z5199 u26 26) u90 90),Z557,Z557⟩,⟨Z1614,Z6124,Z1614,Z1614⟩,⟨(R u52 Z2619 52),Z7098,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3881⟩,⟨⟨Z774,(R (R Z5377 u26 26) u90 90),Z774,Z774⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6406,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 Z2914 104),(R Z7633 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4921 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z5723,Z1103,Z1103⟩,⟨Z2136,Z6692,Z2136,Z2136⟩,Z3378⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z5109 u84 84),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R u75 Z1379 75),Z5972,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3713⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨(R u65 Z1692 65),(R Z6254 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2667 52),Z7337,(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z4152 u84 84)⟩,⟨⟨Z811,(R (R (R Z5395 u26 26) u90 90) u109 109),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6450,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z7719,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4950 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5766 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6772,Z2194,Z2194⟩,Z3469⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5148 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1484,Z6014,Z1484,Z1484⟩,⟨(R (R Z2451 u109 109) u127 127),Z6955,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3758⟩,⟨⟨Z685,(R (R Z5329 u26 26) u90 90),Z685,Z685⟩,⟨(R u100 Z1740 100),Z6314,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2738,Z7500,Z2738,Z2738⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5423 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1962 104),Z6504,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7763 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5031 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,Z5796,Z1206,Z1206⟩,⟨Z2246,Z6815,Z2246,Z2246⟩,Z3545⟩,⟨⟨Z473,(R Z5172 u84 84),Z473,Z473⟩,⟨(R u63 Z1560 63),Z6060,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),Z7055,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨(R u7 Z720 7),(R (R Z5347 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u36 36),Z6360,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2833 63),(R Z7578 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4359⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5513 u109 109),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2016 71),(R Z6554 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4818 u76 76) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u52 Z974 52),Z5518,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u71 Z2023 71),Z6572,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126)⟩,⟨⟨Z267,(R (R (R Z5057 u26 26) u84 84) u90 90),Z267,Z267⟩,⟨Z1228,Z5809,Z1228,Z1228⟩,⟨Z2255,(R Z6829 u28 28),Z2255,Z2255⟩,Z3575⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5181 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1582,Z6074,Z1582,Z1582⟩,⟨(R u121 Z2548 121),Z7067,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R u71 Z740 71),(R (R Z5364 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1797 100),Z6370,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2857,(R Z7591 u28 28),Z2857,Z2857⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4886 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5608,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u104 Z2080 104),Z6632,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3337⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1352,Z5855,Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),Z6878,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z599,(R (R (R Z5204 u26 26) u90 90) u117 117),Z599,Z599⟩,⟨Z1640,Z6138,Z1640,Z1640⟩,⟨Z2652,Z7141,Z2652,Z2652⟩,(R Z3976 u76 76)⟩,⟨⟨Z783,(R (R Z5383 u26 26) u90 90),Z783,Z783⟩,⟨Z1873,Z6418,Z1873,Z1873⟩,⟨(R u57 Z2941 57),Z7669,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4937 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,Z5750,Z1115,Z1115⟩,⟨Z2164,Z6716,Z2164,Z2164⟩,Z3386⟩,⟨⟨(R u7 Z339 7),(R Z5117 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,Z5986,Z1389,Z1389⟩,⟨(R u63 Z2413 63),Z6919,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3722⟩,⟨⟨(R Z650 u109 109),Z5310,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1701 65),Z6272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2675 52),(R Z7413 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4189 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5401 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6466,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7737 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4733 u76 76) u84 84)⟩⟩,⟨⟨⟨Z162,(R Z4971 u109 109),Z162,Z162⟩,⟨(R u7 Z1148 7),Z5774,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u75 Z2222 75),Z6793,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R Z5154 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u94 94),Z6030,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6986,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3775⟩,⟨⟨Z696,(R (R Z5334 u26 26) u90 90),Z696,Z696⟩,⟨(R u100 Z1749 100),Z6328,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z2809 126),(R Z7522 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4287 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5437,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z6520,Z1977,Z1977⟩,⟨(R u121 Z3047 121),Z7820,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4861 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5538 u117 117),Z982,Z982⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6586,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z287,(R Z5066 u84 84),Z287,Z287⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5820 u109 109),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2264 u36 36),Z6838,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3613⟩,⟨⟨(R u75 Z535 75),(R (R Z5188 u84 84) u117 117),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1601 u87 87) u127 127),Z6092,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2605,Z7075,Z2605,Z2605⟩,Z3860⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1817 u67 67),Z6380,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7601,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4448⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4904 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1076,(R Z5643 u117 117),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6650,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353⟩,⟨⟨(R u7 Z317 7),(R Z5088 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5866,Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3671⟩,⟨⟨Z615,(R Z5227 u109 109),Z615,Z615⟩,⟨(R (R Z1655 u94 94) u128 128),Z6236,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,Z7293,Z2658,Z2658⟩,(R Z4028 u76 76)⟩,⟨⟨Z799,(R (R Z5387 u26 26) u90 90),Z799,Z799⟩,⟨Z1885,Z6426,Z1885,Z1885⟩,⟨(R u121 Z2949 121),(R Z7689 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4943 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),Z5756,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z6733,Z2180,Z2180⟩,Z3417⟩,⟨⟨(R u71 Z362 71),(R Z5121 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5994,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 Z2420 63),Z6928,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3735⟩,⟨⟨Z654,(R (R Z5318 u26 26) u90 90),Z654,Z654⟩,⟨Z1712,Z6300,Z1712,Z1712⟩,⟨(R u52 Z2684 52),(R Z7445 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z4200⟩,⟨⟨(R u65 Z851 65),(R (R Z5406 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1951 104),Z6484,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7744 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4987 u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1194,(R Z5784 u117 117),Z1194,Z1194⟩,⟨(R u75 Z2230 75),Z6799,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3506⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5159 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6044,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u104 Z2485 104),Z7003,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3801⟩,⟨⟨(R Z703 u94 94),(R (R Z5338 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),Z6346,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 Z2816 126),Z7536,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z926,Z5478,Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z6534 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),Z7839,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4788 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4868 u76 76) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5551 u109 109),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6600,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3319⟩,⟨⟨Z293,(R (R (R Z5074 u26 26) u84 84) u90 90),Z293,Z293⟩,⟨(R u57 Z1251 57),(R Z5829 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z2273 100),(R Z6847 u28 28),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3633⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R Z5195 u26 26) u90 90),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨Z1606,Z6112,Z1606,Z1606⟩,⟨Z2611,Z7092,Z2611,Z2611⟩,Z3868⟩,⟨⟨Z761,(R (R (R Z5374 u26 26) u90 90) u109 109),Z761,Z761⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6400,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u52 Z2885 52),Z7619,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4527⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4914 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5709 u109 109),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z6670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z5102 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u75 Z1375 75),Z5958,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708⟩,⟨⟨Z623,Z5245,Z623,Z623⟩,⟨(R u1 Z1663 1),Z6248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),Z7301,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1895,Z6440,Z1895,Z1895⟩,⟨(R u121 Z2953 121),(R Z7696 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4947 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5763 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6764,Z2187,Z2187⟩,Z3445⟩,⟨⟨(R u71 Z366 71),(R Z5125 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z6002,Z1447,Z1447⟩,⟨(R (R Z2448 u109 109) u127 127),Z6939,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3754⟩,⟨⟨Z680,(R (R Z5324 u26 26) u90 90),Z680,Z680⟩,⟨(R Z1734 u36 36),Z6308,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u52 (R Z2692 u36 36) 52),Z7476,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩,(R (R Z4264 u26 26) u90 90)⟩,⟨⟨Z859,(R (R (R Z5412 u26 26) u90 90) u117 117),Z859,Z859⟩,⟨Z1955,Z6498,Z1955,Z1955⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7753 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4759 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5791 u109 109),Z1200,Z1200⟩,⟨Z2242,(R Z6808 u28 28),Z2242,Z2242⟩,Z3522⟩,⟨⟨Z453,(R (R Z5167 u84 84) u109 109),Z453,Z453⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,⟨(R Z2503 u128 128),Z7024,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3808⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z6354,Z1763,Z1763⟩,⟨Z2826,Z7561,Z2826,Z2826⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z943,(R Z5485 u109 109),Z943,Z943⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6544 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4874 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5573 u117 117),Z1046,Z1046⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6618,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3326⟩,⟨⟨Z297,(R (R (R Z5079 u26 26) u84 84) u90 90),Z297,Z297⟩,⟨(R u121 Z1279 121),Z5840,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2282 100),Z6863,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3645⟩,⟨⟨Z559,(R (R (R Z5200 u26 26) u90 90) u109 109),Z559,Z559⟩,⟨(R u30 Z1620 30),Z6126,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u52 Z2620 52),Z7103,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3882⟩,⟨⟨Z777,(R (R (R Z5378 u26 26) u90 90) u117 117),Z777,Z777⟩,⟨(R u100 Z1859 100),Z6408,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u104 Z2920 104),Z7639,(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4923,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5736,Z1105,Z1105⟩,⟨Z2151,Z6698,Z2151,Z2151⟩,Z3380⟩,⟨⟨Z334,(R Z5110 u84 84),Z334,Z334⟩,⟨(R u75 Z1381 75),Z5974,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2402,Z6897,Z2402,Z2402⟩,Z3715⟩,⟨⟨Z637,(R Z5277 u109 109),Z637,Z637⟩,⟨(R u65 Z1694 65),(R Z6256 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2668 52),(R Z7354 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u1 Z814 1),(R (R Z5397 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6452,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z7727,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z6780,Z2210,Z2210⟩,Z3471⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5149 u84 84) u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1487,Z6016,Z1487,Z1487⟩,⟨(R Z2452 u127 127),(R Z6961 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3759⟩,⟨⟨Z687,(R (R Z5330 u26 26) u90 90),Z687,Z687⟩,⟨(R u100 Z1741 100),Z6316,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7508,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z897,Z5425,Z897,Z897⟩,⟨(R u104 Z1963 104),Z6506,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7765 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4763 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5037,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1207,Z5797,Z1207,Z1207⟩,⟨Z2248,Z6817,Z2248,Z2248⟩,Z3546⟩,⟨⟨Z484,(R Z5173 u84 84),Z484,Z484⟩,⟨(R u63 Z1563 63),(R Z6062 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2535 121),(R Z7058 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u36 36),(R Z6362 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2836 63),Z7585,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4392 u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5514,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),(R Z6558 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3197 126),(R (R (R Z4796 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4857 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z5519,Z976,Z976⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6574,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨Z268,(R Z5059 u84 84),Z268,Z268⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5812 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2258,Z6830,Z2258,Z2258⟩,Z3608⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5184 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1585,Z6076,Z1585,Z1585⟩,⟨Z2560,Z7068,Z2560,Z2560⟩,Z3854⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R Z5365 u26 26) u90 90) u109 109),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u100 Z1799 100),Z6374,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7593 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4411⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4887 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5610,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2083,Z6638,Z2083,Z2083⟩,Z3341⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5860,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6885,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z603,(R (R Z5205 u26 26) u90 90),Z603,Z603⟩,⟨Z1649,Z6144,Z1649,Z1649⟩,⟨Z2655,Z7152,Z2655,Z2655⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z787,(R (R Z5384 u26 26) u90 90),Z787,Z787⟩,⟨Z1874,Z6420,Z1874,Z1874⟩,⟨(R u57 Z2945 57),Z7674,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4611⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4938 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5753 u109 109),Z1118,Z1118⟩,⟨Z2166,Z6724,Z2166,Z2166⟩,Z3388⟩,⟨⟨(R u7 Z340 7),(R Z5118 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,Z5988,Z1427,Z1427⟩,⟨(R u63 Z2415 63),(R Z6922 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3725⟩,⟨⟨(R Z651 u109 109),(R (R Z5314 u26 26) u90 90),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1703 65),Z6284,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2677 52),Z7414,(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5403 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6468,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z7738 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4975 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1149 7),Z5776,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u75 Z2224 75),Z6795,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R Z5155 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,Z6032,Z1499,Z1499⟩,⟨(R (R Z2477 u46 46) u64 64),Z6988,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R Z699 u94 94),(R (R Z5335 u26 26) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1750 100),Z6334,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2812 126),(R Z7524 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5438,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6522,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7822,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4777 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4863 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 Z983 52),Z5542,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6588,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z290,(R Z5067 u84 84),Z290,Z290⟩,⟨Z1235,(R Z5821 u109 109),Z1235,Z1235⟩,⟨(R Z2266 u36 36),(R Z6839 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3618⟩,⟨⟨(R u75 Z538 75),(R Z5190 u84 84),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6098,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2607 u116 116),Z7076,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3861⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5370 u26 26) u90 90),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6386,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7602,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4452⟩⟩,⟨⟨⟨Z35,(R (R (R Z4905 u26 26) u84 84) u90 90),Z35,Z35⟩,⟨Z1077,Z5644,Z1077,Z1077⟩,⟨(R u121 Z2112 121),Z6652,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨(R u71 Z318 71),(R Z5089 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u75 Z1370 75),(R Z5869 u117 117),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3675⟩,⟨⟨Z618,(R Z5231 u117 117),Z618,Z618⟩,⟨(R (R Z1656 u94 94) u128 128),Z6238,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2660 u116 116),Z7294,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z800,(R (R Z5388 u26 26) u90 90),Z800,Z800⟩,⟨Z1888,Z6428,Z1888,Z1888⟩,⟨(R u121 Z2950 121),(R Z7690 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),Z5758,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2183,Z6735,Z2183,Z2183⟩,Z3439⟩,⟨⟨(R u71 Z363 71),(R Z5122 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5996,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2423,Z6932,Z2423,Z2423⟩,Z3737⟩,⟨⟨Z657,(R (R (R Z5319 u26 26) u90 90) u109 109),Z657,Z657⟩,⟨Z1720,Z6302,Z1720,Z1720⟩,⟨(R u52 (R Z2689 u36 36) 52),(R Z7449 u28 28),(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1952 104),Z6492,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7745 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4988,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1195,Z5786,Z1195,Z1195⟩,⟨(R u75 Z2233 75),Z6803,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3517⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5160 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6046,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u104 Z2489 104),Z7016,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3803⟩,⟨⟨(R Z704 u94 94),(R (R Z5341 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,Z6348,Z1755,Z1755⟩,⟨(R u126 Z2818 126),Z7546,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z938,Z5479,Z938,Z938⟩,⟨(R u7 Z1996 7),(R Z6536 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z7850,Z3071,Z3071⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4869 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1032,(R Z5561 u109 109),Z1032,Z1032⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6602,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3321⟩,⟨⟨Z294,(R (R (R Z5075 u26 26) u84 84) u90 90),Z294,Z294⟩,⟨(R u121 Z1274 121),(R (R Z5832 u109 109) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6852,Z2274,Z2274⟩,Z3641⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R Z5197 u26 26) u90 90),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u30 Z1608 30),Z6114,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2612 u116 116),Z7095,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3875⟩,⟨⟨Z770,(R (R Z5375 u26 26) u90 90),Z770,Z770⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6402,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7627,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4916 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5710,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6672,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R Z5105 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,Z5968,Z1376,Z1376⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3710⟩,⟨⟨Z625,Z5268,Z625,Z625⟩,⟨(R u1 Z1666 1),Z6250,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),Z7303,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4136 u84 84)⟩,⟨⟨(R Z809 u76 76),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1897,Z6446,Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z7712,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6766,Z2188,Z2188⟩,Z3446⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5143 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u30 Z1455 30),Z6004,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2449 u109 109),Z6940,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3755⟩,⟨⟨Z682,(R (R Z5325 u26 26) u90 90),Z682,Z682⟩,⟨(R Z1735 u36 36),(R Z6310 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2731,Z7490,Z2731,Z2731⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨Z864,(R (R (R Z5413 u26 26) u90 90) u117 117),Z864,Z864⟩,⟨Z1959,Z6500,Z1959,Z1959⟩,⟨(R u57 Z3021 57),(R Z7755 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5022,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5793 u109 109),Z1203,Z1203⟩,⟨Z2243,Z6809,Z2243,Z2243⟩,Z3524⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1554,Z6056,Z1554,Z1554⟩,⟨Z2507,Z7026,Z2507,Z2507⟩,Z3820⟩,⟨⟨(R u7 Z714 7),(R (R Z5345 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z6356,Z1765,Z1765⟩,⟨(R u63 Z2827 63),Z7563,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z958,Z5510,Z958,Z958⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6546 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R Z3120 u128 128),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4876 u76 76) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R Z5577 u117 117),Z1047,Z1047⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6626,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3327⟩,⟨⟨Z298,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z298,Z298⟩,⟨(R u121 Z1280 121),Z5850,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2285 100),Z6866,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3647⟩,⟨⟨Z561,(R (R Z5201 u26 26) u90 90),Z561,Z561⟩,⟨(R (R Z1631 u28 28) u64 64),Z6128,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2623 52),Z7104,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3883⟩,⟨⟨Z779,(R (R Z5379 u26 26) u90 90),Z779,Z779⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6410 u28 28),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7643 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4924,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z5744,Z1106,Z1106⟩,⟨(R (R Z2157 u46 46) u58 58),Z6708,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u7 Z335 7),(R (R Z5111 u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u75 Z1384 75),Z5976,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u63 Z2404 63),Z6898,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3716⟩,⟨⟨Z646,Z5278,Z646,Z646⟩,⟨(R u65 Z1695 65),Z6260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2670 52),(R Z7358 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5398 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6456 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7733 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z5769,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u11 11),(R Z6783 u28 28),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3472⟩,⟨⟨Z387,(R Z5150 u84 84),Z387,Z387⟩,⟨(R Z1495 u94 94),Z6018,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6976,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3760⟩,⟨⟨Z689,(R (R Z5331 u26 26) u90 90),Z689,Z689⟩,⟨Z1743,Z6318,Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7512 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨Z909,Z5426,Z909,Z909⟩,⟨(R u104 Z1965 104),Z6508,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7776,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4765 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5042,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z5799,Z1222,Z1222⟩,⟨Z2249,Z6822,Z2249,Z2249⟩,Z3547⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5176 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1566 63),Z6066,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3827⟩,⟨⟨(R u71 Z733 71),(R (R Z5349 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u36 36),(R Z6364 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2838,(R Z7588 u28 28),Z2838,Z2838⟩,Z4400⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5515,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R Z6560 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3198 126),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4859 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z977 52),(R Z5534 u109 109),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u104 Z2058 104),Z6576,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u63 Z3231 63)⟩,⟨⟨Z269,(R Z5060 u84 84),Z269,Z269⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5818 u109 109),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2261,Z6832,Z2261,Z2261⟩,Z3609⟩,⟨⟨(R u75 Z531 75),(R Z5185 u84 84),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1591,Z6080,Z1591,Z1591⟩,⟨(R u52 Z2576 52),Z7069,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3858⟩,⟨⟨(R u71 Z745 71),(R (R Z5366 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,Z6376,Z1805,Z1805⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7594 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4889 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u117 117),Z5618,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2086 57),Z6640,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5863 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6886,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z606,(R (R Z5206 u26 26) u90 90),Z606,Z606⟩,⟨(R Z1653 u94 94),Z6160,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2656,Z7159,Z2656,Z2656⟩,(R Z3999 u76 76)⟩,⟨⟨Z788,(R (R Z5385 u26 26) u90 90),Z788,Z788⟩,⟨Z1876,Z6422,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z7682,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4939 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5754,Z1121,Z1121⟩,⟨Z2171,Z6727,Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u7 Z342 7),(R (R Z5119 u84 84) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5990 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2417 63),Z6925,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3729⟩,⟨⟨Z652,(R (R Z5316 u26 26) u90 90),Z652,Z652⟩,⟨(R u65 Z1704 65),Z6292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2679 52),(R Z7434 u28 28),(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6472,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7740 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4983 u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1182,Z5777,Z1182,Z1182⟩,⟨(R u75 Z2225 75),(R Z6796 u28 28),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R (R Z5157 u84 84) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6040,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6992 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3799⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1752 100),Z6338,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2813 126),(R Z7527 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5439 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6524,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),Z7831,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4782 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4865 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z986 52),(R Z5543 u109 109),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u104 Z2064 104),Z6590,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z291,(R Z5071 u84 84),Z291,Z291⟩,⟨(R u57 Z1248 57),(R Z5823 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2269,(R Z6842 u28 28),Z2269,Z2269⟩,Z3620⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z5193 u26 26) u90 90),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6100,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2608 u116 116),Z7078,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3863⟩,⟨⟨(R u71 Z751 71),(R (R Z5371 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1846 100),Z6392,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7612,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4459⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4907 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1078 30),(R Z5647 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2117 121),Z6658,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u71 Z320 71),(R Z5092 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z5954,Z1372,Z1372⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3677⟩,⟨⟨Z620,Z5232,Z620,Z620⟩,⟨(R (R Z1658 u94 94) u128 128),Z6240,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z7297 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1893,Z6434,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z7691 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4945 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),Z5759,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,Z6739,Z2185,Z2185⟩,Z3441⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5123 u84 84) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5998,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2432,Z6933,Z2432,Z2432⟩,Z3738⟩,⟨⟨Z663,(R (R Z5320 u26 26) u90 90),Z663,Z663⟩,⟨Z1729,Z6304,Z1729,Z1729⟩,⟨(R u52 (R Z2690 u36 36) 52),Z7468,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5409 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1953 104),(R Z6494 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7748 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,Z5012,Z194,Z194⟩,⟨Z1197,(R Z5789 u109 109),Z1197,Z1197⟩,⟨(R u75 Z2234 75),Z6805,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R Z5163 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6048,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u104 Z2495 104),Z7018,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3805⟩,⟨⟨Z705,(R (R Z5342 u26 26) u90 90),Z705,Z705⟩,⟨Z1757,Z6350,Z1757,Z1757⟩,⟨(R Z2821 u117 117),Z7548,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z940,(R Z5482 u109 109),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z6538 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4790 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4870 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1034,(R (R Z5562 u109 109) u117 117),Z1034,Z1034⟩,⟨(R u104 Z2071 104),Z6608,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3322⟩,⟨⟨Z295,(R (R (R Z5077 u26 26) u84 84) u90 90),Z295,Z295⟩,⟨(R u121 Z1276 121),(R (R Z5833 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2276 100),Z6853,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3642⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5198 u26 26) u90 90),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u30 Z1609 30),Z6116,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2613,(R Z7097 u28 28),Z2613,Z2613⟩,Z3880⟩,⟨⟨Z771,(R (R Z5376 u26 26) u90 90),Z771,Z771⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6404,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u104 Z2907 104),Z7631,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4919 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1090 30),Z5715,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2131 u109 109),Z6690,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3375⟩,⟨⟨(R u71 Z331 71),(R (R Z5107 u84 84) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u75 Z1377 75),Z5970,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2396 u109 109),Z6894,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3712⟩,⟨⟨Z628,Z5270,Z628,Z628⟩,⟨(R u1 Z1672 1),Z6252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R Z7322 u28 28),Z2665,Z2665⟩,(R Z4140 u84 84)⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5394 u26 26) u90 90) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1919 u109 109),Z6448,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2955 121),Z7714,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4663⟩⟩,⟨⟨⟨Z87,(R (R Z4949 u26 26) u90 90),Z87,Z87⟩,⟨(R u7 Z1137 7),(R Z5765 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,Z3447⟩,⟨⟨(R u71 Z368 71),(R Z5146 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨(R (R Z2450 u109 109) u127 127),Z6942,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3756⟩,⟨⟨Z683,(R (R Z5327 u26 26) u90 90),Z683,Z683⟩,⟨(R Z1736 u36 36),(R Z6312 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2735,(R Z7491 u28 28),Z2735,Z2735⟩,(R (R Z4272 u26 26) u90 90)⟩,⟨⟨Z877,(R (R Z5415 u26 26) u90 90),Z877,Z877⟩,⟨Z1960,Z6502,Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z7756 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,(R Z5794 u109 109),Z1205,Z1205⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,Z3525⟩,⟨⟨Z462,(R (R Z5170 u84 84) u109 109),Z462,Z462⟩,⟨(R u63 Z1557 63),Z6058,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2512 57),Z7054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨(R u7 Z719 7),(R (R Z5346 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u36 36),Z6358,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2830 63),(R Z7568 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4343⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5512,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6548 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R Z3123 u116 116) u128 128),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z5578,Z1049,Z1049⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6628,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3328⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1282 u90 90),(R Z5853 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2291 u76 76),Z6868,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3649⟩,⟨⟨Z564,(R (R Z5202 u26 26) u90 90),Z564,Z564⟩,⟨Z1637,(R Z6130 u28 28),Z1637,Z1637⟩,⟨Z2632,(R Z7128 u28 28),Z2632,Z2632⟩,Z3884⟩,⟨⟨Z780,(R (R Z5380 u26 26) u90 90),Z780,Z780⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6412 u28 28),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z2939 57),(R Z7645 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4926,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5745,Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),Z6713,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u7 Z336 7),(R Z5112 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u75 Z1386 75),Z5980,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u63 Z2407 63),Z6900,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3718⟩,⟨⟨(R Z647 u109 109),(R Z5287 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1698 65),Z6264,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2671 52),Z7377,(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6460,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),(R Z7734 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨Z141,Z4968,Z141,Z141⟩,⟨(R u7 Z1145 7),Z5771,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2214 u11 11),Z6784,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3488⟩,⟨⟨(R u1 Z392 1),(R Z5151 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u94 94),Z6020,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z6978,Z2454,Z2454⟩,Z3762⟩,⟨⟨Z691,(R (R (R Z5332 u26 26) u90 90) u109 109),Z691,Z691⟩,⟨Z1744,Z6324,Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z7518,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5429,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),Z6512,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3034 57),Z7797,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1223,Z5800,Z1223,Z1223⟩,⟨Z2252,Z6823,Z2252,Z2252⟩,Z3548⟩,⟨⟨(R Z488 u76 76),(R Z5178 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1574,Z6068,Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z7062,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5350 u26 26) u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1791,Z6366,Z1791,Z1791⟩,⟨(R u63 Z2839 63),(R Z7589 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4404⟩,⟨⟨Z971,Z5516,Z971,Z971⟩,⟨(R u71 Z2021 71),(R Z6568 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126),(R Z4816 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30334 ok30334)
