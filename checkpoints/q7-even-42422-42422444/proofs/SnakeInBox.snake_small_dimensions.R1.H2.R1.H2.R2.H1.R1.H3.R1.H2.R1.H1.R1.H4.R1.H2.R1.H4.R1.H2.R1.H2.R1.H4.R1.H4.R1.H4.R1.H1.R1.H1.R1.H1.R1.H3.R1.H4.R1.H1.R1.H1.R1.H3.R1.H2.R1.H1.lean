import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 8191246172719034187814) (lf 90117)) (node (lf 2885984291) (lf 1080958476085575724) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 8043744292016778559552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 16845668388) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740205152082650513412) (lf 100064886734902) (lf 8781650096957661364312) (lf 9740205152082650513412)) (node (lf 90068884478223274941366282) (lf 900825483422728244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098150412) (lf 1026937271326900308) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023603) (lf 1130511271360757822) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 116557293224020) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 918834384642457654) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 1130514566271811592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 108860778528776) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 918844280247222312) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 109958276907066) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 1103490770423824406) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227975) (lf 130851950936086) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597573) (lf 3892641803) (lf 8781623050071129653290) (lf 1597573)) (node (lf 1351717) (lf 8265042159511796252716) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1008911877701107776) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 1130514568285077542) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 116557292929082) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1026930672914726964) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1026938369899003990) (lf 13893198023) (lf 13893198023)) (node (lf 974935) (lf 1103512763743715396) (lf 974935) (lf 974935))) (node (node (lf 1220755) (lf 918828887084204072) (lf 1220755) (lf 1220755)) (node (lf 3557187605) (lf 864791192066850870) (lf 3557187605) (lf 3557187605)) (node (lf 9076770979996205891734) (lf 1103478675124649996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178785) (lf 12349177868) (lf 3178785) (lf 3178785))) (node (node (lf 87971266199692) (lf 1080980466318344232) (lf 87971266199692) (lf 87971266199692)) (node (lf 1441187619047604256) (lf 1008923970718318650) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265145767599913156766) (lf 138001058578458) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359063) (lf 6272631663363885400096) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 981879282806915079) (lf 999907981276201030) (lf 4630585349)) (node (lf 1368103) (lf 8486484153190006341676) (lf 1368103) (lf 1368103)) (node (lf 1477229061188665412) (lf 8855446071655795523656) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7449960527) (lf 1103500667370799146) (lf 7449960527) (lf 7449960527))) (node (node (lf 647215) (lf 7114014731) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 116555346772020) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1035951067651424352) (lf 14295916691) (lf 14295916691)) (node (lf 16779215068) (lf 16443441240) (lf 16779215068) (lf 16779215068))) (node (node (lf 14429905047) (lf 117653515960360) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 8486466144289054965814) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 1130491477332590612) (lf 123709622509769) (lf 123709622509769)) (node (lf 3457321) (lf 107762072190996) (lf 3457321) (lf 3457321))) (node (node (lf 10805829787) (lf 126450951569448) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 123153356161082) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844512) (lf 134702523744288) (lf 123709823844512) (lf 123709823844512)) (node (lf 3506533) (lf 6272640672762163413028) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7231862348606289805445) (lf 123154631229492) (lf 7969903274725300846660) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 1026920777309929524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1080976068808933452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175186096) (lf 134702926594110) (lf 16175186096) (lf 16175186096))) (node (node (lf 7600842271574581133446) (lf 981890281211904064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1026943867054456884) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 1130491476527284232) (lf 121510330785989) (lf 121510330785989)) (node (lf 3482023) (lf 6272631650169745866760) (lf 3482023) (lf 3482023))) (node (node (lf 12416458901) (lf 116553870164008) (lf 12416458901) (lf 12416458901)) (node (lf 34638576115755) (lf 954868679756480570) (lf 34638576115755) (lf 34638576115755)) (node (lf 120410684874907) (lf 16845537300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 8191093041535610290198) (lf 3506485) (lf 3506485))) (node (node (lf 1319071) (lf 1080958476085526572) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 8855337980866691924032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 195719848542244) (lf 1103473179177041956) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441009) (lf 7969876235535350530084) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 8191327237512327004198) (lf 548871)) (node (lf 6644097059) (lf 7822284272944942678060) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 963875880487796800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1103512761596231716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900799099506311300) (lf 954863185889493046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 981890277923356724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1080980466318524500) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 16845881406) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1035945568885194763) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607889) (lf 1008906378532044854) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653084887) (lf 1130522262853320712) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 118756383326216) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426501148682) (lf 954875276826345512) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691372703) (lf 963882476215304250) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338127) (lf 16845553686) (lf 6510338127) (lf 6510338127)) (node (lf 3457353) (lf 87971265249306) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597575) (lf 119855827861544) (lf 107763951239216) (lf 1597575)) (node (lf 55528357437477) (lf 8265060173910305767468) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 105561170198592) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164155175485482) (lf 1130525563401519142) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552868493) (lf 117657073008698) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 954875276826345524) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1035945570093285462) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 16845946950) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 1008900880973791272) (lf 14295408773) (lf 14295408773)) (node (lf 34638307680295) (lf 900819989085880374) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1130512367516958732) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293473) (lf 8781623033578455236620) (lf 3293473) (lf 3293473))) (node (node (lf 120957017686156) (lf 117654858416168) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115288670369) (lf 1080981565829988410) (lf 106115288670369) (lf 106115288670369)) (node (lf 1004422578034032798) (lf 1130512368456482842) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490139) (lf 7969759139746015428640) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 9060171828) (lf 14899675230) (lf 4630683653)) (node (lf 30239724199971) (lf 1008900882584829996) (lf 30239724199971) (lf 30239724199971)) (node (lf 13490512069) (lf 8265096220299510841420) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058063) (lf 1103486374122078256) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 131950724382778) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1008923970718318644) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 125352379498596) (lf 14698569923) (lf 14698569923)) (node (lf 210014640521278) (lf 16443621486) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7896026205551422750854) (lf 126450682724392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 8486484158687564480566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1130494775867523092) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 122055723565076) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 819749693805723692) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 126450951569466) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 1103489671583268896) (lf 6778806339) (lf 6778806339)) (node (lf 3457383) (lf 828755800930730020) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 126452897726516) (lf 8191327254005001420868) (lf 319495)) (node (lf 22542605918217) (lf 105557411708980) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 8855401042256591503444) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 134703463465030) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 123153356161076) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 91268592222216) (lf 3178761) (lf 3178761))) (node (node (lf 14564139157) (lf 126450682773544) (lf 14564139157) (lf 14564139157)) (node (lf 483373) (lf 1026926274868150330) (lf 483373) (lf 483373)) (node (lf 9224362949183415074970) (lf 1103469879702585366) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522871) (lf 96767089967126) (lf 3522871) (lf 3522871))) (node (node (lf 15100813471) (lf 7379517379178834346028) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 8265060184905422045248) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 1103478676735262756) (lf 15369789605) (lf 15369789605)) (node (lf 3359091) (lf 118758262374436) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 972878685991010346) (lf 286739)) (node (lf 12013838499) (lf 8412580083304722071596) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 8412697187890150195264) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175112393) (lf 1130500274633703462) (lf 16175112393) (lf 16175112393))) (node (node (lf 614411) (lf 100064887128118) (lf 614411) (lf 614411)) (node (lf 95668988559498) (lf 105560230330420) (lf 95668988559498) (lf 95668988559498)) (node (lf 120960037978252) (lf 8486484176279750525014) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007269) (lf 1103490773510832196) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 123154362990688) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1080963973643714614) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 1103463281961631756) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 8781623031379431981064) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 112157300195368) (lf 14698111123) (lf 14698111123)) (node (lf 105565935485086) (lf 112158239719482) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195735) (lf 1130525562327777302) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391821) (lf 855785094605422618) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 126450682626059) (lf 8191327243009885143088) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8265096202707324796972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 954873079279550536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856929871) (lf 138001058709546) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758734477) (lf 123154631229498) (lf 13758734477) (lf 13758734477)) (node (lf 792728653582860428) (lf 112157300195380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 1008926170412744794) (lf 5839167571) (lf 5839167571)) (node (lf 135805122822326) (lf 1130525565549002822) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10256777044238822162438) (lf 1080958476085461032) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578662) (lf 918834387595395126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 1103500665357533196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 90169885884436) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 1080983764853276712) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 1035947767908483130) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315872) (lf 1103500666297057306) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440993) (lf 7969849211738563002400) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 109960223064116) (lf 1071978769453793374) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 8855473077860397006892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 963882478497087564) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436039342) (lf 1103490772168654896) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433739) (lf 9329115194) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 1080981565829988404) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 131949449314410) (lf 48933972369429) (lf 48933972369429)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 14563860629) (lf 100059450884136) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 8486511180285328752694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 5903651740395191353366) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 918828887084269612) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 8053932090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1130514567882424352) (lf 15504023779) (lf 15504023779)) (node (lf 3457387) (lf 7969759141945038684196) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 7113965579) (lf 122059079008326) (lf 1368199)) (node (lf 10920688686960707141640) (lf 117653516009524) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 927853687049044106) (lf 8855419056655101018196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 2056376) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 112157300195339) (lf 9731940489) (lf 9731940489)) (node (lf 62125695639569) (lf 126450951569460) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834291348) (lf 134702523547656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 828759097586614280) (lf 3293449) (lf 3293449))) (node (node (lf 14564139145) (lf 900825483422728232) (lf 14564139145) (lf 14564139145)) (node (lf 1564735) (lf 105561169854522) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 1130494776001740822) (lf 1810651) (lf 1810651)) (node (lf 3309887) (lf 972878684648833046) (lf 3309887) (lf 3309887))) (node (node (lf 1843361) (lf 918828887084318764) (lf 1843361) (lf 1843361)) (node (lf 125907840344261) (lf 918839885153534016) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808365639) (lf 1103486373316771876) (lf 61029808365639) (lf 61029808365639)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 94560953106439) (lf 7969903260431649685546) (lf 1106053)) (node (lf 15235080355) (lf 864785694508711980) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16107995336) (lf 1130507971215212582) (lf 16107995336) (lf 16107995336))) (node (node (lf 1663115) (lf 105562444922938) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 954873077803057204) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 8412724221582542372950) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 1103500669115629636) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 819749693805658152) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 1130493675819008012) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195163) (lf 90169349013516) (lf 3195163) (lf 3195163))) (node (node (lf 10403094669) (lf 1008922871206674472) (lf 10403094669) (lf 10403094669)) (node (lf 4362592305) (lf 116555346772026) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162911) (lf 1130493676758532122) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424597) (lf 107762474844186) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 94567328546860) (lf 999903583229689918) (lf 1089541)) (node (lf 125355869642914) (lf 8265105209906579554348) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 963880279473832008) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211023) (lf 1130512369530224682) (lf 7584211023) (lf 7584211023))) (node (node (lf 647185) (lf 126452897726522) (lf 647185) (lf 647185)) (node (lf 96768634421388) (lf 981901273039798324) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 8855473103149164445786) (lf 6107619411) (lf 6107619411)) (node (lf 25233924184) (lf 1103500669518282826) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282159251) (lf 105557411659816) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 954863184614424630) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1130485979774369812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 12349243412) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 1080987063388209192) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1026943867054456890) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095064) (lf 1130493677161185312) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375461) (lf 111061412429856) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 116557561364532) (lf 8191327250706466537534) (lf 13221601413)) (node (lf 127005875298467) (lf 918834384642424884) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 981896877006602316) (lf 1663051) (lf 1663051)) (node (lf 24696987758) (lf 16845766704) (lf 24696987758) (lf 24696987758))) (node (node (lf 1695879) (lf 918839882200645639) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1035947767908483124) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1103464381204840456) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3285391) (lf 82472499068936) (lf 3285391) (lf 3285391))) (node (node (lf 12416376969) (lf 1026920777309929512) (lf 12416376969) (lf 12416376969)) (node (lf 4228341811) (lf 1035927976967716918) (lf 4228341811) (lf 4228341811)) (node (lf 1558297154224275482) (lf 1103490770289606676) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 87970996813846) (lf 3309873) (lf 3309873))) (node (node (lf 1297071879269629968) (lf 1008900880973856812) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 42336097181701) (lf 7896107289032050409536) (lf 42336097181701) (lf 42336097181701)) (node (lf 15504007331) (lf 1130522264463933472) (lf 15504007331) (lf 15504007331)) (node (lf 3309935) (lf 972878685588357156) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 9060679732) (lf 122059347443786) (lf 40134926016521)) (node (lf 1400875) (lf 126450682773556) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1008922871877861460) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 138003608961118) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 963886874261880843) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191824) (lf 8053932084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106488855) (lf 1103489669972656136) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 972878683709308936) (lf 3260685) (lf 3260685))) (node (node (lf 972878684649324680) (lf 1026926274868150312) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592311) (lf 981894675969933370) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 138001058545686) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 107762206408726) (lf 3178821) (lf 3178821))) (node (node (lf 15100813457) (lf 1008900880973905964) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 8412670166292385923136) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 1103490771363348516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 118758396592166) (lf 155653)) (node (lf 3422855203) (lf 94566053527596) (lf 3422855203) (lf 3422855203)) (node (lf 7822338331541218279556) (lf 8265105220901695832128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 1103500666968145956) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152083120300038) (lf 864791188308672523) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90068884532267570048622602) (lf 918839882200645684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 1035944469642133588) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 1130512370872401982) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 981902375571374166) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 954863182198292534) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151126) (lf 16442785800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 7969885227341442498568) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 954873077803057192) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228309023) (lf 1080973869248479290) (lf 4228309023) (lf 4228309023)) (node (lf 6510338139) (lf 1130512368188047382) (lf 6510338139) (lf 6510338139)) (node (lf 3260743) (lf 8191327228716233981974) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138823) (lf 109960223064104) (lf 12349472816) (lf 1138823)) (node (lf 29139809902627) (lf 8412616112101741101100) (lf 29139809902627) (lf 29139809902627)) (node (lf 118211393167559) (lf 8855473088855513284672) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545429098538) (lf 16443031590) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9887797121270329483274) (lf 116557561364538) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288702989) (lf 109958276907060) (lf 3288702989) (lf 3288702989)) (node (lf 14966972619) (lf 8855464093750886432854) (lf 14966972619) (lf 14966972619)) (node (lf 974903) (lf 1130534361507938372) (lf 974903) (lf 974903))) (node (node (lf 14295408787) (lf 954857684640038952) (lf 14295408787) (lf 14295408787)) (node (lf 3557072917) (lf 7822320307239519846454) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 1130500272888872972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211553) (lf 972878683977744396) (lf 3211553) (lf 3211553))) (node (node (lf 120957017735316) (lf 116556286296104) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691389105) (lf 1026938369496236090) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973726) (lf 1130507970409906202) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359067) (lf 90170691190816) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 1026915279751708679) (lf 13557497930) (lf 1409392645)) (node (lf 30239321546787) (lf 981879283881033772) (lf 30239321546787) (lf 30239321546787)) (node (lf 1477229061188665352) (lf 1008916275747618888) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7449960495) (lf 1130525563669954602) (lf 7449960495) (lf 7449960495))) (node (node (lf 81605370723245044590002182) (lf 9329000506) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1080980466318344244) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1080987063388291168) (lf 14698602707) (lf 14698602707)) (node (lf 7449862207) (lf 16846094424) (lf 7449862207) (lf 7449862207))) (node (node (lf 118208171532435) (lf 119852807651368) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 963870383869182006) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1103472078591655956) (lf 15101272279) (lf 15101272279)) (node (lf 3522857) (lf 108861583835156) (lf 3522857) (lf 3522857))) (node (node (lf 10805829783) (lf 1080990361923141672) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 125351439925306) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 138001058627616) (lf 1859683) (lf 1859683)) (node (lf 3359079) (lf 828753601907441700) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 125351036878855) (lf 118760409858116) (lf 1105927)) (node (lf 1035927981531652230) (lf 100062672109620) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 8043744303011894837332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 138001461477438) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1008911878976176192) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1035951066443415604) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 1103472077786349576) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 828752500516749320) (lf 3514795) (lf 3514795))) (node (node (lf 14563942549) (lf 119852807700520) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 963875879145439290) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1103500665894404116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522869) (lf 7969741119849947774998) (lf 3522869) (lf 3522869))) (node (node (lf 12953329823) (lf 94566053478444) (lf 12953329823) (lf 12953329823)) (node (lf 97926681079912863791333380) (lf 900825486644019264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 1130494776941264932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457393) (lf 108862657576996) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 3408255) (lf 828759099868315690) (lf 155659)) (node (lf 3422904355) (lf 7896071249239915102252) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167501956) (lf 8855401031261475225664) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175128805) (lf 1130534359360454692) (lf 16175128805) (lf 16175128805))) (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 1008911876090232884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960038027460) (lf 116556286476372) (lf 120960038027460) (lf 120960038027460)) (node (lf 1859763) (lf 1103500668712976446) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 117656804851798) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1026920777309962294) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881943) (lf 1103503963624030216) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 122054918258696) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 963882476215304232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 1008918473160097850) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338079) (lf 1103500666028621846) (lf 6510338079) (lf 6510338079)) (node (lf 3195211) (lf 6272631660065350516762) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 7969876242132420296752) (lf 1204363)) (node (lf 55528894308389) (lf 8412634126500250615852) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 918844283200045128) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 119855827861562) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 963882476215304244) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1080981566367072342) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 1103500669249847366) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1026915279751708712) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 8412634131997808754742) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 1130514566540247052) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178789) (lf 8191029990041315360788) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 117655797940264) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 117655797940282) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 1130514567479771162) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 12349341728) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3892740107) (lf 15973417070) (lf 4630814725)) (node (lf 56628003266595) (lf 8855464070661142249516) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564270279) (lf 8855392030659290234956) (lf 14564270279) (lf 14564270279)) (node (lf 132507192058031) (lf 1130507971886301232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 8053538823) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1026938369496236084) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1080989262948466788) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 16846274670) (lf 3162371) (lf 3162371))) (node (node (lf 10805764245) (lf 7113965608) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925158) (lf 981884781439172662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 1103475377126588436) (lf 14564368585) (lf 14564368585)) (node (lf 3260715) (lf 130851816718356) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 94561892728876) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1080990361923141690) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1130511269347491872) (lf 7181492323) (lf 7181492323)) (node (lf 3539303) (lf 7010528450110397169700) (lf 3539303) (lf 3539303)))) (node (node (node (lf 581639) (lf 126450682724363) (lf 8781623064364780814404) (lf 581639)) (node (lf 26940786663433) (lf 109955995090996) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 963886876543598676) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 138001998348358) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1026930675263766600) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 125351439925300) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406036) (lf 1130496974085505032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7969741112153366380552) (lf 3211529) (lf 3211529))) (node (node (lf 12416458889) (lf 7114014760) (lf 12416458889) (lf 12416458889)) (node (lf 532533) (lf 1035933474257109050) (lf 532533) (lf 532533)) (node (lf 15101305051) (lf 1130491477466808342) (lf 15101305051) (lf 15101305051)) (node (lf 3211583) (lf 855785094336987158) (lf 3211583) (lf 3211583))) (node (node (lf 123708011454623) (lf 8412535047308448284716) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311491) (lf 8412634137495366893632) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 1130500274499485732) (lf 15369543845) (lf 15369543845)) (node (lf 3391859) (lf 8191327236412815376420) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 109960223064075) (lf 999900283755282474) (lf 548883)) (node (lf 15235063971) (lf 8486367059599694495788) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 8486484164185122619456) (lf 56630687899719) (lf 56630687899719)) (node (lf 16108011748) (lf 134702523793446) (lf 16108011748) (lf 16108011748))) (node (node (lf 1155211) (lf 100064618807350) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 1080969471201902644) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 981902373625217110) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 1130514570298343492) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 125353386246244) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 100063611666486) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1130485979237498892) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 81373255860236) (lf 3277079) (lf 3277079))) (node (node (lf 981871590588432522) (lf 1080976068271767592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 963886874261880890) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195727) (lf 1130534358420930582) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457357) (lf 972878684917268506) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 9060565032) (lf 8781623053369664536624) (lf 1597587)) (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 8855392028460266979400) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929839) (lf 1130507971483648042) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046280383705464964) (lf 125353386082362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470564) (lf 1080976068271767604) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 8855446081551400173658) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 1130534361642156102) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044239291965446) (lf 94566053412904) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578646) (lf 8265096208204882935862) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1130525561656688652) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 7969732111551181389844) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 119854821228584) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 119853881704506) (lf 106115221553312) (lf 106115221553312)) (node (lf 193520556769312) (lf 1130525562596212762) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473761) (lf 107762877497376) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 112155286732811) (lf 108864402407486) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 100059450884148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490495625) (lf 8486484170782192386124) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 1130512369932877872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 900825483422728199) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 117655797940276) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 1130480481410842632) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 76974940848136) (lf 3227907) (lf 3227907))) (node (node (lf 10805764233) (lf 918834384642424872) (lf 10805764233) (lf 10805764233)) (node (lf 9076653868811560468630) (lf 1008906379203444790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 1103486372243030036) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211569) (lf 7010456384819777716246) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 954857684640104492) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 131949449314362) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 16442982432) (lf 15369789635) (lf 15369789635)) (node (lf 3211631) (lf 828759099465662500) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1630343) (lf 9329000500) (lf 130855172161606) (lf 1630343)) (node (lf 1333088032240467976) (lf 119852807700532) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 981897982156300426) (lf 981901275053113428) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 134704671424600) (lf 2056437) (lf 2056437))) (node (node (lf 10805715085) (lf 112159246712908) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 1080990361923141684) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 138001058430984) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 96766150443016) (lf 3178765) (lf 3178765))) (node (node (lf 828750302433935496) (lf 918839882200645672) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738356244535) (lf 918844280247222330) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1130496975025029142) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 12953329809) (lf 954857684640153644) (lf 12953329809) (lf 12953329809)) (node (lf 112713432342661) (lf 7896161332227578953792) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1130507971080994852) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 7969786164642314584102) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 94560953106443) (lf 118758665027626) (lf 1138821)) (node (lf 12013887651) (lf 7527172396562072010796) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 8486511185782886891584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076801099) (lf 1103489671985922086) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 109955995090951) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 963880277192015924) (lf 3020251173) (lf 3020251173)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 1130522266879852612) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 94561892663336) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1130494775330652172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 14832328845) (lf 1026937269984591912) (lf 14832328845) (lf 14832328845)) (node (lf 4362592289) (lf 1080980466318344250) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099727) (lf 1130494776270176282) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473749) (lf 108861986488346) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 94561892663307) (lf 1071961177267748926) (lf 872488965)) (node (lf 1026915284114751620) (lf 8412679162496524402732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8855419050058031251528) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 1130514568553513002) (lf 7584210991) (lf 7584210991))) (node (node (lf 253963) (lf 126450682773515) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 1008922871206674484) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1080983764853407834) (lf 14430150867) (lf 14430150867)) (node (lf 2056411) (lf 1130522267282505802) (lf 2056411) (lf 2056411))) (node (node (lf 14429642899) (lf 109955995041832) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091751) (lf 8043744286519220420662) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 1103466581033435156) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375401) (lf 972878684514615316) (lf 3375401) (lf 3375401))) (node (node (lf 4228112407) (lf 123153356161064) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1035951066443415610) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764448) (lf 1130494776672829472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391845) (lf 118757993938976) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 117656804573236) (lf 8781623061066245931070) (lf 11074183301)) (node (lf 127005875364007) (lf 954863182198259764) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 8412724216084984234060) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 1130522265537675312) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433759) (lf 918839882200645643) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 119853881704500) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 1130485978969063432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163))) (node (node (lf 14563860617) (lf 105557411708968) (lf 14563860617) (lf 14563860617)) (node (lf 4228341803) (lf 1035927977907241014) (lf 4228341803) (lf 4228341803)) (node (lf 1558295504352788506) (lf 1130512368053829652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326257) (lf 8191075027137100775446) (lf 3326257) (lf 3326257))) (node (node (lf 1297089471455674384) (lf 1026915279751774252) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55531042054213) (lf 8043681241621995257920) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1103503965234642976) (lf 1876069) (lf 1876069)) (node (lf 3342703) (lf 7305766427282834440228) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740061023700435124228) (lf 8053489675) (lf 122060286967896) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 7114014772) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 8855446078252865290324) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 134706147819630) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 1008922873824018516) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491159056) (lf 131949449314356) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641470535) (lf 1130511267736879112) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 104462731952136) (lf 3293453) (lf 3293453))) (node (node (lf 972878685320429704) (lf 1035933474257109032) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638576148527) (lf 1008916274136809530) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 1130507970141470742) (lf 1810645) (lf 1810645)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205))) (node (node (lf 15101075617) (lf 1026915279751823404) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289221) (lf 8486457142587358347328) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 1130512369127571492) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473785) (lf 7969849215037097885734) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 122056931524646) (lf 286725)) (node (lf 2886000675) (lf 7379562415175108132908) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 8412679173491640680512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1103503965503078436) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004101) (lf 900819990092513334) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 954868679756480564) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 8855473099850629562452) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 1130514569895690302) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 963870381587251254) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 16845438984) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293455) (lf 8191246156226359771144) (lf 3293455) (lf 3293455))) (node (node (lf 10404224882845061103626) (lf 1026930672914726952) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 109959216431162) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338135) (lf 1130514567211335702) (lf 6510338135) (lf 6510338135)) (node (lf 3293511) (lf 8781650060673777647638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 112159246352424) (lf 972878686393663536) (lf 1204359)) (node (lf 55528088969251) (lf 900814491527741484) (lf 55528088969251) (lf 55528088969251)) (node (lf 127007486189767) (lf 1035933475465379904) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545428901930) (lf 16845684774) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11611021453) (lf 117653516009479) (lf 11611021453) (lf 11611021453)) (node (lf 3020201997) (lf 1080973869248479284) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 1026938370838528086) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 1130514570432561222) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220741) (lf 963864884028997672) (lf 1220741) (lf 1220741)) (node (lf 1387137825643986964) (lf 8043681236124437119030) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798001593970114710) (lf 1130507969470382092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 108861046964236) (lf 3244321) (lf 3244321))) (node (node (lf 120957017735308) (lf 1008923970718318632) (lf 120957017735308) (lf 120957017735308)) (node (lf 106115691389089) (lf 1035945568885194810) (lf 106115691389089) (lf 106115691389089)) (node (lf 1008928926708908190) (lf 1103489671180615706) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 91270202834976) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 999910180299456586) (lf 2483134469)) (node (lf 30239724216359) (lf 981879284820557868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477229061188648968) (lf 1026930674257133640) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7449927759) (lf 1103512761998884906) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187979) (lf 131948912001031) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 116556286296116) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 123153356243040) (lf 14430134467) (lf 14430134467)) (node (lf 210014640652382) (lf 16443490398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118209782145171) (lf 123151745187880) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 8265123229802647207990) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1130493676355878932) (lf 14564384969) (lf 14564384969)) (node (lf 3162411) (lf 8191246162823429537812) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 131948912394280) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1080989262411497530) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1103486373048336416) (lf 6913040483) (lf 6913040483)) (node (lf 3408231) (lf 7231871364596804927524) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 125353386082356) (lf 122058944790596) (lf 73735)) (node (lf 8486322024707295297670) (lf 1080963973643681844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 8265105231896812109908) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 134703329247300) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 105560230330375) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 123152416636980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 1130493675550572552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567))) (node (node (lf 12416360585) (lf 123151745237032) (lf 12416360585) (lf 12416360585)) (node (lf 532539) (lf 981890277923356730) (lf 532539) (lf 532539)) (node (lf 9224371956933029675162) (lf 1130534358286712852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 93468555034646) (lf 3359031) (lf 3359031))) (node (node (lf 15100813471) (lf 819749694074175532) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115941660810297348) (lf 7822338327135587500096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 195719848296484) (lf 1103475378200330276) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 8191246171619522560036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 855785095679164458) (lf 286731)) (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 963875881427320896) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 1130496976098770982) (lf 15504023753) (lf 15504023753))) (node (node (lf 221195) (lf 1008906381418037302) (lf 221195) (lf 221195)) (node (lf 95669055742090) (lf 1026926274868150324) (lf 95669055742090) (lf 95669055742090)) (node (lf 120960038027404) (lf 1080980466855444564) (lf 120960038027404) (lf 120960038027404)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 119853881704455) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1035927976698921014) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804250415303) (lf 1130525561388253192) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 130851011411976) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 1008918473160097832) (lf 10671579283) (lf 10671579283)) (node (lf 105565935550638) (lf 112157300195386) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087639) (lf 1130522263792844822) (lf 6376087639) (lf 6376087639)) (node (lf 3260747) (lf 7969732114849716273178) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 125353654517800) (lf 108863462883376) (lf 1335435)) (node (lf 55528894341157) (lf 918828890037256236) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 7896161336625625464904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929895) (lf 1103478677137915946) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13758472325) (lf 119856096297018) (lf 13758472325) (lf 13758472325)) (node (lf 95119232770189) (lf 1008918473160097844) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 8412724223781565628506) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 1130522267014070342) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 1035922479140667432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 16442818572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195173) (lf 87970862596116) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 1035947767908483112) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 1008926169741606970) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 16442933274) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375457) (lf 972878685319921696) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 9328607284) (lf 999917876880851032) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 1026915281094344748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512009) (lf 954875279242330188) (lf 13490512009) (lf 13490512009)) (node (lf 131957436235982) (lf 1103489672657010736) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 9060679738) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1035945568885194804) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 126451891126374) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 1130525566756962392) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 131948911951912) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 981884782378696758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272265) (lf 1130496974890811412) (lf 15101272265) (lf 15101272265)) (node (lf 3309867) (lf 8191327227616722354196) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 126451891093562) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 1103490771094913056) (lf 6913024067) (lf 6913024067)) (node (lf 3391851) (lf 7231889378995314442276) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 7113965575) (lf 111063962566726) (lf 1122439)) (node (lf 26940786647049) (lf 112155286782004) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439491) (lf 8265123246295321624660) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 138002266783818) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1080973870792310856) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1080989262411497524) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 1103478674856214536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 93467615510536) (lf 3227913) (lf 3227913))) (node (node (lf 14563942537) (lf 131948912001064) (lf 14563942537) (lf 14563942537)) (node (lf 532525) (lf 105560230330426) (lf 532525) (lf 532525)) (node (lf 14832853205) (lf 1103472078725873686) (lf 14832853205) (lf 14832853205)) (node (lf 3244351) (lf 891813891356016662) (lf 3244351) (lf 3244351))) (node (node (lf 1319057) (lf 864785690750566444) (lf 1319057) (lf 1319057)) (node (lf 125908377182403) (lf 918839884214009920) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 134702523777060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424627) (lf 8781623046772594769956) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 126452897726475) (lf 8781505956480817807402) (lf 548899)) (node (lf 11476983971) (lf 864785693569187884) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 8855419045659984740416) (lf 56630687883331) (lf 56630687883331)) (node (lf 15436906696) (lf 138001058676774) (lf 15436906696) (lf 15436906696))) (node (node (lf 1269899) (lf 105562176487482) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 105561169854516) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8855419057754612645974) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 16443277380) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 126452897874022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 7527136373262611120182) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 1130491476795719692) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 87970325725196) (lf 3293463) (lf 3293463))) (node (node (lf 10805797013) (lf 112158239719464) (lf 10805797013) (lf 10805797013)) (node (lf 105015575691422) (lf 1008922871206674490) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195679) (lf 1103469879971020826) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490125) (lf 999900282681540634) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 9060679720) (lf 12752191550) (lf 1597603)) (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 954873080219074632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 1103489672254357546) (lf 7584211047) (lf 7584211047))) (node (node (lf 139275) (lf 125351036928011) (lf 139275) (lf 139275)) (node (lf 96768634470540) (lf 112158239719476) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933443) (lf 1008926171352268890) (lf 5704933443) (lf 5704933443)) (node (lf 25233924214) (lf 16443326538) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 100059182432296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 8486457137089800208438) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 1130534357749841932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 91269397528596) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1026943867054456872) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 1080983764853276730) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 1130534358689366042) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490145) (lf 7969876233336327274528) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 112159514787892) (lf 118760007204926) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 864791188308672564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270217) (lf 981896876067078220) (lf 14564270217) (lf 14564270217)) (node (lf 131407076245678) (lf 1130514568956166192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 900825487650652224) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 1008926169741606964) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1103463281693196296) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 81372987424776) (lf 3252619) (lf 3252619))) (node (node (lf 12416458903) (lf 963870381587218472) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 1008906380142968886) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 828750302432985110) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140627843104918) (lf 963864884029063212) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 16845635616) (lf 15369789603) (lf 15369789603)) (node (lf 3244399) (lf 7969786163542802956324) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 131950724382772) (lf 8191327255104513048646) (lf 1122313)) (node (lf 1333091880732508168) (lf 123151745237044) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981896882577490058) (lf 8412724220483030745172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 138003206307928) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 963886874261880839) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 126451891093556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775721031) (lf 1103486371437723656) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7969786148149640167432) (lf 3195149) (lf 3195149))) (node (node (lf 972865490509791368) (lf 954868679756480552) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362592315) (lf 954873077803057210) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 1130500273559961622) (lf 15101305037) (lf 15101305037)) (node (lf 3440961) (lf 104463671476246) (lf 3440961) (lf 3440961))) (node (node (lf 15100813457) (lf 963864884029112364) (lf 15100813457) (lf 15100813457)) (node (lf 125908377215173) (lf 8043735284817523802176) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427854647335) (lf 1103489671851704356) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408249) (lf 12349390886) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 9328558120) (lf 130853293113386) (lf 1204357)) (node (lf 15235113123) (lf 7822320301741961707564) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1008911876761583680) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 1130511269750145062) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652990688889487364) (lf 109960223064122) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 981894675969933364) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1008923972329013334) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1103503967650562116) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022085866012676) (lf 864785690750451752) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 100067571941522) (lf 8486367065097252634678) (lf 100067571941522) (lf 100067571941522)) (node (lf 8191327264458147414166) (lf 1103475376589717516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277083) (lf 91268860657676) (lf 3277083) (lf 3277083))) (node (node (lf 14832377997) (lf 1035944469373550632) (lf 14832377997) (lf 14832377997)) (node (lf 35738356162593) (lf 116556286296122) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 1130496975293464602) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490133) (lf 7969903251635556663322) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 94567328596012) (lf 13154844740) (lf 1409359877)) (node (lf 125355399856260) (lf 8265123224305089069100) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 981894677983346760) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 16443064362) (lf 7449960551) (lf 7449960551))) (node (node (lf 385055) (lf 7114014727) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1026937269984591924) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1026943868396666976) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 1130525565817438282) (lf 2056413) (lf 2056413))) (node (node (lf 12282224791) (lf 112155286732840) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 8265105215404137693238) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 1130488178797658132) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408169) (lf 7969849205141493235732) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 125351439925288) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 123152416636986) (lf 5570617411) (lf 5570617411)) (node (lf 123709958095008) (lf 1130496975696117792) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424613) (lf 8191327234213792120864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 119856096297012) (lf 108864805060676) (lf 13221666949)) (node (lf 819750800901554310) (lf 981884780365135924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 1008918474770874444) (lf 58829979639883) (lf 58829979639883)) (node (lf 24696987696) (lf 1130525564072607792) (lf 24696987696) (lf 24696987696))) (node (node (lf 1695903) (lf 954868683447631936) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1080983764853276724) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 1130488177992351752) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 7305631303900850290696) (lf 3350935) (lf 3350935))) (node (node (lf 14564139159) (lf 109955995090984) (lf 14564139159) (lf 14564139159)) (node (lf 4228341787) (lf 900825483422728250) (lf 4228341787) (lf 4228341787)) (node (lf 122610245066907) (lf 1130514567077117972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 6272631657866327261206) (lf 3391797) (lf 3391797))) (node (node (lf 10625756967207516225552) (lf 1035922479140732972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 8265042170506912530496) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 1130525562998865952) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375473) (lf 104464611000356) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205138888510980100) (lf 9329115188) (lf 130856380121176) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 131948912001076) (lf 58827831877675) (lf 58827831877675)) (node (lf 182524098199620) (lf 1008922872817385556) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 792721505079361672) (lf 1035944471588290644) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751783085) (lf 864791188308705334) (lf 106114751783085) (lf 106114751783085)) (node (lf 47834326425623) (lf 1103490769484300296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 7969849198544423469064) (lf 3162383) (lf 3162383))) (node (node (lf 972878685320413320) (lf 105560230330408) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4228341815) (lf 1026930672914726970) (lf 4228341815) (lf 4228341815)) (node (lf 1810637) (lf 1103489670912180246) (lf 1810637) (lf 1810637)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1035922479140782124) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 8855392024062220468288) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 1130514568150859812) (lf 15504007335) (lf 15504007335)) (node (lf 3506553) (lf 107763280150566) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 130853024677926) (lf 548869)) (node (lf 3422871587) (lf 7527136367765052981292) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 8486466149786613104704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 1130525563267301412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490069641) (lf 918834388870463542) (lf 13490069641) (lf 13490069641)) (node (lf 96218878664867) (lf 963875879145439284) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849485) (lf 1035944470581657684) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056371) (lf 16443228222) (lf 2056371) (lf 2056371))) (node (node (lf 3422740499) (lf 1008923973604081750) (lf 3422740499) (lf 3422740499)) (node (lf 132503030833297) (lf 981884780365168694) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 1103500665089097736) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 111059801817096) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 109959216431144) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691372719) (lf 954875276826345530) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001951) (lf 16442900502) (lf 53332690001951) (lf 53332690001951)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 117656804573224) (lf 7969849220534656024624) (lf 1335431)) (node (lf 29140078370853) (lf 7822338316140471222316) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 1080969471202246720) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630361895557480490) (lf 1103500667102363686) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 13758505101) (lf 117656804573242) (lf 13758505101) (lf 13758505101)) (node (lf 11068262641749675245580) (lf 109959216431156) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 1035945569153761366) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 16443293766) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745045) (lf 981879282806915112) (lf 1745045) (lf 1745045)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1103489670241091596) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 8191327223218675843084) (lf 3277089) (lf 3277089))) (node (node (lf 120956615032972) (lf 1026938369496236072) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691323553) (lf 117654858416186) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926440472734) (lf 1130511268944838682) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473755) (lf 7969741125347505913888) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483200005) (lf 100064618266676) (lf 14497022040) (lf 2483200005)) (node (lf 56628540153895) (lf 8412724198492798189612) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125765) (lf 8043735291414593568844) (lf 119310502125765) (lf 119310502125765)) (node (lf 110620845065368920025317422) (lf 1130534359763107882) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 131948912001035) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 981902372551442484) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 1080987063925211232) (lf 14430134419) (lf 14430134419)) (node (lf 210014640652350) (lf 16846143582) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782210711) (lf 125351036878888) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8412697182392592056374) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 1103473178103300116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195179) (lf 118757188632596) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 8053932072) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 125352379449402) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1130507970812559392) (lf 7181475939) (lf 7181475939)) (node (lf 3424615) (lf 7969741127546529169444) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 125351036878859) (lf 130855037943876) (lf 188423)) (node (lf 26940786663461) (lf 100063611633716) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8412679184486756958292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 138001864130628) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 963880280480464968) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1080987063388209204) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1103473177297993736) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 828753600028393480) (lf 3383707) (lf 3383707))) (node (node (lf 14563844233) (lf 125351036928040) (lf 14563844233) (lf 14563844233)) (node (lf 483381) (lf 1008911876090232890) (lf 483381) (lf 483381)) (node (lf 9224371956933029609626) (lf 1130488178931875862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424567) (lf 828759098526138390) (lf 3424567) (lf 3424567))) (node (node (lf 12953329823) (lf 7084369473998944649260) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 7896125303430559924288) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789637) (lf 1130496975964553252) (lf 15369789637) (lf 15369789637)) (node (lf 3506545) (lf 7969903257133114802212) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548875) (lf 3473791) (lf 12349423658) (lf 548875)) (node (lf 11476967587) (lf 8265006130714777223212) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 8265123235300205346880) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175128777) (lf 1103478676869480486) (lf 16175128777) (lf 16175128777))) (node (node (lf 352267) (lf 1035927978913873974) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 1035933474257109044) (lf 94569476931722) (lf 94569476931722)) (node (lf 990904631520952460) (lf 8412697199984778100822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056518695862450) (lf 1130534361105285182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 119855828107354) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880016) (lf 100062672142390) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441649815) (lf 1130534357481406472) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 8191327221019652587528) (lf 3211543) (lf 3211543))) (node (node (lf 14698143899) (lf 1026932871938015272) (lf 14698143899) (lf 14698143899)) (node (lf 105565935550622) (lf 1080976068271767610) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087583) (lf 1103503964563554326) (lf 6376087583) (lf 6376087583)) (node (lf 3293515) (lf 7969759136447480545306) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 126452897726504) (lf 118759067680816) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 7896161321232462676012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 8265096218100487585864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 1130500274902138922) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552835717) (lf 123154362794042) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1026932871938015284) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1103503967784779846) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 94565113888808) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65425170161703) (lf 918834386655871030) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 16845471756) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 119853881704488) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 1026940568519524410) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556818520) (lf 16845586458) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408225) (lf 104464342564896) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 105562176487476) (lf 1071975470918910040) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 1035922479409578028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 8412679180088710447180) (lf 14564270277) (lf 14564270277)) (node (lf 131957436235950) (lf 1130511270421233712) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302667) (lf 8053538827) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 117654858416180) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369477) (lf 1080990362460094566) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 1130534362850115672) (lf 3195139) (lf 3195139))) (node (node (lf 12416376981) (lf 8053489704) (lf 12416376981) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 8412724203990356328502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905638600) (lf 1130500273425743892) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3391789) (lf 8781623037976501747732) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 900814488306352172) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 131948912394298) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 1130512368859136032) (lf 6913024035) (lf 6913024035)) (node (lf 3441003) (lf 7305676355290286866468) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 9060565044) (lf 118760544075846) (lf 1237127)) (node (lf 1333091880732508196) (lf 116553870164020) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8043708269824413548682) (lf 981901274113589332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 2007224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 109960223457352) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446953) (lf 125352379449396) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 7969759126551875895304) (lf 3260681) (lf 3260681))) (node (node (lf 14564139169) (lf 8053538856) (lf 14564139169) (lf 14564139169)) (node (lf 434221) (lf 1080969471201902650) (lf 434221) (lf 434221)) (node (lf 14832853197) (lf 1130493676490096662) (lf 14832853197) (lf 14832853197)) (node (lf 3277119) (lf 12349259798) (lf 3277119) (lf 3277119))) (node (node (lf 1581217) (lf 900814488306401324) (lf 1581217) (lf 1581217)) (node (lf 117111747322053) (lf 8855355995265201438784) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 138001058660388) (lf 1892455) (lf 1892455)) (node (lf 3506547) (lf 7969759143044550311974) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679691) (lf 108863060230186) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8855301941074556616748) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 981890279936835648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108011720) (lf 1103486373450989606) (lf 16108011720) (lf 16108011720))) (node (node (lf 1400971) (lf 105557411708939) (lf 1400971) (lf 1400971)) (node (lf 3288703019) (lf 918844280247222324) (lf 3288703019) (lf 3288703019)) (node (lf 6375989323) (lf 981902374564741206) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 16845930564) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 94561490010152) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 1103472078054785036) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326231) (lf 828752500785184780) (lf 3326231) (lf 3326231))) (node (node (lf 10805797005) (lf 963886874261880872) (lf 10805797005) (lf 10805797005)) (node (lf 1581121) (lf 1035944469373550650) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 1130491477735243802) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391829) (lf 7969849208440028119066) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 94561490010123) (lf 972881985465417790) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 954857687056285740) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 62129856897103) (lf 1130511270018580522) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253969) (lf 126450682773511) (lf 253969) (lf 253969)) (node (lf 95119165653132) (lf 963886874261880884) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933395) (lf 1035947768177016922) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161176) (lf 16845979722) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671546515) (lf 3892740136) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 954863183674900534) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1103464382010146836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 7969759133148945661972) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 123152416636968) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 119854821228602) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179297) (lf 1103472079396962336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 108862389141536) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 116557292929076) (lf 122058542137406) (lf 11074117765)) (node (lf 100617059360931) (lf 900819985864507444) (lf 100617059360931) (lf 100617059360931)) (node (lf 972888033719779464) (lf 8855419052257054507084) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 16443113520) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 900825483422728203) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1026940568519524404) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1130484879457419272) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260675) (lf 7305586267904576503816) (lf 3260675) (lf 3260675))) (node (node (lf 14563942551) (lf 981884780365135912) (lf 14563942551) (lf 14563942551)) (node (lf 12886417590) (lf 1026920777712959542) (lf 12886417590) (lf 12886417590)) (node (lf 1558297154224275530) (lf 1103489670777962516) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260721) (lf 7010483406417541988374) (lf 3260721) (lf 3260721))) (node (node (lf 1318945) (lf 981879282806980652) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 7822320312737077985344) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 1103500666699710496) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 12349374500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950981) (lf 8053489671) (lf 8781623065464292442182) (lf 40134925950981)) (node (lf 1333091880732491784) (lf 125351036928052) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982089117834) (lf 8486511196778003169364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 134705074077790) (lf 2007251) (lf 2007251))) (node (node (lf 10805715081) (lf 963886877550231636) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 131948912394292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 1130507969201946632) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 12349145096) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320429716) (lf 963875879145439272) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356211759) (lf 963880277192015930) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 134702523662358) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 981879282807029804) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 8265096213702441074752) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219142) (lf 1130511269615927332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424633) (lf 972878685722574886) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 3892641799) (lf 8191327239711350259754) (lf 1335429)) (node (lf 8338730055520019054755) (lf 7896107278036934131756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 8855446067257749012544) (lf 118210990497987) (lf 118210990497987)) (node (lf 58830516477995) (lf 1130512369261789222) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9887797105876965343236) (lf 112155286781963) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288703013) (lf 1008916274136809524) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 8486529212276024311894) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 1130525565414785092) (lf 974951) (lf 974951))) (node (node (lf 1243039678052057092) (lf 900814488306286632) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3557187621) (lf 864791191127326774) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 1130496974353940492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293467) (lf 828755799320117260) (lf 3293467) (lf 3293467))) (node (node (lf 14832279693) (lf 116555346772008) (lf 14832279693) (lf 14832279693)) (node (lf 4362477601) (lf 981902372551442490) (lf 4362477601) (lf 4362477601)) (node (lf 1008928926708973774) (lf 1130500273828397082) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3539285) (lf 118757591285786) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 900814492534374444) (lf 13289062470) (lf 2483101701)) (node (lf 125355869642884) (lf 8412697176895033917484) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166948361) (lf 1008916274808094792) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 16845717546) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 9060565050) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1035944469373550644) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8855473106447699329120) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 1130534361910591562) (lf 2007261) (lf 2007261))) (node (node (lf 14429708439) (lf 116553870114856) (lf 14429708439) (lf 14429708439)) (node (lf 101717107859607) (lf 8412679167994082541622) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 1103469879568367636) (lf 14564384981) (lf 14564384981)) (node (lf 3424553) (lf 8781505944386189901844) (lf 3424553) (lf 3424553))) (node (node (lf 6375858207) (lf 125352379449384) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1080987063388209210) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062240) (lf 1130500274231050272) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457381) (lf 8781623044573571514400) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 123154362794036) (lf 111063828348996) (lf 13221798021)) (node (lf 1035923583015338118) (lf 1008906378532012084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 1026932873280389196) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194289) (lf 1130534360165761072) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695919) (lf 963875882433953856) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 119854821228596) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 1103469878763061256) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3449251) (lf 87970057289736) (lf 3449251) (lf 3449251))) (node (node (lf 10805747849) (lf 112155286781992) (lf 10805747849) (lf 10805747849)) (node (lf 3959775259) (lf 918839882200645690) (lf 3959775259) (lf 3959775259)) (node (lf 122610245001371) (lf 16442884116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 7305649325995941199894) (lf 3473717) (lf 3473717))) (node (node (lf 10625756967207516225552) (lf 94565113954348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412128261) (lf 8412616123096857378880) (lf 46734412128261) (lf 46734412128261)) (node (lf 195719848542276) (lf 1130534359092019232) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408241) (lf 7969849213937586257956) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760605864921497911300) (lf 100059450884103) (lf 130856782774366) (lf 79791760605864921497911300)) (node (lf 90067113590792198824411146) (lf 8053538868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 182524098199564) (lf 8855464092651374805076) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023635) (lf 1103489673596534846) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 116555346771979) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 900819985864540214) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 1130512367248523272) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 107761266884616) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1080969471201902632) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1035937872303685690) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1130511268676403222) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 118757322850326) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 94565114003500) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 954868682172563520) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 16443015204) (lf 16577847527) (lf 16577847527)) (node (lf 3539321) (lf 108862791794726) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p36463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4289bc093226e46548dec1971b7d44de0d681af1b3e44dc6ba51bb8a2a16a28dcc61d0776155423351b7812a44da8dad0b91d6146ce6d490b91b55119608291a4801300242328e70a363271413e896ca35f01ec001812ca347468c0614819925e2064320913488cb0b7c35e833b22c20e540e581a480130b7c0388009041a11928d6d1a9018546968d280c2a3571fc4388497f92fa18bc4bf51a98e22469e3f88700a34b1b6438151a38e0a0be43acc6db0eb146868d08db3037a359a8d0c1b5037236428cfc0070831467630e8d84a33702340478d9ca33303b468251978c7a27728cacd9f036a35d28c8cd9d036a35ca8c7c8010e19457e033915e80130b7c004807108cb1194738516b81de3752420c2df00e2119619d825c80130b7c049918d05663b2c35e86bb003e00c401a915b1082465406480dd0356074c0e280b308ee068c23c8009039e463a004c03122b607f416f918d0566023c164919100ce00248cb8d9f1cba3954082849f0aaa1874232916b030d465e1368295232e39b40b28d00a32f0b2404786bb0932187452182810e8e1b4437f80c301de365c2aa8ddc801337ac6cc8db91c0e37f408280ef0011465616f8391072a0cec8c9c1ef0765464616f918d056646441ca833b068a35e28c8c03122b600d435d80dd03a6073c23b8d751ade359c6c28d91052a18742aa8a42a31f463c6b9484185be024c8c682b31d96210419d8259125a464c8c88e30a22f03240799116a327270431a8661138937de6fb8ce5087637ea8c8c27d0c7a25a2496c92f0c7a24b2420c03122b600d400f82df0126463415986bb071a448c1ca8397016603740d581d3039e071423c8477232235d46b98d6b1b2235bc6b38d850586023c077849f0aaa0a544209134a3230acc033918f23220b240478e551bfa374475e829501de127c89a51918c3a24bc1b4896aa31f36f47178d9d1c8638ec07782c3011a0414004c49f0aaa00228c6c2150521462e2f7841ca3130e5c0ec5187845632628c2c3a306760e328c1c7350db31b64389812ca3030afc03480c3226a1c041cb86d5071a1ccc193824ca2ff0e5c193838ca2a34544397517d836a04b28bdc60d047945e617a90b5049945de400872ea2eb200c38c5173856a0ae404b82db22dd45c615c916f841e0a423c6c8010ef9118640186fe8013061c38c871d0da21b6437f878d01860024230516d838a0b541d38390a2d71c743eb878ca2d303bc8b25167872203841cb849322cb0764061912fa25e1c828b1c0c9061545860e283a5072145661029158a2bf041406186fd0dfe1c0436686d10daa1c8438c871103b6061c2c0812ea2bb015c35e8237006205940d1915b8396442a8acc06904d604b412691578e261f5c39a5155825a01ec8a9c70d22a32004374514f90061c2a8a6c8090fd1450604b9140a1530264854514b8db61cda8a4d0b90a49451e4059145900a1f328a1c73701861b6c38251378d7644da8a0c2db051908e611c801f047d44fe19e913d874a0e3289dc095226d44e6102824ca26f043c0c9513585ea44ce06191318ea244be40086fca25b1aec24d849722573acc85c8ebea253035406b8394a24f446c70551258d761a1433d89270b1a160c49289290a86147a891c0c901960e52890c071223f0b7c88dc20d04b91f8e036911a8dc31b843f1511d8afe16f288dc08902e205b40649119819603e488bc3b30721445635986df8fee1b7c3f08658a2271a5c87686c6a22301cc1df9106a21f0084886c035046d442e35d9109812a064a847c697211d441e342867b085e10c4253851ea20b1a5c35a438f8a4e1ada1c6c38f01b60e32373c8070dce1fcc35a510385c6195406e8390a2031abc1aa814106320d3287fc53b21851da634983ef0af213a2372c6e50ed1086610b82190d1d432e2be90caa1fb136487dc79d0d6e1b8e37187fca1f3439c876d0ed100d43de0a0834ea1eb029c24850f38d321aca878c6970d9143be3fa875d900a1d72876c6e70fe61ada875c9fb06ce276a874c6970d6d439e35186c8a1cb20243b250e38b5e1e5c40287aea1c307b486fc1270345437625c8558a1b71a4c25d853f0af6049c27550d986d6276a86bc4b309b14356297841320ed1fb63f6866e8f331fe43cc47a38f4620243f950d381f60c2a868c6df0ece0cca3d0c8090f41433e1d890cd86120c0407050cb83e6029c0d250c98d0619d484d428985b60a22863c2d9051543163628659100e20243ee50c38d6643062d787b18fee1fe43d850bf8a5642f625884d6a17700740198402a173026425083c708ed42de17b90b58e5e20043a850b38f0642c63eb8712a15f034c06c803684270844109868ea15b01cc250842ca157026468690a9894611da7a6c4ab01c13d162ba848c9e573d3479584f91e8916860e385a0a14f15d424850a580da03e404450a380da42862298088a13f03ec1d4830e8a4719ec28f8ba68a3b148c33f851c8b4734042aa8d0c8b3f168c06e859ea13b1a1433b909b8afa1b0284cc2dd0519425e35a85e1212b1fd43ddc8050f75424e346867f0392072c1a6509188b6156a847c6b50d8e42363f98c9b9012201a634cc6918f614b464d4c698a6214dc634508b8a761ae2844c4bf098200da843c5810972155a841c52f2105421684285310a662f72842cbd90a76300a841c4130881) (ReplayFast.packedGroup 6 0x6a2920c365248249161b38a90a48720143d2524186ce2be435186bd0d760d9c56d86b50fe6202440390f10afe160c57281f70b791fde3fc87f6a47f368c8c08d7aa47b45b48b9523b9af248e68c08da0a46f20143cb52358a8616ea919c96b06ce252a914c2911c65486e1cb9229243548c64ff8375142948be9148b6ca45b01a489c824d238a3672915c3a31b4148a61be8375163d486e1bc8b0ea42f07dc1d852118cae193a905c6a10b0a1b228fbd1fb1d0947ce74284991d1d464604a9190a36f072c1ca5191851e0a3401880db221546060e491b6a2bb00ec01e8d250332355289fc809100e43c2385c70b10061baa88ccd9d0c3a36aa07bc0c901ee44622d1c5a319b9449605d8e70a16f0af415f8e0ca157126c24b920a9a8b073c19e839494a309b46f1423f8216456a05dc2e70176482417191610d7a11840e581cf03a6068c0938169024a16ec11f89231266449449485371d9908fe0b282e724120b8c23080dd0caa08fc136860319d108fe171846101ba194432a8a511bc6182c11f4a5185c6118406e88198c061952368c20d046d02ee35e80bb05c64584368816508c2072c0d146d1a282206400e915b233602ec36882e322c2294240cd14101761b4417191611032456c8cd8a5188c247e4528826b1a0929460e981cf2282206c8928e4290370b8c15f8069040a460424986550ca217bc32b90b72385206605d82e322c247e436891411036037432a86510bde195c01580330d76037423b8031057e0904034818d233608dc90c8927125e44cc22e8818903700cc015803101760b8c8b091f90da20afc120806922821aec1c88397046e4864493892f103644d4249845d0caa194423b85ef0cae20668ef8e3a8da302ec17181ab08c30e541aa8390817702ec0b582e708c202ec36881ab0d7646dc2c78ecb04824504341867b0db21874317863d0e8a42e4304866114a11d166e881af1b091b460b581591259163e4ff836713bd02ee23080bb03560afc03491410d761b44521892f13fe09ac90c81810b1e33ac66e820522160a04018801d006603fc0858749047642ac66b87f10bd634043698cfb0772012400b46d188c206ac76582bf048201a48a086bb0d0619ec36886d90c3a2064496910b0062007411b92190e8924b68f98d67035a35aa40ccecb2282118436886d90c3a06ac12086bb0d0619ec19e91b7072a037c49681b9035a377467085a90a2a09ac40c492d84821aec341867b19ba36ac13590b91033182449646d9835636f40d681af1b3a46dc6b946d188c202ec05b8ecb228244fc8b080d101be1b648c88ceb04d61b4236cc2bf048201a435d86830cf6187436c826b0e8b24b42f786090c5e42e48ef46d983561aec66d8d01036a11dc66e80332215118676582bf00d2450490884610e8a09ac36c816b02c2336c6758cd7011e0814080812d0e261f5c8cc86448db31d141358d050e8a099c8b584611d96484415f80692282059440c8de71ade3514047820502021b6432248198d7a2062322c0690e061cd4061864504a920660b2915d03511d1676582bf048201a435d86830cf624b4497881b0c1218bc32090b92266486c8fb80ef02d61d12230cecb057e090435d86830cf60c9c1c68397074a1184496892f1036206430491f701de42e43a2c61d1ba11186193838d074a0e5c8a082670486485c71f82bf00d2023c3a2862f0c720a0406184610e8d1d1604782bf00d2468c17c86410ea20a044008744a42f03a48fc80ef1a2a45746dc51f1a42e47c468f5227893a12648fd8eb68dab1aec71d90b91c711b3603482c301861c0436a87330dfa1b343a891c322720c9c1c683970c6a0bea912c09705b60a34148829303fa4602911c2050be60952910c7f10e65487e0968d72a43b03b40748cd2a43703b48fb861d1a014866133826b19c9485e15082991bcd48460e7833d227e0e341ca839705b648440ac91f8a42346dc8cd92111b7a05640a78ceb1a9a07648f792158e4a484e3f886eca42305640a792110d9a1ba439081d919c247bc6a0521180d20b0c37e872f0186126424e920f04d619148e1520f8d76340485c8cfea3df01a413591eea40703bc9018dbaa41b1874710520b9c4242e470f520980123892903c1f10b49481603380c3235204d2901c0ed02d633a2900c6bb09e613fc2d48e28a3ff0f0424851fd81ba0e528fdc6bb21723aa28fcc0ef01da33828fbd14101de03b46de91f582d633aa368d1410396442c0858d4d00d20b0c1d28197071a347c1938043013a1bcc37a86cd0da21cbc3a982530c6a0bda8f9c1af036a365a8f8c2951a3147be01e807aa3db1a1c33d81c522c20d3c1ca51eb9c4217cc75251e990061bd2899d13305ed479e35d8d9b1b5617cc85c8da8a29b3aa48dd8ec68f731784337914d0f7147964018746a34f469c39951e383ee0eca8f0c069238546ee25391baa3bf388468091c301da42da8eec6fd10021bca8edc62f1791476635e815323af05340d151d58d7a013402781a6a33f126424e8ea48dbb1e1c06186dd0e0d1b6e39787370d9a1b6c3748785233d474e36a91d18e02030a8e7c0c30dfa1c0436686d50dd21e048cfd19f00fd47363f88780a397169428d51c98e6e1eac3c251c780d201ac70f51c583fa0a428e1c205049d47061dd84ff083946ee35d91baa37f00c4148519585b6)) (q (ReplayFast.packedGroup 6 0x3740e692c9019e1af435d861d0d86462475e52d59ba242e46e752d18e4e1c4c0d58065026616040ed52c9a5a23802961c0db01924b4c18781c104d24b2c0e692c325924b4470386c30cbe382a969c1c104d24b2c0e680dd01b60e5c96192c925a2379c7039191060a19443618e0aa5a34a3c71f52cf8fae1dba966cdbd251e36e2965c0eb1ba94b2644b817f074207040e681ab01ba036c032863f0fae1c9c9628ddd258f1b0c94e8ddea58b06ac0ec52c3912e05fc1d081c1039a072c0d580dd01b601946e38df301d64a3c71992c18c7e1f5c39381d8912f072c44b92bf865a3a22897c0c3225e077a8ffd28f1c66037406480db019e1af435d830f24ba197c747861d1d0a462623991ff08ed225e0e081cb230201946b58d7b01d60b2c8c483b1248e09ac1ce923b06fa225a91dd181038235ac0e58d7b073a07346c892b90356036c06186fd10021d4417d8657247546268c091891a2600ec0e68d912572072c6bd82cb038235ac07581ab00ca036c95e80c30dfa200439086f30192076404e839705260c2a8c4d181039a364495c81cb1af60b2c0e08d6b01d606ac03280db257a030c37e88010e421ba40cc8d39007a01ec1349188a57b023c0458d732542344a95cc6bb092e126c6c290b91b0535560e581c11b8e03ac0e68e8d0356019435d92b91aaa040409784ff1d0642e474280912577125c06152b9839607046e380eb039a3a340d580650332349404580c3256f125c24d91f6a48f392c1968d74a31307048c081ab1ade35ac8c49246a56b06ac06480db056e36e48c4830a8c7f0b14102808f0e061cd406182550bde18fc32a912d1da14ace16a91b6a56304140da808f06c60cb40c29281255f46ac38d52ada4362db28b7c65f0c9d37ae6f58e2f012e45ba955d2ab1b694a3e107928ea5570d8c72352a988ee395238fc1b7011a1c7a953c20f05694a963b98786a547197c18752a181260aac146529f85ae4a7632f86508e3f0e140c287710f561c7a8eed1dd01854a6e02b82ad041e08da385c6ff0185047601e806501d601f4385811ca53303ac0728dbb032e346a94bc1030202366c8c08d70a52b38bc1b18e4aa527025c928529181ea0c2a947c09705520a3a946d21503b121061068840a5170d9c5e2528980b61b42943c36303094a1603280e5013a01f4941d2130ded4a06082812ca4ff0d8c13f527d897216042ac527b80e2230a93ac1cb24db0b541c852678966135a918c08f04fd0e8691980bb24ce36bc91883a100ea49941aa873f8e7e0dac1b28a7aa48b1d048824bcf8f4a1fea3bacaf706ce2f3a39fd24516d90e868c080950d0e19ec0eb8197247a0d341a9824124a20ad417383a904de1d0c39f87770ff21ffc3ba910518522f441ba83a08e831fec3f2874104dd48c69338daf017648cc03a927524da49941aa92310676072c2308de305aa09ac6f55231a322379c8c086870cf60d4c6f9923124f20a5c6f552798d7a0b4c18580c901ea49de885810b035149b66d7918124ce49d48c8923301761a1c33d81971bde07bc0f6927706a637cc91891f124da37aa93bd16d067637ac1358de2a4eb36bc05d9273046e4604343867b006208348ad8352a4e7025435e86bb003a016c02b8193038206a2936c2d30615499e6d780bb00ea49b4933926506aa49a69348a7aa4db48cc936822724e30da453d526d9b5e025411081c1032e442c018926d0b1d49be1b389fea4db0ae415b926b85a20a42934c3651521499e05d8daf00ea49941aa836706d62db2932d1810d0e19ec0b9823f0699498e03280eb035e076409691ab0e4949863eb874aa4b71af435d925a8df71eac37d525f9b32497607a82af0615496e2e0859ea4b3056466e5257a2da367a92ac1ef0345494610a82d9052148ee8c080dd039a19446c8918d8d86364a6c6c2d304b91e963f287408f2f19ec342815502de147a3b2c67b0d0a14940ab851a832b01340d440bb832a49440ca837d0175148e0af8165075d06566d791810a461aec5d986bd0eca042c0ca910b039a36442c185bd17791d9658786a30eca49545e84765a302148c05d921b245e0dc491986bd17321d9491d8a7b03de0ec40d48bd10f2e149c29b85c117791e5e6c6817119b609a46b782af06de27fa3b2cb9914f6148c58786a30176486c9178313066a1d944048bd10fe6463435b4523961e1a8c35d8bb30176486c917868502561e5c5e89255173212cc8c686b70fea20143d285230ab1495635d8bb30d7a19cc34284eb21b6149c5d386b7097216343fa92430ab149060f783ae8f2f2f4405d8b0f0d46486c9178797231a049c5cc518d8a4e1af429b8bbd223f07ec2e04797822e1aec5d986b70fea20143cb812721ae2e62371c6e30f39230e169911a900f1ec42d840bba48202ec403923e917f07c42e048078256201a05dd24114f60e3491988c3117e02ec88f9181100f1aec5d98685100e2f4288fc6bd1b420e940d140bb847e36849298d9f223e366411382670176366c15982df2319447e11f92531b3e447c6cd826b02ca3372923c6bd01b603240e092470615494e1d1838c900f44143f98809100e43c4291c57f0b1a160c5d385230a862ef2920d24124a30d9c531524fa2da456c0cb8031003a45cc11b524d82ca068a925c0950d76064c35e8031003a042c9238236a49307bc1d85247855e) (q (ReplayFast.packedGroup 6 0x7f41029228a35b1aec38d87190fe2200c3888723025e462e0ed84f30b56167a8c4c39700aa0c9c1c683791c3137de0b485c09bcf00ec04e489781d600340d580dd01b6019413481ff22aa46bc16687ab1b6a1cdc44b4d4981d609ac15f9154912f094413dc5ef0ca901561cb81d7001a1af40d28e2504f6023435e81d7001a069403281ab04f64a0438688010dd21c4c3eb8735112e09a413587110fe21c6c08280db00aa061c0c285551a9237ac72e827903a64a526a4c0db254249747038de703a64ac46f9489781d606ac06e80db00ca455403d82bf058a0b34002803f1bd6094495085ef0caa391a13dc0eb001a06ac06d827b22aa0afc1628d9f2542367213dc00d01b609ac134889680ab03ac00681ab00ca1aec02a87d70e261c9c940813303b636ac27985ab2172167c6d484ff1b6501560eb80eb0dde09ec02a4897a4be367a13dc7350d7a075c00681a501ba033c35d804104f611cc2428e9684f700fc00280db1bfa225c135827a912f03ac0d580dd01b601948aa8251059a0dde2f786551d95015635e800d034a068c06d806500ea01ec03e826b04d201546fe827ba4ba395202ac05501ba033c35d90b908e611dc2428df701624432006c1ab01ba036c06786bb0d0e19ec8c081cb039a0704006889706ee09ec1a992991c3238a46dd92bd257238348c88291052600d423b8e21012235241ce92d71c224b4495087d71a361be404e4d49a57a4a640ec92630e4e4a5c3eb8d490df206648aec09d1a3509ee94992d922ba462c13d515d811e38fa13dc27b0deb4a4c71f427ba56a0ddc44b81cb0356019413d800322ba04b416391ac84f7070403a827b2312072c13d92dd25b20ddc44b81c10356019406186fd0e024b6c40087f10dea1c843888299026647fc6df52dd858e0af4725427ba5b2072c0d5806504f64ad496d80c3058e3a2296dc377112e07040d580650dfa1c0440087f10e421c440968133020247fc68a81991a814ad60e092ca84f74a4c0bf83a1038206ac032809b01ca1bd4149827b053a030c37e88010e424ad41069273046d1bd607292d906ee225c0e581ab01ba0354032809d250a1bdc37a84370fe2200c38886ff0266030c27984ff058e0b247418e8f0c0e10ca96cc1cd1d8d4b4e06e80db092a12647588ed1258f181c32a437786ee0734193800d1c524a4c721817f0742037406d80d5019e1aec12e80350c7e11dc7688d558c3a3af21bbc00d0382072c0d580dd01b6033c03286bb1aaa4a6470c8dbb21564af495c8e0d23220a441498035041e11dc6f18e2101220ddc40186f5013a346c9508e11073a0b04136913486ef1bfc39180c306ee076295cc00d2156225c0e58e19253205fc1d081ab01ba036c032808f058e030c38087f10f024ae4710861d1c5619542f791c10c02387a95ec03b007a346c0cc8d48a5730034855889701ba033c03286bb217211dc70f83b5078213fc20b843b1c3942ae35d90aa9aab35548c5c49f0c7e44b26aad293112e072c8c587810f061fc43eb87010e264ae47198d55059218fc74752b9a3161e043f88701252607040d58065257a36f407592b9012218fc06192c3859e391a95ed18b0f021fc438081c10356019404782c72596030a91dc39d05f5462e91d92b884cb037406d80d5019e1aec74290b908ee3a0c01a83b509fe462c13252b9a5260c9c0e081cb0356037406d80d5019e019435d825d006a11dc6e88e851c7603ac04782c701861bf4400872106f2076291dd293064e225c0bf83a101b60354032923b0c3a098c2f78605238238e288dc0db01aa446a91dc3272476225a893c32701b60354893523b81b6035403282630bde470431f86051d65471621d8418a31b17bc12f4897a30207346c881cb1af600346b8863f2319220e05882b68c7f037406d8818801b07040e681cb230206ac06e80db00ca225c0068d6b1af6364407582cb257218fc95e80c30e021fc4399888304d235bc9478d73040a09542f786552319220e06d80cf227209348e28d728c7f46040e5800d1af60b2c0e08d6b01d6225c343867b04820d4c03283b11aea09ac1ce8883247500360e08075001a18fc8c4c0eb23f236fa31fc00d112e46040e586870cf609041a9817f074207040e681ab01ba036c032918904d609a47258e5d1b7e37ac31f87d70e4e4b4496b92c4a313225c0d592c3059645528c1c0db019e44e412691c51b79455603291af0f561cdc1268011000a4552006c897039a06ac06d80cf00ca462496182cb230600348d787ab0e6e44e412691c51c8546be03286f10e2a46ba8c1d18925860b2c44b81c10356036c03280eb01ca34540cc92a11a8236f40809183227100368c492c30596225c0d580dd01b6019496387d70e061cd41268253001a17bc06186552593127c89652c7a3124b0c44b92c925a24b1a8d3d1a704a54b1e0e080dd01b64b1a964d189112e46040e586870cf609041a986bb12ad4b0e44b81cb038207340d5806522ba371c74680eb00f61ba437688010fe21c34392813323ff16140ed518982fe0e840e5826925a646248ff8df2a3134b0c06d80c925a60c3c0e082692596225c8c081cb0d0e19ec120835302fe0e840e681ab01ba0194964863f0fae4b5c96c91890d86497470352d98382073496c92d10cbe3b4296cc65f1bbd4b5e35d8375160d4626134817f0742) (ReplayFast.packedGroup 6 0x4b5424c849d23ed4b561ce800d1b460004949919b0356019489980c3112f09b43808df3112e1fc488d8d7b0e220c9c94052b5a26219828cfd19f1d66125475f52a99d1a07446bd51c58dfa030a8a1c39d06c627b244bc8971be544c631f8000912f398c19f911a83d34b741608e3280ab030c89986fd10021d4491d8e33052a37ca000ce2501b6225c0f481c300aa033c03280012262377407591c525a239741ce92c503fa08141488e42a263450c06e80db112e19542f781e9038600340d580cf00ca1aec8e291311b2e03ac8c191b3052200d40fe84770c8a02446d551b3a33636741028644a3071aec24b849b236544c60f481c31baa03ac04691c50002450c06e80db112e194432b81ab00ca4b44954918301860e7489882faa553037406d8655019e125c24d923f073a4b140fe820505221b5291fc6011ca547161359183912e4b4472c4001a286037406d88970caa17bc0f481c3039e015400081ab00ca48fc6e391ff1d1a023407592b70c8a09ac8c15143912e07a40e7914305960afc8c1d2d11c95450e44b81e9039e386416092d11c21225e0f481cf112e345668a82cd059e386268ace2b05963a3a44bcecb112e07a40e78055001a1aec68a8e291d1a36cc8a18e4306c6460c24c849d236b46d475e5183a286390c102800d1b6602340d580dd019e019435d80c30dfe1c0440187f10e8e1e04142861d1d7a42e423b8eb1076a0f042f98e9fa38a3a7a8a1c00d1b6602340d580dd01b6035406780650d760a4401a81fd041e11dc7038ebd04d200fc24c8645018617bc2f986fd1d62200437492b4a15717cc8e24d1583d2073c3618e88963317cc71249518c3a2eca44bc1e903864b2a37dc435085e112c28f4645a286093a0f4c0011b11015600081d11b1100060d580db00ca1a1c33d812b0002015444b92a906e20b2c19683530c8a2c644a892d501ca07a40e390ab2306345439992a10fe236f43b6922883d30cb41b8812b001a075437d8105065a0b2c06e80db019e01940f4836303d6094c12685ef03fa195414892d78d86391a0f5c1ab0d761cdc3d58715026a16142c686ed03d62d1296ac1ab065a0b2c3229154a45b1aec24c849d25a91bee1b8800d03aa39e472e83a90df62bf24a8c00100aa225c954832d02561a1c33d837106a6191458c82cb00ca0b9c076922d25ae42ac4a88ed0a1570cb43228b1906e2071c1d890aa92a3023416592d91c860d8c4a852d98356037406d80cf0d760a441468035052611dc89a84991d794b5e03282cb065a1914076922d259b1b0c76552c185260a32916c0dd01b6195432885ef0cae37ae960825296330b2c00680dd01b6033c58b922d0e5e20043a886c31b6a194432b92d11b3e03b417d4645801a36bc134826b065a0b2c0d580dd01b601940468b191b7e4b2c966820506c60e143b6876f0fe21f5c399864504aa09ec6ef4b1984d209ac19681c71d8e036c0f483631bd64b5c1d486ed0b06079458c52d79c624a3c6f741e98d7607a458352d181ba036c94e52c5857e037406d86550ca217bc32b824f258342d417d52b9838e074c6e34897912e4aa69548e88a56b10bc21b807e8fd720143f5866ea553000409580db23da375244bc39700aa00040068897162e42ac7635299841e0ae237dc08d0596036c067806506c6390c148828d254207f41498d33049a039401d809d0df61cda8a4c37512a142ae046832d059606ac06480db00ca071c94087130fae1cd43a5918304d609a46df92cd061608141b1829304fd378e3f8871125012c5e6d981c71b2d225e1b8812b001a15fc0f081d483d3160c0f48b0880ab0004095800d01ba036c06786bb0d0e19ec3428d9b1b7647b40e383531c3238a402a86370aaa388485c84771c3e149401a84ff052238341b18379160918de1bc92d680ab00046dd81c71c5242ac06d812b23da3864343867b06a600346cd808d0356037406780650d76015471586510cae18dc7068291051a00d414984771c42155437683051c2203b416091a28ddb1aec58b837d16c918de0008dbb038e38a406d812b23da38640068d9b0d7619ec34283630c6e2d942aa858d1c4245245b146378002078c6dd4055800236ec0e38e2901b604ac8f686c31c3100066f180551c4a074c075800d0356037406780650d76225c94c92b525721c9439387f10fae1b4c37687110e661c0c3ab800100f609ac12282431b3e397404681050186005c24b83b52551000607581ab00ca0004001812f0c6e09ac1228e5d018613fc24b92bfa3f6395231bc4f301d6037406d80d500ca020c21b86371bd6397416291c309fe17bc2198e528c6f001400080eb0356037406d8065057e0bec061824f0cae18dc3288ecaa57303ac96252b581d606ac9469296a533225c19392531ce1225e0e980eb001a06ac06e80db00ca352492f83a1112e367c6cc928f2582367294bc06504d200fc03d4de39bc6015492f800d1b5d497e0829262a4530d8c1c24de383ae04ac00681d5257e378c70c4755a4261d526f1d2291a3600346cd805501d606ac06d80cf00ca07648c4872706f60d8c3eb8e0d0eae0a4414692a1041e0a4c7088de304da0bd2914c00d1b36023402a80eb0356036c067806503b2462439383630fae383437c828d0526379a8c4c105011a46b40c24055872e0154193838d257e46228ffc0db019e)))) (q (q (ReplayFast.packedGroup 6 0x4149434897912e377a36ac6d50932391a895d18d2585355613f800d00024a4c8cd81ab00ca18e488d8d5503aa44ac76582c901861bf438088010fe21c84388915f1b2244b46ee515f80024a4c13f8639001a35548958ecb0592446c8cd81ab0d7615548c590b91ba2457c6c2518b84fe00340009293233606ac6e7915f1b0544ae1328001001a07548c2827f01ba036c9638e6a9aab000413f911b252618e4006919b0356019435d81cf0c860d8c16380c30dfe200c38c874722620614008828522563ac476890b91aa944ae13f85550d8635fa88dc0dd01b61aec71b92c91d624b4c3b64e37a58e3aa26bfc6bb2255190e35d8e831d1a42e42aa8e848c731b542aa8e4284ff00340009293233606ac0329131223609fc6da8d9d25560b24061427f84fe44c400092930d764b548c58d7f176618e40e98e331d1e4adc30e8e848c7335fc8dc911b226200340009293233606ac03286430c72030a6bfd2d5231646e413f81ab00ca35fc0e992b9231235ea6bfd1b9223644c400680012526466c0d580651d9635fc06182c91c6e4b660828d729aff35fc96ad1b904fe44c4206800125261aec33d868503ae07140e3863f1c663a3c95b8d7b0a4a13fc742861d0aaa324a8c5d1b904fe446c898800d00024a4c8cd81ab00ca462c31c80c325aa190e20686bb0cf61a1429286431d9518e68dc827f04ca00340009293233606ac37f88030e32061c08286391af5462e8dc827f223644c400680012526466c0d580650306462c0618e3725ab074c961ce3305923a3a71bc001252606ac06e80cf00ca1aec76582c91ae6390c27f8555256a38ec38984770fae0ed41e08783082e10ec71b518b84fe06ac35d86fd0e0220043f887210e2235fc2bf81d3257245fe954918b256935fe38087f10e221bf4400872123720994000800d035601940ea91851b8635fc896c1d922fe4a026bfd1b92236000406e80db01aa033c35d8d910aaa361423b912d078235fa8dcc27f223644c400680012526466c0d580650256073c9548e331d1e0b2406186ff10061e2c95b91b91d094ade00680012526466c88d81ab00ca09fc8988e8f1c660b2406180dd01b6035406786bb08ee44b41e08e808c870b246b98e4309fe190c649427fa23644c400680012526466c0d58065231a030c13f92aba23644c4000800d01ba036c06a80cf0d7647dc23b912d0782369a13fc001252638fc00680012526466c88d81ab00ca44c48c680c30dfe200c3a3871906c606140098011020a09fc14992ab087a3b0c6c481510206358295ac065025d4aae00680012526466c88d81ab00ca44c48c680c30e061f5c3b787010fe21e0413280c901b6035420c85ef245b098c1858327072e0e128fbc0012526003488cc3a1223236d28e7c61d08cd46c60068001252636740d5806503a235cc940918906e607628c6c2c7258544b638087f10f020ed401a80650876463420c5127864e097288dd1311d3f12747654de389e6372e082812e8c7f4ae474681c51bb918e68c28d7884cb000413286391c9618fc0044c278c3a0a140088184962f0b1c1b18013002a062c22f82848c7300341328d9f00024a4c71783630356019431f8e5f0c7236fc3618e5d03a246246ba4639838e1b0c72e4265800218fc13242ed80ca473a132c2ed001a0004949919b0356019400481e90c724ae46e38da31d1e38cc74681c3112e35ec06181050dfe099440185550e320d7c0c546398c720004949800903d20bb4006919b035601946f1889701862c5c3808d971b7a0ec43f8836316da1e0430e8c26912f126444b4b17838e0bb40008009252607a431c8de3001a466c0d5806501861bf438188010fae1d443b786c3162e390c1b18385064e446c6e58e069bc700340009293233606ac0328ddf1c8e4aac0e38ed1225a030c37e870310021f5c3a8876f070a449c6e5c26d052a0bd231cc065001a00041768009252607a41cc8638984f225c06e80cf00ca1aec361863d184e071c6e890b908ee373c1da83c1083210ec6e54c2781ba033c03286bb1d7a42e423b8eb1076a0f0474f48978d7648b424f849d038e46d23b6d0b91d7918e6949919b03564ae46e38da31d1a070c95b8d7b0186041437f88030e3209942aa818684cb06ac95b80c30e021fc43c086bb1d0a099485c83271d06119627f920485db000494980dd01b6033c35d81d7256a194400483b103d2309c1768639073a0bbc7478e331cc6119401a820d08ee0acc742861d125d1196000800d1b464a4c8cd81ab01b60354032825f04ba1814193833f1d0635ec24e84648c734ad400080dd01b6194400481d70762309c176929303d2003444b86391b6a391c8a182b3041a0004949800d255636d40d580db01aa019412e8e7d064e0cfc1c28d931bc61db231cc00d00024a4c8cd81ab00ca18e48b2497f8e42076244bc00d00024a4c8cd81ab00ca368c74786390186225c89a42ed81ba036c32882ed05d646c44bf8e8ea3630bac176895b05d60bb406e80db0ca20034000929312fe4aaa613c1d70002037406d92b50ca200241d89293001a1aec8fb91b1182a2dbc613827d1c8e367471986c303060df472181d124c635ca8d8d293073a0ba48d88e32a3ef000494980dd01b64ad4328800903d2075c1d8800d035601948fb919b23462dbc613864125563a3a8fbc39d1d1e) (ReplayFast.packedGroup 6 0x1c1c13d92ab23764a847068e2f1ae64ade1359155865a4552955cea924bf125475b470785820b2c708427b800247dc25581b7011a019406187010fe21e043998707255638e492f82dd04f54aae35d84ab0b5213cc0db808d23764a8470691d31ae54a8616e92878c02195292fc0651c3e38e4729809705ba0a4413581fd049d1c1e35d8001095616a427980651d6e0eec20e85ef0e0e19528fbc4ab253d474e082832d240946167148ed10d0619ec75891618c1242ae2f98bc881470b4495040559d8e015405192cd2156446e0048e88a157015405192cd1d033a24725d1851ce1190e01f807e84ff033418740a380aa392c96680a301da3a2416a8e588147015488d80a31c964b3476580990d76037c23b83c1076a0aec85c92c90372023403280c30e021fc43c0864305aa458413f85f32411190e02a8ecb00ca190c70c90ab1d01457e1238e249c97457c72591cf81d603b47448e59237345b46ea51619d963a0c70f91171ca5392e02a92c9011a06e4051915f1d960b2403280c30e021fc439986bb223642e475482c9000201947128e89040a17cc1ca832704a9373e1e080f509210bb66e7847681470154000915f01464a4c71982df072a0e440048327068a0e5c8b68d7324be36f2051c05522be3b2c88d8099259206e404686bb1c7e028c06f82bb05b60b4423b86431c32392c1e085f301da09ac1768e80814738fc02a8ecb223600048b080a31a2a0b0c16683911c220e8c70a40a38d760264148803508ea11e41468293259206e404680a2a36338948d6c5f31d5146760588490a2ff01947158eb31cbe3a8c1358041087601fa8b0c0ed01ca38fc72c92a11a5d457e02a92cca28700ec05040a380ca030c37e88010de6028c0588d2ea25b0d4c0aa834aa22f09ac366405580aa3b1a85ac64d0cae0a5c8994e4f84d60bec85a913884ff019424d91d304fd348e07680e51a4509fe03287810e66106421d8e1d1c9e0814135824e80ab015417082d70576037c06885550372023403286bb1d6e42e423b83c11c4a39647548e9704d603b424d8041087609fc06142ed88760bb236ac205030709ac322405580aa060c00086bd0d761b5489686510caa446c04c90b908e611dc01a802900420f04070849101e602a407a85bd0c16183c11d91172286456621d8e96a287160c5bd513180020e541938e550c060af48ac8e20a25b15542528eb680ab0dc400086bd0d761b5413c82c72236026485c84a508e611dc3288655006a00a401083c10cae038424880e300a934ae69582b50532450a02ac0f3015203d4301860b04763aa40dc808d00ca126c7008e251baa39641348054a237155475b418383063b1a6e7c02901c1060e6e78e8f0306026435d84a508e61af423b83c10922008401480351cd6373c00086510caa038405480f50c1608ec71f8e011d12351472c51178c8637ec7298d45852a44920c1cdcf0aaa35140c180011afe3a14171839507220c9c1cb92631ba245847364d459d8e373c6a28e8f85c63a226a2c5551d1e026435d84a508e61af423b83c1092201bc00080e101ea3a246a291169d1f3a141718d451cd939ae04b82dd052200d435d84a508ed373e1b186d48e0f0b7471f46d58aaa1aec75b8099094a11dc01a8e3f05ba0a4213fc701242601fa132c4f3025d004676884ff1b2500068988001038e0714744800d9d961b0c7634001a596000400680dd01b61aec13f80111b5242e496391f6802309fc00680012526466c0d580dd01b601940088265038607140e3917f2236030c37f88030e32061c38392d884cb004413f800d00024a4c8cd81ab01ba036c03286bb04ca074c0e8917f2262373c85c86d50e0e1c6440186ff018646248f98363176644b43208dde8e0f061c0c4810506c635ea36ac0db01ba000413f81d322fe0034949919b0356019436a915f0185099600092930e0e44c406d80dd04fe45fc76582c904ca46147184707a2620004132827f223600440069293233606ac03280c30e0e46140e78ecb001a0004949919b0356019406186ff10061e2c00886bb1d1e39ac85c919d002604148e78d84a33b39ac74786bb217200340009293233606ac03280c30e021fc438886ff10061e2c37e88010dd200446bc92b509e646748e78e6ca33b037406a8065076a001c216843700f939ae13f8e6a9d1f00049498e308e0f1bfc401878b0e32466c0d586bb0312061c0098e3f06c63a0c74790b9239e3a1231cc7070185004613f800d00024a4c8cd81ab01ba036c03286bb0022070c0e281c70c8645fc31c911b06c6030c37f88030e3244c444b90b9231735fc08281849aff36442aa8d849aab3b442aa8d7e912f3acc3618eb0802309fc00081ab01ba036c35d8d5503a607448bf80112316373c85c92c723e60d8c8c4912d112d46266c984991b0944b603291889b9f07440e9827f001a0004949919b035601946e78d83225a04148d6518ba52638e496386d4a2ff45fc16382c91d064b1c747517fa52638cc71c92c7231900466aa81d103a609fc00680012526466c0d580dd01b6019435d80c30dfe200c38c8747225a42e4963915f22fe06140088105050a46746c9517f9aaa457c38087f10e221bf4400872103a615fc0d586bb03060d8c8bf8dc6a2bf1c043f887110dfa200439081d300024a4c71991b11b7944b66c18e391d06)) (q (ReplayFast.packedGroup 6 0xc9c32b85ef0c0248fc70f826b1bd5106e4e0822f1d02106c95c911a88373a044e08055011a019420d8ecb093a2c645bf87810fe21c0406181810cf6103434186091c4a19842f98e9a88373a0435d89c123721e1c24a841b08763adc04c847707823a5a20dc9c11d02015435d80010b5213cc1178e8f2372000403286510caa195c2f78e891c4a3964965839104d6106c1cb875aa373389415f8e588f0f3a0402a86bb000227042d484f3045e019474482e30722194432a83970cae17bc9658e251cb21074135875b8f0e0bec3b9875a9d0308bc74091b89b8f05fc0d6892d1b8e4b661a28394a4bf03d48b051b9938208bc02a808d00ca4a7c765849d24be2c643c087f10e02030c0d692d52372371a96ad16d1d112c6658c92cb876a0eec75b92c78d764b0e04c8476a4bf0b347124b19893a1aec00085a909e6019458c841c938301544e08dfa9387270c31e89c4938308bc02a84ab1d96129c341867b1d12497c72c86610012389430485f304d6270431789c2a4bf000406f822f1d12474e1c883a31ce13a6e8ed8bca96ff0b0c1668e10845f0154000822f01c603b40728e5922b20d8c697809316fe37ec8b091fb1d3545fe196915d8c3a2c3a74dcdfb06e215fc343867b1d6e45346f18e2506a60cb494f8b0f0c3a3b2a6fdc4a71d512dfe02a822f01d60394697809301da39648ac836301c6000403a86bb0d0619ec2068dfb0b4a458494f915d1d9618242398dd51c4a12142db85f31d36115c5bf516180e20b4c0704dfb80aa128c6fd515da53e0dde75b8ecb0c3a0dda8accd2f014638fa6fdc22f01ca03b407580b900aa019435e86730d761a1413d8eb71cb2375469783bb014638fc1b1861d0bea200c3bf8dfb082e13cc2cf85b717a23b0c27c852d1b122e640a584ea9bf701e44b545f58e321d1c2fa4377881a1a0c33d91611c4908be1bb91fb1bf601541bb84a3045e127476592b9220f026435d84a308ee0f041da929f220d3a6e21e843b1d35441e04680651c4a396474b820504d6010421d807f0dd220043658017020604146b08d89029e39c26fdc6bb00aa00041bb84a30b5213cc04c847707820ed411782c7036e023403280c30e021fc43c08dfb23f5387604c86bb08ee0f04014847305a6038407a90a69bf701948ac841686ef0ddc75b439985c24b1a1bbc055045e0ddc92f849306c6126422e8dfb1d960b841cc4dfb8d76000424985a506e21a1c33d8dfb253e467c68c8e2b23760cb41a98b0e9bf70dc400086870cf63aa48dd83532436485c5b64dcb873a2db21ccc6550c023aa21bbc22f058e06dc02a808d0002019435d80c30dfe1c0440187f10e321d1c38883771b9617d475291bb094e0e646c24dcb86ee08bc163808d036e019406187010fe21c4402a8b171b964ae46fd4dcb8d76000458b85a909e601946e58d189bf71aec02a8001162e16a4279822f058e02340db806501861c043f887110afe190c613cc271bc745346c44d2980ca17bc322826b247d346675991bb1b25309e0db808d23a52c5e25384ab1d650dde1bb822f058e02340db806501861bfc40187470e323adc2fac363058e06dc0468c2686ef01541bb85f51d7e1cae25592b88beb34641708eca86ef1cac11782c7011a06dc03280c30e021fc439986ff10061d1c1b180550afe0ddc7108e55040a09ac14291c30b9618842fa87cd8f9a201440586c486ef08bc163808d036e019406187010fe21e0437f88030e8e1c6437e88010ea209e41b8805500021aec58b827b06ee16a42d282e509e6105c20e843d0bde193432b8e251cb23b0c13585b72476375268cc22f058e02340db806501861c043f887810dfe200c3a3871900aa2c5c1bb472b80aa1cac8fb8ebe8e5708bc163808d036e019406187010fe21e0437f88030e8e1c6402a8b1706ee0b5c76543778002019435d827b0b5213cc1bb841c84f712ac765422f836e0154046822f04f638fc7358e9f23f509ee35d8001094616a4279809908ee0f041da803521720dc40328e3f24a239ac1488d1505a2030c37e870110021fc4374878122fe3aa40328417083a10ec2f98e1c845f09ec11784991d6d08be37a827b059e06dc02a8e3f1a3234a402a81b7059e023403280c30e021fc4388822f0c87000403286bb1c3e46ec2538d710733378c2d4422f812e0b3c03280c30e021fc438886fd10021d441b880010d7608bc06b80df0b5213cc75491bb0a0e1cac1358643051e0a4c1cc82f48c871c043f887330dfa20043748065006a07f4107824f049a17bc19691071ade10dc321472b80ca491c0998d74845f025c00086bd0d760a341488293004e07f410782b9045e129c2d485a501c2141c07985c0845f1bf440087510e560b3c7298dfb04d600fc117836b05e934a6167808d036e019406187010fe21ccc37e88010dd210346948e2123d63954135824f000a01ea694c08d1c4a0eec04b806501861c043f8878100021aec2f9841d09e616a406f82911cb207f40c14d19812e023403280c300aa0004168928f01460a341488293004e07f468c8d291bcf1af435d84a70b521694070850701f61702694c6fd10021bcc0468dfb1a5200fc04e4d19811a019406186fd10021bcc68c803f22ba01942f982690c89346637e88010de602346f38d1884f7015476584ab04f64ae6170881884f7000425581b723ee) (q (ReplayFast.packedGroup 6 0x3ac0728dd51a5e065c6d7441b80aa12ac05f84a9092603640698781058e023c00080650d76030c38087f10e22106c4d68daf1d3646040c9845f1b1126b602a800100ca1aec6d491810326360c01880ff025a0c9c6c6445f81fe3a3a20dc781011e0b1c02a84ab017e124c03280c30dfe200c36784a9094a034c22f841b1d6d117e04780550742000403286bb1b52387c7528193040a117c07f810b002e00f46ad47818dea1e02455c0f501f606a244bc78d0dd11e0694f878105ae015406984a5095612a444b8765103602fc165841a8f0303948ac441b8122124c16b805500ca030c38087f10f0236bc74d841b230247046c4476580aa000435d8da90eca38e244bc05500021aec6cd87651c19206e02a80010d7636ac71d8765a37e064a05fc1bb037e36448c08db280ab02fc0768e5900aa02fc075889688cb386476586bb0d0619ec3048e830be632da02ac00100aa02fc07680e508ca1aec341867b1cb23a24765915906c61b0c5d98ec70c3a18f475b8bb12172128c6e3860888cb02fc07280ed01c6015400086bb1cb23a24697915905ae0d8c04988ab01c212ac2548e9b12c602fc0758dd500aa1af435d807916f21d945d6854d0b7102fe05f8c26845f019472741b99caa125c72e40bf845e06e44d68465092602fc02a808d0d76396495c8e2504d6206c4b1827d135d11962328e58935b26b46134e9f873a2d924d6c9ad0372124c02a80010d761a1c33d8e8925720d8c7128e9f1d5242e475b84971bc645341968353160d3a7e0dc84932572125424d8eb7220e3b1a376c6370dd926b64d68c269d030e743764e4b8d7646d2613c1b90d763b2c24e84991d5242e475b49ad837238fc382c4931cd64a8495541b9845e01548e98c2703723b2c0048b7f0e0a46e403280750d761a0c33d8963135e18f413e861d0c5e26b48ef872fa1721822382cc2723a6119671f82db1d0106e661391d300020b8c1ca8e9f057a06e4193808d1c4a0d1495c8d891c963a6c08281b508c906e68e98e9f057a000461382e3072a0c9c1c88397011a019413591390e6e1cbc3d588010e0a1d4406182fb0372195c74d86509d3f309c17191d31d0300041ca832707220e5c0328e3f012e49448a082911c4a0a4c0fe826b057e45e2613d1a7011a01948e9822f184e4a4c0f480c30dfe200c38c86f51d1201540468e80984f469c8e9808d00ca309c68a80c30dfa1bfc40088030dd21c6488d8e9f1d12015435d8363176647ec965920d1c554b2e8d3808d00aa0d8c0c5800300ca09ac03d4e9f9d1238948d3808d00ca309c68a91d3045e01541358e3f0cc23b2c90885ef0c6a3a7a908c09701861bf440087510eda191419381fd0c6e0a3c14982f4a237309c1178055223547ce14782932265446e33d8683081a182435d8e250cc23b2c2f9911b1971469e0db8e88984f469c8e980550d7638946138e88a34f474c7128e3f1d120b2c04b82dd05220a340db81fd0526469a8e9c22f1cb1473e1b1832d160d309e1358c26a37309ac90451a7811a019406187010fe21ccc02a826b226a09341938636a23718bc65b4ec39cba13fc6ba4e9f8d7632ec31e8cb896ff2dfc7654e37a16e0b147084e1d8bde4842613c36312c508be000822f05a6309c2498e1d1c6e4b2476584991b8d387624984950936371e35d8ec71d6e38742d24c27845e0b4c0008c27036e4b546e34dfb9bf6392c74f8e890d86254274fcecb1c9712a47544c27845e392c6134e9b89563b1a613c22f25260154032808d1d12309c71f49518d763ac47218ed121720d8c4a88ebc9d2f32c42c28c92975b1aec5d68585173d3a3e27f812e984f0d8c16380c30dfe200c38c8188963306dc0dc8e8c845f08bc16a800123a5225e00082d507220e8c8b68dc28edb469c0614643858a44e2117ce8900aa000435d86870cf608bc2498643253e3a7c75490b923760d4c8c48ecb1c4a0cb43208b4a8c871aec32192c91da2127424c876d112d190e249929e845f06dc0468065045e3a3c94f8d1501861c043f887810e223b2c58c8643045e3a3c0db808d00ca000494f8d1501861c043f887811d962c6435d85a909e615fc6134e8f80aa1aec341867b01a6037c25384ab094609ec6fd8e251d6e18242f98cb7176218741ba862f1c7e304c65c8305051908be117929f001908be117800c9d030d8c0c4422f81be06dc02a808d0002019425284a91d6e3b1c7128ea907760b2c06186ff0e02200c3f887190f02106c8e08419083a362421e84f3045e3b0a3c5c77f10061e2a6f5c09705a20382692c09908e5270604b828d10330c1c07046cd9a4a028c719441b8bde45ba117c0d90d0e19ec117814902ba0d2a117c1b7011a03fc0c34055845e473c4e086cd00aa3a3c16f88190011015620d86bb00aa00044e085a50b5208bc96a86bd1d52141c2e046cd883601542bf8e971bd63a0404680010d76389472c8ea91bc609ac85c81b51d6e126436692251c7d3a066f586bb00aa00044e08e809bd73a5c315841b045e1aec7418deb217247ca74bc41b13823b2c94f8e8f1c4a396415f875a9d1f08bc7444deb9a2a37aa740c5a50b521af4343867b05aa45b41c883950b820e8c285834e9bd7106c02a86bb000227042d484f3045e02340328e83237635ec08281b50f0f030c8d4812e8eb7000403282e307220e543288655072e) (ReplayFast.packedGroup 6 0xdfe72a8e2f0c3a397a0c1c40d00aa45648c08183017e446c40d4183865206e468a91590d760254000819301fe00c433d91810f721034342832f0e6a06e468a832922b202548c087b90d7600040c9803101fe0cbc206919f00ca1bec06187010fe21c443c281b9065234548ac91810df61aec04a8001032603fc3dc840d233e060c1bf919105261b5237dc6850cf6103429286830c12024475f8d851d7a47ac27f89088dab09ac206867b0d06182403291a7226a44cc2f991db06e61db21bfce55248e35d476180912409060e8ac809523021ee435d8001032600c407f832f081a467c03287791c9e0f8472a808f040a47ac0c1432f81be0a446e341b986fe4ae436a8001037206ec0df8de283730ca41bf86d51a3e02548c080010d76064c08580ff00ca06e42d484f30df635c4097870d10021ba419746fb86fe1aec00081b90b52169419486d51a3e02548c087b9032600946a782dd0066007401887070d7a1bec3268e5904d634a4283842f0b8218440cb81f7056a08ec8f8891d06ea246a37dc37f0d76000419486d51a3e02548c087b90326042c6a782dd0e0e01942f786fb04d634e48e187370f561bc41974d23865a04d2197c329065d1bee194923e83730ca41bf86d51a3e02548c080010d76064c01280330372387c30086fa83730ca41bf86d51a3e02548c080010f721aec0c980251a9e0b7407f80330e0e06e41358d391a521bec69191551b0934a68aa8d828df719ec34286fa9a47081404780650bde34a48e184970e6e36443d5832d235d06e61948e551ca6491c6ba81b90122481469184f30869353e38386550c0248fc70f881b256e360a69cd1551ae5348e71781b9040a34a268fc70700aa000435d8d9f1b5636a46cd80ed04d6347c2d485151ace06ec8aa4d1f80aa36a49508d9d040a02446cf826b01da019405f8db3230634a485a46d586fe4ae41bf840d22b2460440d83290f721a1c33d870706a61b5416e87791caa255671092b71b09206e02a80010d7619ec34281bb036202fc6b585a90b4a16dc29047b981d603b48de8d228ef30eec24a80910e0e1aec04a8001032603fc8c0806501861bf437f87011002200c3f886e90d9e1c4439987650ef21e166b89201025d1de635d80950002064c08580ff230201941028017007a353c69c826b065a44e23b2c6bb012a00040c9810b1c5e35348f78e0c8dab1aec04a8001032600940189181081a19ec342865501c20a442f780e30daa1cd62d491b90b491b56383840d00aa19ec34280bf0a4a1b5472a8e211b0a3af413584ff065a255236ac0650122125471f8e250daa39621bfc0df01a61aec0009159032600c406c837f08e7180c12f41e9a5ba07a4717437f81be034c35d8001065245640c980310522042c07f918100aa12ac05f845f09260194383881b011e030c37e88010dd20cbe22f8e251ac247bc72c43299d120dfc00086bd0d764534194929305a622ac88c809908e611dc6e791608653453402a80010d760ca41978099217211dc6d4803303250cbe194837f1a2a453402a83a10002019435d832f012a46040c988ab004a00cc07f810b05a21d942d484f30efa1e1430e8e211d4a36146ae82050a0e0cb401e8ebb02621c3438988010fae1c2439a811f04aa13542f787791d251e168c08e3b1ae606ec1f1477d8d7600042d480651b2635947238e2b1d6606ec196803d040a141c6ad8ecf0e1a1c4c40087d70e121cd408f825509aa17bc7518779889210ba3b2c2d100aa02fc1f083e30d86392a1f1c6bb012a00040c980ff230201541d080650122126430e8e0d1ae60cb409687130fae1c0c06180eb01ca36f40cb8d1e87c3015405f86bb012a00040c980ff230201947238ed11ab6023c96487130fae1c0c3b280c2865f01540008da91b6a4464039809705a2379c3618db286530dfc68a914d00aa000403286bb220e16a427991a908b20264239847708f200d401983b50782442c6d38db51b36479c020843b093a10743be877f0f0a200440187ab0ef21b3c39b83e307c249ac02a83a10b8e01948cd8d9d040a470c911801704d20cbc19484b70f7146a68a686bb0002441c2d484f30b4a10341bf8d150cf61a148d491812373150c29051b58c3a38fa8d4c40d233e01540328db51b3636ac88c85f307764a3c20e8d990f0a07fc13487ab0e6e093a8d3c6bb012a00040c980ff2302015405f8d93002238ac19692050ecb03ac072876491571af435d88aaa233015488c51799ae6498c6de515980aa36ba8a6d1072237037c06980550742000435d827b094636bc75b81930c3a00c41488e3ea20f0dfc0064e4fa5ae390a6e3c49300aa0e84032881b011e030c38087f10e22356c30e8e21135a36126adc0651b2626b4715481b8926037c0698065103638346b98091065a030c8d4921e9a6b06ec6c98d85184f18746b949ad865a04b23b2cddf032e34d220dce470be638321bfce8905ae4a7420d845f00aa000435d867b0d0a034c24984a5095612a405f87651b5e3a6c75b9181032602446c4852501fe13fc5cf837f184d1d9602a84ab017e12a424980d901a6117c16b800100ca1aec3b28da9011e0b1c8c081930186360c07f87010fe21c4409689ad065a387a613c37d24092ec61658e0c8837106c74448ab812a064c012810b0f0322ac070441b88be106c94f445f80aa))))) (q (q (q (ReplayFast.packedGroup 6 0x13e40b68ecc88bf1a1433d85250d7a16f423b845f1d6d11de35d8b07175a38a41968d9088bf155474d43e38d0e19ec1a980010d7633a466d8cf70b46473a132c2d70d0e19ec1a980010d7a1aec6758e331c7638346b9806d01f20cb413284a901c2024c448888b091a116c44342659ae61aec33d868523ee38e42928e4309fe155459d40119c7e00441328dae87431af48eb432f86c63b2c30e86c3230909968ec8264865312b42068eb71d8e15546fd426580021aec341867b19d233dc6808d0f06c618745d985a3237618248558cfe802300440a9822e8023004494f425382b6146a117c0011a09060e0c182c7058a38620c1cbb11c65004671f8011030506e62aa8e788307033402ac2d72545004635e84ab0b7a12a400083af24b2000400881591a1900460008011000219ec342836302ba056428d85a3175900460ac8cf680030004008818300aa0b7c1c88395072e0c9c1a2822f037245b44968253094622aa0dcc22f00aa06e4008422f8022015400082df072a0cec1c89293045e09941d9819722e60ca4892924f23e10ca602a801104ca0024000822f012a0b7c0388391072a0cec1d981f301c212ac1a281831aea06f472e4265845e004402a800105be0e541a2832707220e5c949916d11560ca413d8252845f004402a800105be0e541a2929303064684395911880ab004400086bb00aa02648ac9181032600cc23b80df09460e441ca91ed072e0c9c12940558022000435d9159012a064c01891950d76456404a800103260074018918104ca004402a83a1045e3b2c1bf8329032e45cc892823723e10ca60c1805507421b6430e8744845f004411f8001230209940c180b7017a1af41718391072a47b41cb83270db206a489b82530956194432b822f1c49094e35d80950002064c07f91810306094c93181bd1bb9094e6b581b31b21060e008832f08be060c12981b983720022129c011065e117c0c1800105be0e541a2832707220e5c94980990d7645b4194819304a622ac07f84a522f20b2476543298002004422f83e303070cbc04c80010d7609940c18193006611dc06f8493094a2dfc1944183865e099435d90b90022015403286830cf6366c6d48d9f04d60afc0c18ecb0c1212742f991b310624892197c011065e000416f839506760e448c99159000200441ca807522da4992129c6bb012a00040c980ff0062004416f8395068a0c9c1c88397252601c4032916d115645e40668493011e459c06182531ad50f8e16f8395067601546d0432f80221a1c33d832f07c646043dc870da4ea4acc1d1834e87c703b4075801100aa495c6cb432f8022000435d86870cf60cbc15d8391072a0e5c19383e3012a46040c991ed069e00c407f83a3052238dc8bc43e38022000415d839100aa366c15f922b1b3d0cbe00880010d76456404a819300624654197805507420f8c3208eca87c70cbc24986bb22b20254000819301fe00448c0826505c619541c8839523da0e5c19391790eb612548988d84865f4564008832905b60cbc04780911c750cbe02a83a104ca00448ac832905b60b8c1bf8ecb00ca030c37e88010dd21d9430e91171c410ca635d80950002064c07f8031230200440328391072a47b41488397064e45e404780c30dfa1c0440087f10e421c440ec812d1ad50996008805500021a1c33d82d507220e541d19239069d094e03287010fe21c44893812c8023004474441b9894a4ae2008c01103061aec04c800122b2064c0198477094600320c1c055000212949638033221636ba008c055074206e40c192932232460469a8eb70372060c94991190d7602540008193021603fc019803106521ee48c0918d00220194048825307c2030a129c05507424a4c37d807100ca1bf438088010fe21ba438882530c3a38e46a6921f007a0c9c03e812f086e13cc12e80df0859094e38087f10e221bf440086e900e201946b28eb3007a01f4097843709e618142184183802206e4194805500021aec68a81832302094c0dd81b1017e360c6b584a7240d094e19481b9002234540c187b92302094c4aa92be84a706e468a83290022060c04a91810f721aec0008193006203fc19786870cf60d4c132825307c312647654253a3220a4c04886bb012a00040c980ff0f72460403280c30dfa1c0440087f10de61ba43888d5b07c2094c95e809d1a3601ec1568a5084a7024403280c30e021fc439986fd10021d44379829300aa0e8413582f7226a18b431b864504a6116c00281ff065a02846b782ad1a250f860328d75135a3842132c6bb012a00040c9810b01fe00cc012918107c61df41f0418380aa00046da91191b3e36ac6d48d9b012212640c181bb017e46ec6b3418384d603b404b80550742019406186fd0e0220043f886e90e66060c6b3832d0eda093431681fd23e5060e13580ed00aa060c08491ef1a79060e039809700aa019494b807b1b3200e4020820f006e0efc6d3401183720ca402a83a103064a4c88c91810f7234d488c918d081a467c0088eb70d760254000819301fe46048c680550742019404886fb01861c043f88711223609942d446d5873a0762008d1190d760254000819301fe4604206919f00aa0e8403286d50122030c38087f10e221bec386861d002204ba386c0651d1e390a37dcc271b251b560328e3b1b0a3af404784ff0f0d) (ReplayFast.packedGroup 6 0xb741468291041e0ae40fe802705261c1c0db808d00021c1431f84ab01c203c41f18cee8c7f1c1c0db808d1cb20f8c07880e10952471c712808d036e1c1c36687010fe21ccc1d886870cf618fc1a986ed0aaa1c6c7038267049918fe04681b70e0e1b3438087f10e661bf440087510c7e17bc32786570eca15540ac877c8ecb377470380ef04ce48ea31fc24f04ce05646f743e3800233a467091f9243201a41ce9134865f06dc00886870cf61d9406d80dd0caa17bc1978e211c760f8c0e181c706a6361431f8ebc87c7000468080dd01b6194432a80c901aa0ec46e8895512110cbe3b280dd01b6194432a80c901aa0cbc0e181c70f0a22444aa83e29123032406a800112aa33aa3c2c01111221e141f1432f8eca037406d86510caa032406a80110d0e19ec1d889ad03a20d4c1978e3f06c625540008ce919de338466d839d065a2bf2197c6870cf61d9406a80c901ba036c32a8651135a074419749ad80220ec440d841b12ab01343b6c60f01111d9600880010eda34043b2895182d639b23b2ce3b06c6395435e86bb076237441ce8765125b1aec5b286bd1d7a16342c18b63246a2d9a484ce3b1a563952455c16b07591dfe0008cef0efe3972448ce430aaa1df400091f491170acc05948878d0e19ec72e88318aaa1df441886ec90ff3a043be883182b20d4a40dc0010d7633ac6778ce10b460d8c74f476d845e1db440d816b1c29206e3b68e0d06c6004470886bd0d760ec46dd839d16ca15543b28e288edb08bc3b6816b1ce11ee63bf8ec68f0b1aec15a8e3f06c61e1472c8ec7053215544fb47859a661dfe2aa816b0efb1a1c33d834b075a1bb23b6c011045e1c1c35e86bb0db21d9625587358b4a16a438cc5430b811b6603481b7011a38fc1b186cd0dfe200c38c91d923160622366ce591baa3b1c07792ba88371af40d2432f86a6106a008cdaf00223a22022ccf702d6398a008ceb700221af439a81c706520044343867b0db20d4c366832f00891d6e30e92ac8e6f01a4958432f865e032406a841b009a117a39ac6870cf61b641a986cd008a103400880db019e075439a82910ef2094a39ace4f06c61cd435d8b0f160e18746aa46d98022074400686cda5a2004231fc32d020a0b2c03486bb06c6081458382550b1a1b6439b44658a9a170220dc6bd091a38fc1b1876503071aec5878b0708b62c02022c08d002206ac06e91c7253e467c68a81831d0a38647658e8323fe0eec2f9841b1af60414232861d1c661b349478df3008a005c36788030dfe1dfc06191c101ce18fa232c0dd253e000467b86bd08ca15547468e63038e493220dc0dd253e3b2c35e812b03864aa42aa84650c3a38cc194c0a30349060e75b801101ba4a7c33d86830c121a1c0c183530652028c765841b1c4a0cb43b683631ae5106e20d847786c64572197c00119d60d8c23b43298cf61a0c3048ecb1c4a1af4246875b235a0cba0c1c01101ba4a7c343867b03860744129815906960ebc37685551d8d00460008011012e0b44148832919ba1de40088329030636d46cd8dab1b46028c35e86870d0619ec3048da90be61df41a98d67065a1234197477d8652000466e81591b410ca67448011012e0b441488329045e1de607c8027003e117e22680888653060c00886870d0619ec304832906a61de47108d851d7e47ac196845e8ef31af4051848d0cf61a0c3048ecb0eca46c4197c6bb16922d6422d8b2c865308bc0ac8e7084a7000468786c31a19060e6d7801104a612a40c18e8884a7025c1688291004e270432841838022025c168829123ee08bc0c18eb70d0a47dc33d85250d0e0d4c94f80cd012e0b441488027003e362476385550112094c132c32d1c49094e35d8b3b09fe13dc2c28ead0a9a2d120c1c031004e1a1c33d868502b20d2c12981488303477405040118d0619ec00881831b5e06dc0da8b191d0a38647198ecb1af646ec30e86091d0611942f981811791060e0c18da323ee02fa0c1d1f7163100468cd801104ca36bc71f832f1d121a1c33d835303061aec1b183291c42361475f8069040a04141968b0f0d8618f475e8255094e16a439b84f30db31eac38a813486530d8c20686870cf60d4c35d86d906521de45d986fb0c3a0cb47154779881a1b6435d871b0b4a16a427985070ef238ac6b885f500ce0414401870f025d1de61b186bd065a1bec6bc921b16da0ea42e04329894e0ca239ac71b12a21bb436183a91cf91c6e2aa8d7f065a38a236cc3630d7621fc5838b0f0aaa1bec30e81051da22c5c2d484f3026a1c443f8871b03090cbe71f82651b5e19ec00880010d0a0cbc67b8e851d96187423285551d1a398c0b8816b0a42496a197c67b04ca1a0c3048e3f1b5e1a1c008835306c60cbc7108d851d7e47ac1968b0c865f38fc1328daf0d0e19ec0088353065e1b6435d867b0d0a1cd23b6c32d1b06364c37d90aa8db30d8c35d86d917662c1c30e875b1c551b661b184770db21d96712875b865a362236cc0cd01b21af4587845b16021234245804d214111de0008ce919b645fc687441b8d0619ec71c86090836117e1ae8b0c84cb36bc16b801104ca117c254928688bf1a1c33d835323ee0f8c74486850cf647dc292929f06c6117c23b8d7f0db238847528ebd065a13fc58244778dda07ec23b46d98d0a19ec2928d7f0aaa38a4758832d160a)) (q (ReplayFast.packedGroup 6 0x604051848d0352148c0b286ed1cda155622d8d7904ca060a008c0910021060616b800d23021a1c33d8353045e03e40c083af25450dfe22d818284cb0cb470a418383062c520c0c2d7045e03e49518eb7045e03e416b8e3f02fe02ec30f818104ca197c186426581f201b4026808905ae05fc05d9181060a193c30680b11b12155422d82650d762d344ab8a5d06fe2d1a2aac26514b2254c5988b2b06ff1a5c13dc22b212d060635e822f02ca06a2008c5550dda02e422e845b1af206ec0088003030234ba05cc06700d235c2008c0c30e021fc43888265025900366d780111cc600441bf800c802302e400680110d0e19ec117863702d6054c1a6863f04f639f231fc2e100e21a1c33d834d0c06098a31bc00d045e18dc4554473841a0b8403884728c6f0034343867b0c6e02e4117815302d60d3473e863f04f709ec736463f83de003231bc477002117d601a840888ef0b4c301916e817300440068001252633ac0b58e30801b3a2400683b100224a4c03880010172340472a8dd11c7624241ce8363009a03c45b6892d0e563afc317863d16de1db45b542e5841a08f2141c139022902e6008800d076202e4949828323aa0b9403885f50112113423b45f58d7a1aec06480cd0e6911de94983b11c7e0b9403886bd0d7619ec342808908ee17042cf852102b2050413d8e7c88ef1aec2a685450b3d0b9671f92cd06c639746ee839d05c90a0e00882e1001a0ec405c929300e21af495c80d3019a106c02686030112097c229820d0916222a05cd293000233bc40d872b0c6d00367448eb70c7e0034008822f05061bd405c80f9252644ac16980710d7a1aec33d868508ee195c765861d0bea200c3b587d30db2191c13d85ef04be007c04484550b82167c0a087790a410a0e00892932336003431f822f01f206dc89580710dea0d8c23b82830dfe129c22f844d0c0a008421746ffa33e030c03588bd0c3a3aca141c36301f20b4c03886ff0e06200c3eb87470ede1b641858293050649fc0fe820104be1db4028861d1c151b661b180f9036e0b4c0388397060a48a491683270eda007c6c6447781f20b4c94980710d7a1aec33d8685061e0c341d78477056e0134044835502b205c413185c10b3e190621385208c7f003400882d309564a722aacdd501ce34ba006ce891d6e003400882d3045e03e49518399075e1af42de92930cf61a147638e3f06c615545d681710a350e66254839888ef01c41aa88c287c7025c84c4011802236ba1bfc00102d633da008c0111d110dde16e8654865f01b40288088802339c4129801083070dd40c1427b86c61d6a129c16b045d07ae2538608802307ac0088707036e0234343867b076209ec06780db04a6388472a8ebf1ba201a41ce80ef0db23af40e883531b0a48bc1968afd06c619043178e3b2582468a129c27b01b6033c00883b103d61a1c33d825303a20d4c197828d06ee0ab41bf8dbb1b7e35ac6dc832d04ce452431f437f85261a1c33d83530dda1c1c0db808d06fe0e74077922f08ba0f8c3828d7100ce11da382d22f00d211de31791a287c738ac705806904ce44d21bfc6870cf60d4c7089247073618fa197c6870cf60d4c1d88707065e0dfc6dd8dbd1bbe35ac196847686ff1bb40db808d073a03bc917845d0df6019c06187030fae1dbc1bf861d1c1a0cb431f437f836e38ac723832d24510cbe1bf92952559094e00883b10002094c4438cee85cb1aec5b28b6d0aaa1874768427b802207ac38381b7011a1aec13d8e211caa3afc6e88069073a03bc17286d91d7a106c1f185a5065e1c9c3eb8703244e030a1f1c49307c51b666e881b7011a4b248b242e59caa37441ce8ebf076238ec1b18b6d0c5e19845b7427b802207ac1728e5904a6106c13d8dd48c7f0d7457e427b8e0e3894077839d036e023435d806904f6126406186fd10021c841f1832f0b490f8e034809701be0a3414982ad226a099c700427b80d203bc1ce81b7011a1aec13d85a50b5213cc19787250e4e1fc43eb87110e06030c24a8d19020a348a197c5ab03bd094e00883b103d6106c129863f07c60cbc714463f87621a1c33d88311bb90f8e078804d07620f8c1d8832f073a18fc366c06d08bd18fe341867b0c123ac42f9835d16d50f8e343867b1da2155443f4377812e45c4146432f8d0e19ec41842e580220ec40f582e5065e0f8c31b806d0836024c07880e1094e38fc1b183771d5118de0008d0f19d6338430e83631b950f8e00881eb0762206c38386d9259a38a2197c7070d0e19ec1bf8e111c5e4a5472f88bd16da1b0c1bc85f52436397440183530e6246ec9118e5283d700041f181eb0d9a254468041eb80220cbc04b82dd051a0a4410782b907c603cc0fe80270e0e1a1c33d80dd0386195432883530bde18fc4aa81c70386000467485a31a1a486466d80690c6e093c082832d03d51b36008832f012e0b741468291041e0ae41f180f3004e1c1c0db808d0e0a038425584a9238e1dfc3dc82dd012e0a44107828d0526000467485a3233248649088e1d22650f8e19782dd012e0a44107828d0526004438381b7011a0f8c7108e551bfa37440348267073a03bc382913487c70044197809705ba0a4410781fd004e007c1f180c901ba1954328863f0eda00046748ce123f24864034839d258918fe013801f00021db467743e3812e) (q (ReplayFast.packedGroup 6 0x1c46c646f5812e431a144c097051111be04c846e8167024c059425d80e20972238c09908e111d604c847484c301c4130425f80e2097a131c07104c50a4604b82908517025c145428d812e0a32147c097051d13ae34984ea8acb1aec2b245678d76159a2b4c6bb0ad1158e35d8562885f01cc217414980de05222f6c6910bd913c634984f089db1a4c27644e98d2613a2277c69309dd02260368088886301cc218443380e610ca216c0730859004622c80108ddb025c93540bf836e02fa36cc001241d1b561e390ac8c7f014485246378002343a30fc0011a1915560008d088a470004680445f800233fa22ec00119f510d60008cee8837000467543e1800233a21d0c00119c90dfe0008ce08653000466d42858002335a132c00119b9094e0008cf683d34a3403d41b981da47ba051c08f036e0d8c0518184832706dc034832d2501060e03984348303071c2d440a381460a12061c5a50b4e130c2b440a3a4c21c72027c7ab0ee1004600686870cf600448c0870c802300348b686bd06520044051804f0186003492986bb169606540269129224626bc0c0818322be32da0c1c6830cf6117c30440c39b5e003416a80110185028e006801124a6028c0c0c00d05aa4b441ca40c3872a074c92981b8817318bc847401181720044006867b0d0e0d3c8b683a0817300440ca404f801a45b420d4011801a45b411786bd2499003605c8e6d001a02e4731400d801a460405c804f038205fc343867b069a02ec00892930d7602540c980250062097417080a2802300340bf86870cf6460405c834d017600441d6804f032e1af4132848d06fd013e0068011017206540bf86870cf646041a680bb075a030c7318181009e4a4c0f4404f801a004405c81950186013c036817f0d0e19ec8c0834d01760eb404a86bd0dda11740c092930306442c06d80c9039a097410682b3016606a40b3852307c2370a0c1c04f00da4604018810b04ba05dc06584550111030e006804f00da02e48c086bd0306032404482530332030c0bb42538d7a12320c1c00d009e01b405c9181012a1af435d8193021606a40bb80f10112030e228848a8173094c7448011001a000405c8d011caa37440b280ef073a05c475d91811b0a357408080671ba21d140ec87250fe21c4409784f309ee496c75e40b9802202e494981e907620034061816502e2148c03381bb0306073431b83e11a8237646ee810109ee15521f0c67b23021a1428f86bd0b7606ec1f080ef073a187a31bc49725a5187e033809122c90f8672d8e5d09ee16b460183751741060e006801107624a4c0f480c30a4606ec03380950d7a1aec0c981a901fe03c41f081830c3e15562aa812e8c3f376427984f724b637721f0c0710926038417083e08307004494981e90a4606ec03380910306004472c45558e261f5c381863e8a470244008929303d20ec400691811ad635d41ce85230aaa12548c483991b05148e949806b11ca360c1cc86fa818702448c0800119de47e466d8ce100ce06ec1ce852319ae040430f81cd1a1a125c06186fd0e0220043f887210e22077c096812f064e1604376461f8002460466d806701221aec0ec87250e4e1fc43eb87110e0604bc06184f30926125c2d48d0c8a4700046758cef0332334c15a829906b627b205cce891d6e003400891810d0e19ec1a983b10dda05fc05d845d0a4605948c080b90e0e02442aa81bb0c7e187c31b463f8122030c8b58e588c6f06ec37e870110021fc43908711025a0cb47088dbb24061b522aad1811ad635d40d8818381de060a291c6ed02fe02ec22e80910e0e460405c800119de47e466d8ce10376060e1ce9164808b0404096401180220b4c038800d2302025400086bb0d0e19ec02281c101f6064c018801d1b1a097c1a683a9061e1db468240459d1239c4006801100e201146c680312216073433d91810d0a05fc05d852302e2147c35e85bd030637446c28ebb1d7a16b427b8b3d06fa2e820c1d29308ee060a291c011252600046808ceb08ee187468740459d6e024400882d3045e03e4006804f00e20d541879279052605940b883272526460435e86bb0cf61a142e0804522561db422f825f0a4236240fe859f00ce06ec31b87ab0e9a060c1408e4e830746d4765404588ee0046006801123021a1c33d8353000201140cb817f017646040c181ef04ca05fc05d86bd091a3adc1bfc37f0dd909961328d78832b00046794183875205ac37680010d7a33a46808cdb065a116c24681828023004474441818aaa1bb2051ce310c3a39f2008c00d23021a1c33d8353045e060468a817f01761af40ca919101460a4c0d4852302ca00447364195801a4604343867b06a608bc0c0863f075e1b643418687043e01b407c804f0112460404a86830d0a117c22a845302ee0f440858036809f013c0ca46d9845e03e40bf80bb23021af402890a309161bfc73641958d7a065231fc22f02ca03e4036918102fe02ec35e86d90c7e013404486f508a6122c75b86ff8dda1bec22d8ecb030618741968e0c8deb03e4036804d0112025435e86f5060a114c24580b28deb013407c806d011219cc341867b08be114c30485ed0c251b661178051214a059407c924b01b618fc157830d0c2208e231fc6bd035118de38a812d0c3f04046b04181801a4604343867b06a608bc0bf80bb0d7a) (ReplayFast.packedGroup 6 0xdf484748e38132024c24648dd845223462e385e0915b15dc0fb81a491473f2c7ae832d1f81226622d85568c4b09f4312488d813202542b684bd0ad1220600d802d046d21f646182b690c30adc42ec01b005a08f21b9c3730d690e2e34e838a90b343444064855877635021c5c3330d6e0dce37287fe86bf160c2ac414b813202542618568829300ec03e92830ee1008e0a5802b019e05246c8888110fa0dcc43e802b019e36440a490db0296034c0688023012602541c581ef12aa22240d2857106ce216442a886110ba14dc4398099012e025422d901906be3e721b9d2411132436c04b809511120dcc806835f1f21222604980950aee07c40d24373911a14dc46e83731111223647183731119226604b80951f2640441b190369103024c04a8155029e068243ec14b06ce21f20a5c8d10056033c44c814b022e052486d88a31102024c04a869d034a15c42bb88ad116212cc29b90fc9133024c04a81a103de22641b5884c9b23024c04a815102ae06826c6c2d9042a097a6c4c2d30f15262602c80b29307266c4c483d71305087610d821d0d1d1e2e106825e88cf12541dd841d0f16119a6c2c06903fe1b2a6c1c0fb07520c2a6bfc091092e1d326bdc5ad1e1535e607a82ab016535d607d8d73838a03826b8c0fb038e0382219c4a9086535be89f87f29ad717946b3d0950d6935760378d5c938327043114d658cb6358637087fa9abb01cc28e4d5b85aa0c2a6aad2830139353e34386c09a9b0b7c12e4d4985aa0e2a6a0c6cf0dd51e1e0338786830b06d40c292af025d34f6356868e9a73037c066825f003e0222675c1c9021e05223d3c4a119d51cd639a88110f4e1cb431786210cc61b1269ac0f5016534ce1be90f89a5f15f405881a89a570b541ca4d298aee1b02691ca751a3f0dbc4fc4cf38ce233ca68dc1fb0ae6170268cc6e10cb934562bb88be9a27075c2d84d0f8b8a1782686c4b10a5213623ccc4b10f3134263a288108f3314a490584d90f322032682c1ef1a0315dc2e04cff8ae613a267dc4c30ac933de31786c699e719ec3604cef897a13a2675c3c7085d33a62ef87630f9d102e35d86c088031004010840a99cb1a0c3604ce180b212141e0840299bb15b425e84ea99b71fd48744cd7a46e1eec2ef866909ad334e258923709ad309e25e84ee97930504357852497631abc1a64bad87ea13c25acc4bb09d52d2e1fc85ec96931abc0a0834c968f07dc1d74b458f5e16ba59ec2db07212cee3fa86b6965b1a443604b2b825213ba58cc5d50ba600da58bc53709ae0f4c248481985fe20620fac6710d8107960fa81e501c12c5609384ea960b0c141d848bb82d2068a435c86b06ce22ea580c3050cc12976048808b08fd2946048808f135d27063fb87ce935f171c31349ad85b646da4abc01d046d25562be90cb01c2024c0d249538ade15a2223c3bf088e10b23ecc1d90fb202724a8c05b047924b620c889700fd2426021806701ce027402288e5a31e1bca1c2c2c1073a0e12461c691047922ae2bb81a89123010421d8419112e01f2445c59b0986158a443c54d0b7d21fe07c883180a6428a40dc39d036207a2404c1bb065a04b2402c4c30ad616442b1480380a2200622a80888ff341e424d906c8fe315e434986c08fdf024c0d3464384d2190a1e5c57b0d810f261e583c90d1d1fb62ba848a8fd30b5407d83a7061509360ff929722a209323ebc1d30fad1da629e84bb0ed11f961db84168fb7076c04f87d9a3d21c8a3dec4ab0f791f5e1718f4c8f6f417c3db906c8fa748540ed47d1807601ea3e4c03504791f1e30081828f87455c12a47bfa162005a3dec2e30ca51ee619392048f6f0efc21747b5877e112420347ab8bd6101a37cc105035a1bdc37c91ab0e1a04b40ec8327072e0e2a3c9c09d0f261bda3d4c1ad007a07a23cec3bf080d1e560ce86c0878b0f141e1868e8f27484c03d47918e8a16ba3c4c57b03491d2625983d509ad0d463a491ab0dfd0d261a4868106a11e168e484188e971d2c96783848c8b01a432246db80d61b6a051c2c701451dfe047927e8efb0b0491d411d820604723bdc08b250901160d780448ef301b44aa476d80da1db23bbc1af25691dce0d78d488ee3022c8a145a38002168a3b7c05b046d01fe032807e80f7019403d408180ca020203ec06500f9020e0328082830b02340c2424d80d20932050c08b01410a060478280830f02340c3418b811a062a20cc06b08310276045809c88c70244231441780d6105a20ec06b08390626046818884a301a4128425580d20952127c069049d04d60338134825f019c097413180ce04c2099c067026504b6033812c813f022c04f44678122119a3b5c7f90fd91d9e3fc87c68ecb1fe43b347638ff21ef23adc8050f211d3e402874e8da71fc4369474d90024712365c8010d951d1e3bb87628e871ddc3a147458f6e1ed239ac7b70f511cce3db879c8e631edc3ca472d8fca1f42395c7e50f911c9e3f287928e431f943c4471d8fca1efa36bc8090dad1c6e40487c28e271dcc3ed47118f561f62386c7d70e4d1b3e40186ce8e0f200c3bd470590061cb2337c7ef0cdd1b5e3f4866e802f1b5c00b46d38da6005a367c6cf002d1b2e365801683d303ac03281e88e0701940d680ed04d600f40f4470185b60a42321c0690c851bfe082806722f91bf62bd90e08df7)))) (q (q (ReplayFast.packedGroup 6 0x8240b4806d050a10dc751909a9d1305a410446e38dc61ae2742c07300de1a2433e8524904f082441384e51e71209e21b882700da065475248e79d461b02413c4370052006410484e30afa100a282c69b0d6d139e37184d684133a14104857f1aba01cc7368eb11d120584413850520de10dc039806f11ce10fc82e8f7b09ce13dc47b48278afe3a246ae843700da209c473843d09ea10e447b84e71dfd209e2bf8d5d00e201bc0138d7b0876418c8018f7f1d2613fc7f48269104d3a260b085be9d0b08247448e6d1d623a146bd8ec70afe357403684f50b7224140b08eac9d8f01cc0368f009d0b15fc6ae807300de3b3c73e8e851ef640b427b8ec69d9f15fc6ae807100de10f48018f7f1d9e40ba768c0ed04d60afc3a687870dd2000c03d4ecf89fe3b1e13588269d7b15543604eb780e601b422f86c09d6735848824eb180e61e0c7a1843d1e8d3ab62d68ede9cdb01cc736903f087a411a744c43700e63a247518ead1d4e10ec21e90629d133a6c3604d7b80da3c22282c57f1aba01cc037806d1dba3c0c6bd8ed709ee2412104c437041214147448ebd1d6e10ec21e8eb31d62418a759cebd1d6e08242828e891d653b0e7518e989d6710f475990469d6f08242828e891d7a10dc0398e85087e417475b903e9d7f0b148f0424d84d2093275ece890a0a0824039806d1e0201b47848e6d00da10dc21c8eb71dfd3aee6b791049d6f3ac4759c1610b813ac6014801909ce15d42014ead80e601b46838cfd087233e2322c2670c893aa60368e9b08693a8e01480190d261a442034e9f81ae031c1874d459a8a106a74dc0d900e201b401492c7002300442914e899d363a22466c36711993a6e1048e9f07a63a6a74fc0010a0a082421b802900323a7c2da81690a923a8c81e4ea580520064751cb2d080d3a7e0b490489d133a241044e6d80da3bda282c505041239b474f806d1dee08240b48e6c9d3f10dc0388e9b02d213943d5882b1fea09a47eb4e9b80e63a360b48e5a9cdb3a6c282891100da23ec29c8f090a0a244447d85391cda10dc74f80710f563a3274fc43b20c539b62828911041201cc74d88fb0a7241bc0b48e6c9d1b3a344154e9b824e0822747c32d20a539f603980711ffd08260398f430f061414104843b1e8239f472f8f309cfb01c479a82691055082621b8783087639f421e806d050a3d247a385b50d81081e10482070dad390e35988938dae1fca3c1c06d1da9141603685ab0a0a224c76a400b8f06473485891d1001604ba449c5ab1125028e10280a29c3b1a2433e85209127141406b80d500e201bc0368ee91db23a24784853b0a6a14bc480890b1c861abc70e88929d1301b40b48ef69c63186430b85d10bd914162828e3102d23a2421e8e811d1210f421d8e3100e2009c8318e8f1d2717ac4a84e8f906a3a367f4826920053a267188e850a7614d409389009d0b01cc8374e3180e638c47a14b598af22d62718c43b087a3d047448e851c623cc2742c0711d0a3cd2744c0711e6a17ac7988e8584d23a0e41a8e81a1821ae273ec02900321a4c34884071aad141679c850502c6411c039843d207d1416037806d02f6141421b854f09ca39c60398e5ba07e394e21d903c8a0b10dc729807100de00a40128019004e13cc29f8e6d087639bc8248ff51ede3eac81e85090a0a03ac0d784070f56179c7eb8e5b0d1d1eae01480190f5539b6039903e9cb74a5c374918f1cb604ca731c4f30a9d397e2f58e309cbb12243604e5b864e0c7272cc6970d891b7636e841c900f201c35c4e558ada1b02729c0d901aa01b435d85a50c3d24b600a80051259393e18283b290472214123882291d321441b3889c91230edc44848e791d214a429a88e691d323a429589049c973fa413382691de9391e3aa82f69c77036406a807300de169c71d85a49c8701cc03784bb0a4138fe039806f00da3c3c76d84f91e0938ee26185209c73169c82448118d921e463c8881091430d9c4504e378ae21b0242fc8af06ce217a44ac367112938ce13582691fa538c600c802704790e160d883848c8b0afc32246db8db6093a717c571035138ae0ff8e29859a093a712c021005200bc01a908909d93886857842e8f1f12a4217471185be4b622aec55d2211118e23186470e221e3a70fc3cf0d1d3876193832d072a3bea445c56f08d2222a70cc0f1011138561b58a7c9c230694455810b221138360f28df29c171fd43dd85de9c0f1abc3474e018cd60c926fec3db1bf7171c2ef4de782821abc6cf8de69be715dc2de4de78986158c3d385249bc70f5c2ef47cd8f9a1c742f086630cd61ad487783248f9b1d7c3fd83250cce1ad239ac5830e6a19a433287cd0c411cd62c187350aad377e1ed8cd69bbb1cc43e04dd98d5e146a6eac62f19d3171c67486208aaf160c2ab4dd18c5a373e2e586209b9702c415a4dc787ce0fdc01b4dc38a9233726dfc2e70cb521363b187e0907b1d7419248399072213441e4dbd8f42140a6ddc2a11e3d36e611485e49b67026404a85710acd20e61b488389b5f326c363466f8cde369e39984d69b47116c8434da18afa12326cfc5450a3d20e61b388389a331ad468c87fa9b33024c00d8097005a08f415b4d978126025c15a4d938126025c18282b49b23024c04a857b024e069a456c093012a22b2426c36f1099350634e86b492ab) (q (ReplayFast.packedGroup 6 0x196a089c1130ab91b2e25e85648c9f176401b464d95de0d9c5e340c18d2e0302322c6010f1d16d610a86f489cb03943c9433d867a26b2271c60304c50e4e0e783928913193406f864e890f18d4363880d0eca1d9c198866b0bf1120e33e86750d061a2410c840f85a6097a125c6990b8a382c35a4249849223ec29888f6849314dc29689048463224c35a40a18be638a2000c06f014200041188e89087a3dfa118c0010142103c21d8231086e092c037806d0652426a118c4370876092c037806d065200a400c82490462100a237c57d0351103e036800100de3b62125c06f1d4635f2124c06f1d1210ec7bc42098af213ba063c6770ce21492060d0ed0d89027e02187da802f07fc32240018de6082404f80a10002005c06380c08463138c36040c182de040421b807100da018c01480190496022c0218f071dd23b7c24a83bb035e039c0608479080613342a4811f04621c248c786cb04920112060c043011604040d780e701823b3a125c24b086e3a8c03684891da5031e00c8437002e00a406380d90de6100c27192c708dd031e00b802901b24b1c241846e81831bdc8f491ab018e04bc060840f0dd511be21b88e7002d118611b85ec8497035c06a84610019005e050800100da005c77986f3013e05bc272824b0411104638083b08497092c15f80ef01ae01b40138411011e0a44776441180da3bfc02483b7035e092c0808063018e47a48a78ed70d9e3bb40ff8ee5023e0f54767929b1da5031e38780c70e1508c608087870e9a13cc3848230818f1044097401780021bcc04f816f041210dc03684e5035e005c0638e9f1c620a4c1cb82af1da6010c20ec0e70fb1005e03680011dfe028403680010412197c786849d049617cc74d82e702020edc68186c108de182c243801709fe0a24859841c802f0004379852700da3c2c2da80171d0620aa243c06d0032023c04580911dda3b4c78384871af1005e10480a10002018c00b891307ae15f4479446f81420004104824b00da0b9c03185f3102a20bc48a8eff002f04041db8049220a1fec3d2827703fe005c858828910123aea125c07100da3ba2063c0d7018e0c32118c24b023d000605082310001092e266854e84630824050809f0de61c1421d803d02de040421b807100c600a400c824b1f663e9427182310f56100c78a8fa30906022c072929703fe21547dc424b8de6082408084370496138c118846f1cc61dda237c0290032100c23c80eb007a01c438790b123d21bbc767807b1e3a09a43d58f18849715f437980a1087601c47fe81af01d6082401e8101086e036403180290ae215ec237854f20be13cc048849507761ddc3c3870f0e2e1b3c952824b08391c162bb8001886e10ec0008ea31d29000600086c08de7028421b86f3087a10ec761800120c61b0401480190afa3c0a379c0a10412045c0368d7b087213e477f87050de6241429d890a8de710dc06c80d500e601bc01480190a3a1bcc2018cdd0b491c16104811700de01b40f881748de72d6475685350a72244204fc06d013e3bda375c043011604040d78ecf01ce1bdc37991ab0da61d34124812c813f027c072806d032a10dc0398e6d1cb639bc79084898d8208c6014801909123bd204fc07300e2027c72d8ff5252e397c7eb409f8dd639c4382820900de3dbc0808437229e47a401e8029003208c423c8485013e3c82382c209014201bc7b7810100e23fd4375914f0dd200f421b904301220eec6c28fd71d1e1eaa37cd051208a18748094289837a13fc09740a180e640fc37c8ec7041201cc3c1902d086e1edc75182091d8e00f4039806d08be209408080a11cfa06e4375914f1cba00a400c82319d1e100a050c0ed007a10dc0398e7d04d606e437486eb231e47a43828e5f1fc63c940ff80290032028415084790462176c20240a180e6009c0508e9305260a643e982891f9d2096039806f1ef51f4e039806f1ebe3f6c08088088f6f1be4763807302de1f4a3c1c0731d4e045c3c180d7213e05bc21b80d900e600a400c8e7d0fa60f4c201840519ba17ac305846f1fc609a441988251052116c3db47d3a0de10fc82e47838afa3ada37cc6f900e63eda37cc07300de1be43c181af1ef51e0e763820901d600f421b807300e201bc7ff8f7b205a04040dc826b0dd21f4c8c785ab0eee1e0c77d906e9d1f133408f46f99d8e0824039807100de40fc7ff8f7b02021be41cb83a31d1e498a37cc0730df23e6c0398ea700da117c06a80250d8215c48844f038af6100a37cc06f022e10dc036817500de01cc7bd803d1df601bc0398f7b00e23ffc07580d701aa031c94b8fe306160abc94782931e4a405c04e87370df2414a273c4e70d653bee0d7810101d600f437486eb0dde463c8a7870d0eee047c0ed84f3099a16ac2a74ef589c6100a76ec56f09193b6e1ba8eba9daf023c10286ce9d9f039c04f4eb18d5e0d4a756c8fb0a762402752c68909dd1e0e2978533122113960368ede841313940368ef7041213940b487829d1301bc0368ed8920715fc06c80d500e601bc0368029004a1a1433d86bb06524b1c885852509fe168c4814827865a1dca3e9c7d300f5139641384e51d1201cc7a14e9385420282746c7fb0d7113962728e70904f10ec272820900e63a347a044e5841210dc00c8029104e01b420184e5050a138c4734827904e) (ReplayFast.packedGroup 6 0x30d2230c0350042174c23050f988b643e28ddc58315b51bf62bd81270dfa26240d351b98a622a6a8dac5cb0c5a188a8d9c9d506da2a1a8d8c6a321892b1e2c28583158d46be49c836d122d46b64f0836d1525415e0e281a29f5f415c2d68fae8fdf02543f751a983da06a40788174a34f18bc72c473588b61cd28d0c57b0a4e460a8cfc62f0cb1466e2bd81270a9613c2894c127225146662c28c00a12305fc84847d38fa61962412c8250fc146562c68e58a3233594882518d8c6a19628c5c5850a6203028c4c58d0d89084e10982368ab705fc2ad5185878211d2832c36f14853c2e832907108763c2a822c36b2089460e09384f09f23160c7c8517f86f2482a8bec22d045624a287dd0fb152945e65a68379182d45c635685d90d1d45be116822b126545ae2c685831939459e2bd882ea2cb1a2433f916487f715e405683fb0921249e1168926a2cb0964304515f8b1a32628aed0950d654566355868ea2af089c4da51558a9613aa00bc0ef002d454e2b684bd229b017c02d84eea293349423a84a516020f3a8a3c22d1335450e2e3827b12e920a634b882920a144fe1e991399ace37ea89bd051228e446a851d0a313bd369e1ed8dfd0f83369c3e051338962325a898c22d0456247287ac57d21e944ae547836d13b944a60f781a8a24f40646924a1986d62862892c05f080d446e31e869f0d89390e1898e42a2330dbc51e511787ba335a51fc36f147d441e1149096a1fb0f74836d06d0f36135a50cc36f143143ee1b689e2a1f32a241b689d6a1df15d42dc499b844e266a876c01f0df543862c286c48e371c6c3f950d58b962b8a868c5c50d32425a865c3130d4e1b5a863c53715c542d63a290ad8b0a16ba855c4c31bb142961b78a10a1470db454850a18d5e050428f509f8c7a2bd284cc6ab084e146a836c71d1bf5387e3158660879b0f3470f505f8a5a14dc64c43cf806a00841e7501981be033480c50518b9618f43104a0986de2822822c36f142940661858e7c83eb07d430443cf879e0f04230500d8bda18442014ed785ce0aca406ced71019400e31e8a8e9fc7335c66d4fdba15e11c23fbc7f721e53f3e1aa83ac9f970f741254fc1997a14a46524fb987ba42f27dbc5450a353eae1e384a108e13e9625982309f471aac3044f9d80664b0a7c8c585191d240e7c88902965715e41fd8b2a9f230dac1b38b5c9ebf0d9c5c048ef800223ba46ac00111a92dbe1b38b6e9e9b00c4019829101be4b0a47bc1f711ed3b9606d80dd1dc93d2625980b1162d3ce61b28a749e6b29d4798c36515153cb61b38b9c9e4b0dac78fc36716cd3c761b38b709e330d9c5b24f1586ce2eca783c31306490fc61f88854962f14dc58b86b89e0b1a8c1bc86c69e0707840704efb879e4b0a58bc57d0fea48dc58b4ef58d56146a118c5cb0d3208c2314c5cb0d3e18a2776c7330f813b961488035258536ae6d5880c987f14dc29c8c3e988314dc29c8c409daf1fdc8744ed38cda1362767c3d30bd93b1e25286509d871fd435a4eb7a28a1f7c32c4c898d3e18d436247db8b8e1f6a030c08500c1320e644863519053ab6317863d197d3216317863d1909318e2c1858518c53aa63178bc6985b14c429d8c2c8f472a245428a8b152a155e25985570d2e1e8a751c4c70d1d34ce09d8524990f30d46438d3318d53a7e1b88eba9d370f6c66b87f49d27160c75d4e8f8b8e09ea744c35702e53a0e010823c8f471e8c35a4e7d894a1982738d0fb09bd39b61b38bd09cc7009c06b82909cbf0c0c15c4e5d9cba0d9c1b58b609cbb29bc1b28a849b5316cc3d886b88c5336a43144d6f9ade1ada314c5cb0c7a18a272dc62f018138a61ed90be9c3315bc2054e1181ae00da705c3f10bd937ce31791129bcf0ff46dac2350bd936ae3fb91049b531dac3e74d9d838203826cdc3fd0921214600088508ec71d8c3e74d7b8d2e425a6bcc2d1061d11460bb845102e530e629a85370a5230e26bac63d177534ce31e90d4978f18f45794b5985ba1942482c90520ca16b47d949818a6e14a4569492d86ae39ca48ac5350a6e2a9a482c4d51e9216b4796490395020d9453548fb88be1b02231c49908c523de2bb8e1081cf1a8c699409f81ce027a479c4c31bcd076e07581da91cf01a476b47358c5e1cd23bfc2d51ae9061608281848efb0b1c3bf477b81de1df219bc03b0ef5085e10b833689c70b4c271404380863b3a42ac57d23391c460e787108f730de4873477981e21de2022c06700891b3607c86cc8ee303943b845fd811a1aec0488dab217236a40478d9d2526366c7358db50d0619ec42a445f804e035c148802501aa442c8cd806f00da0ca4132810500e6117c01486bb01b24b0c29184951d5201c41f082bf1206187c2d484f3036a00348f691f90f720e52089c1cd0225120e2fe84829127013470c486b9a4a11c425e83c109dd1b6e2f986da90ab17cc304886a888f129c2838446906712f4417c12709dd20ae17383b090531f3c412c7f70d6920560fb8df28fb708ac2f047638ec617823ecc53d09d11f4e39887e68f6f151428e47ab8452343a39ec7bb0e791e4e018801d04790cde19b82608f07083413047778cba358435c47098d1a0d3a382d15300f91b4602886d08db724b436d46f789561bd60e985a48de703e418746eb87ba0f6c4c044e5807613922aec5e5109a))) (q (ReplayFast.packedGroup 6 0xdf45904c6385fe097c00886c0967b161464b450998c631b21e1c57f2501075634892e1056607542bd812707861b021e2c1910ad10f0e006916d24ea068a0ead2e105660bfc02c80b1167a224c3488403006a097c0088d290d82066c0ce819f0ae21af402c80b108060f0c1df8029014a224c04983c50afe12b407081d525910f161e2854f185a167c83d43c5a5ca0f0c1df803521762f24284927f07894b969548be3163a2fc2954c51725c549fe18e814102ea149c97292a924b649fc60e863d18354b961cd92e386ca305a1cdd10501823aec3fe83750e8a35d41cd85b0a5c30aac02c80b1167a198258ec0c11d762c741be92dc963b2c7c31e8b1c9e3b3c7496fc0c120060d9c96ecb6d0c7a2daa801d0031521145e8828ebb0fe60dd41bc8c9b161e446c58645098a12145c0ba4d759aea2ef21cdc39b1d754b6e5e8863d17994b5e96b904aa5b3065c0878172a5af1b0c81a4ee784da099c77352d5831e07840d14b3d967a197c1594b3d8d220b741bb829101ba129401a8b3d001a0f2c2014b07831a04840f081a08d8f1b1c58386c4a5a715ec8448037024613aa923d24706ca0dac49b5247a48e24e2968c36b17c54ac655a8ae9158a2b7c55392b123c12fc65f88c20970b2e141b38aa6a59f06a40d392cd83c24422965c36b24c94b2609e817ca58b2f8c960c36b122904f61ab813d02e94afe95f8b9ca4cb2ba456f858324c92c1e78283751612160c58352bf97220f545c252bd9e5a2b1287bc6af21ed07562a7813f03aa4adc1c652bb86ea29d295cc14106913c8e77c84e51e454ade5e4854ea0ef2de42c68b769673470c59c4be3a0ee2f8c5ff8535184141de83b85390a6e2f7295ac1f10b7d2fc65cf8bf0a56714e45bb52b195be16345694ff1a06e40941ce8fac98db31942c68c6c9de33fc47198ef08827466420952af9e3a0dac1b28a7e9e3b3c7454a52ad81623682955c37906ea2c4a60bcb9d176e2e445e091e117092e7e60b858318412d362588b9e96632d345988b39165247845aa52a99b562fc461052a386ca25d290fc697243d4a862bd84eb02de06a294fc31b06954a760f68088a52b071c2d34f0383da3c0a946c1a502c6069a943cc2f006d4a162be848ea50315c42b1527f86ce2d745b28b5f23c22d8293cc367117122be4578585114d2fc65f88c1717fe47845f1526b86ce2f02932d2651b562a9c5628ab523c22b7a932c0c115d131662c18c3d98e630f491f8c58a4c30d9c5c7441397ba303c60d8c030b1a104c820525b95162a045448a83150a160c8f0455786ce155a92cc9bb048e33022abcb6716ca155c5b0525780de03541c88348a4a3132c2b2524f86ce2f4a926ca7d06ca2a4a925c36712dd491e1b3895aa47f0f5429a90629017202c363523b952a2bec177894e9b5736ac72c523986d62fca91ac379222548be5eb853317e548b61b78850a4572a04914c5c71bc520fe000883ea44f0dbc41f462784f211643134fe79fa23f9c30e8feca35b171c31042ed894a0bb264ac4b30962325250bd1ad142d35963178d6521d130ae1ee8c2aa44b15042e052239bee0eca90fc6a10d462d0a615c3db1855486e1eb8db898d712cc25c8c6a98cf14c4633471f859e040c38f5211a19a0eca327c6ab0d1e175e2eb864ea41f0fbc245491d86d60dbc48e42978c5e0a5a883c5c7220d35be34b8d6e9d1b3a342f0480d901a482a517c5310a6e28ba6decdbd0fe542561e9919a9d1b1c747464297852e1f7c3dd914511a20a6c9034e438d3a390a6d7c6b3212a23423eecdaf0fb9446688c8ad488df02b423742ed81320bb2493c22b124d1dae18986a90ed528fe0bf81a28ec728fc56b42978b8e196c14b829f0ec6481a8d6c36b2359285e50b8a92a333160c8cc520d8c7a284a903c5c70c45285e1b78a16a40b213432e52038b961a9c3169201848e17e28ffc14f02aa068a8fdc3ef23350f3625283cd258543668728332a14b43648528a8ca1470f6c54b5045a08a428a504ca09150943661b690d8940f281c1b78a82a3ef147c29084a70b4919be2e5866ea3eb03342d351f388b237428f8c4c5083e0f428f7c4a31a4947b61e98e30a3d7131434751e788b20f4c2454b458a6a2d128f0c3d50a6a477e8719266a3bb01640d3510d8c5e3c1245dc05f221a100a41ec16f1175202e41e880aa3b718bc35186c48dcf1a5c37391a6a3b3128c23850bf87aa42fa8ebd18d1ac243ca8e9c35516912d1625983d523a6499c22d923723762d128eac4b308b614d48e9c3d509ae11f4393879aa39f162c20e40f38346069c07980b29d63050475851cd803e00d42014d3d8d22174469e50fb88b6155a1afc4b306bd28362c18a0c943301bc0b949c193821ad2333ca1921f5139e336866709cd366e2be80ad1b3547261759190a38b0dbc51844878d46121a8e1cb550a6a2ca226dc6e309b54706189869d066141de83b8bf6a37f26641138a30a37b32d42598c7c922b24545538ae90a6a2b1248ad1bd122a14ec54c51bd953e14e455d50778a762f5a645cb330a722c9a643cc43198a327466084130c7a41da61cc54f18fa321c6454c3788d2122a617d1c110a130b66178c39185a46f2617cc2f186e46fa617cc6518fa14cc6174c378a5a14e461b51c186d623528dfcc430a5632727b8cf711fee3be48128fad104e40da8decc6b0a5e) (q (ReplayFast.packedGroup 6 0x4b920bcc6610c561e3c93f8c2501be0374255839102f13096315865501b60b8c2d281798a1e05e43334b6d86ea3f0a0bcc39b02f2444c9768dd90a123b8c7da839d20552c7e185848b01be3bea586c3cd0915279e19392ed0d8e0e4c3618f9288c304340ea84608c4b145c2bf928108b2189450a836925b9189688287f5228a18945b58dcf16d9189688287f5228a255458f862513cd1dce1bc8375161e20a458646c79ff6409c77e8fb10ee63dda287c5270a3630b2286cb9f185244dc61242e9a0b23c3c83a906920623b6c1ba843b05d225721c9cfbd20b20e748184339982e0dd482c41798d2e441484686c682873bcc814843b2059028e08180a2821b0754305869101620ce408685771a521a0c35d85ed08ea0abc7df410da58a043209ec0db01be10bc8e5410d821a175419c80ab0162024c09e8111250d04f608685e901620ce408684750baa02ac052860b1126024c3488c3905660bfc32f8c63033e06740cd81430a9e10c42cf84ad185e038409e904682871a2c3448093028623bc5f88037022a05140bc414388ea1a2c344814311aa31aa0a1c67d0d161a241cd857f1d0a00dc08a8143028a0e4c28783570a1a41da635c0370276045261cc2ab08170a4416e8660822315c4205410da58a07542f682af04660ce43058691021a1ac4088878f0cc1286681b904d0d86413a358c6bb1c6d102e26581911fb647642b44111855e02ac05881110d6212bc7d6840b247d1ac605888930a9e155423a80ab01261a3c358840b11de4ac401b8a19220630e463591d51f5931ae63591329433067c0ce92e8881702c47b8411188ea024c5b28111098e00dc1b58850822304447df417991260e341ab92ab1dce40da088c89301261af40cf819d0d1e1abc1c6835714323fc47738036821b07542f68233067202ac058860b062204347d5842f0862129c9708c6c821b1a0434688930126102c639854f1fb638ec01b92c9021a04441ab81789fb715c4940856508e206448574c738ae21a1c0498c730b36167423880c303224a1a639c6810d1a4b846998fda88170c445b2840b1f5a40d4635913318e540d61cd836b0a122b1c2588ac888172d94049840b11de4b241c68357255640d2205c6810d1a0e6c1b5857f10a234cc01b433983aa182c44986910ba617b419c840b1a5206542bb803306ae07c42e084e78cf620f40ae915b22160d4c06d878a88174b1419c85d303aa17b4157860b0d22139c20583c71f7f440c330450d8d8640da205c69103aa182c2e985ed055e0ce4273840b0a193e4e7df9033073a423a28cc18f0ac91436058850d0a32131491f8f7196ca0e6c79cc36b158e3ce228ccaa707a114360588c6c89cf00d405888930d7a15c40ce8f9309ce0f24330927f08661abc2868519071a0d5c7b844e787a212bc2628fad09ce48fe95891d5862a3f0c60b44e796ca0e6c28484e71dc6435670f908e9dc73b8c1ba83d5171216145c54fad96ca3eb435c836b07361a5c3f98ac70dae435457243398ba607542f682af0162182c348868706723e4c36051bba5be15fc6ec8c970b0a2dc284fc585156e2aac91f8a9a9f5b0dac9584f938ae22a9e73e8d24867300d4019831d0d1a0f4419c866093672ad455391d515bd261e4d9898723aa2652636cb650cdf19bc63692db06ce3cee84f8af898db0dac1cd8ad998da1c0e8dd85830c7a2b6219cc6871a521a04188868d0162224c315910324fe10cc2548571033e06740cd865501b60b8c92d91f706724b1479d8f931df240947fb8fad1fe21c0a92dc52716ca19be337925b16532ca495d525ba4ca0d9c95f4b65a4b60d9c5b08b5d16ce2d945b691d516bd19be96592bb198a330463e91bd0d3e19ba95dd08f06d64aea965d2cb1653423c060836b06ea160c5394b2396462c9c29b8b2883ab182c0ea516d8d5a4b243474b21a5562c8283bc6970d6e03043f9857f19364b843634fc3978216145d544638c3a118a773c54f0276048496c81149dc745b41ba9076963b4b1c6944a8195162a045439083151d145e28b8b1c9c673b9c7718e331f854c2625e9280a60f2a141b38b60a60b14ec5ba530397fe0dd45ce530195760d9c5ca52ff819603241c852e7a5ce1982808d0251fb20a5480852fda5f6089c4e3827d12dd4bee53f827d15f14be61cd92dea5db3ac42a7529fa53e0d4c08791fe83ab224c0ea805925da03d4059848506160b4c008857d16594bde3578ea28df3160c37c52f5944214dc50e52ed83aa1a449768ce1078212144c480cd258e0f2a979c36713993b6e76d80c0a5930c64964525780e2035c92b52eda5da1982978c38d209e40dc50a83751f2940e65128a490a6a28da76dca151db63e52809c6af028247dc29080dd085d3e564fe863d13fd3dce7ca90131ee640e41b18184a41b0d9c4fc4a15a41a2852976c1d50d224bb2881d1030d814bb602c92e7016615f497680df01ba0e4497552efa5d20d5a976c05925ce02cc2be865505c64bae00686c0a5d304e40ba52e78196033432a52e189864a02778ca490b062912773cee71de107562f581d4a5930c6c01b4ff9a0263fe47b98f950e6e40e293fc2e104bd440e881800ca2db46645ee4ed180d23b420eac0b10d22075467083c10af6102c23a4c97980e30244148c0c98db0d946ba4143895a14940a180e096e33c7c5454b2196e2) (ReplayFast.packedGroup 6 0x61a39bc36f241907761aa860b03ba197c1d88a0d05c647f2314c01f006a40321acc5710afa0d620eec0a3063e15c42be860b06b221044c388e706e207741d88301051a40721acc359015b02b4287cadf06ce2eda1acc359130d125e4cc824718ed1046080812e863f0c1415c421185c60e520cfc4970ff1067607581d8830f116c31440a38146224c348857b045e1b02056c8d50b060da460b40a3815a084430581870ae215dc2be819f033a066c0518059080600d418f850f1311028e30588930bda1a2c2e985d5063e028c1d783b30602120c0be854f21ee05cc09f8394863f0c1420882b2814711d4449828f01460e8c3308a0d05c60374081c3550729028e2e183b10cbe120c1cb83550146040c18f89870e6e228c46a92fd044e3cec80a4987a11e3aec473829b0e05239e6ba836706d2276218fc31f0e6e228c46a822715f226cc56248d5945a291451b8ef111a9228e4d18987138d1cde52489bb044e2ba218fc697220a1fd418f835985361ea41be836913910c7e980911909661fac18f835914e9040e08187371fb9040e7978f8b1f423d744518ee10206498a39bc8e70e6e0d6c1b78a0291cf077414d835b0f5329bc5398a6b168a29b214dc36706de0a167ca89f70b0636aa0eec35b1a45028e1aa8397025605740518285122a077414d82f986de40e214dc697220a2c8c3f9831321b1077617c91bf03ba470c1be8bc0850b1ea41428f971dfa3fec7d8829b1e791ea67c78eef1fde3ea479b829b84d21ea2142c28505351cde97d89e285370a6c1ad89ca850b0a6c191835b1f2a3d3a051c0a3122a3f7417c828503ba3f34770843f18850be617c8b39187a0df42c18c1685f32c8c29b853b06fa2dd2142c1dd1492331413e8bc083bb2c8c1be8d1e81473f447e38fe71e663e340518fde830f182c1cb88930126195c34886c10d06117c0ca83a10bda338400683a3074a10d41bf91f9050a068c132814f035a0ca408287370b560774391872922ea1d640c385a30ea60a4c05282b305f21f5c6c68b7e8ea745046a247378cf61a140b48555185a4444290428599c200348ad8ad9217602c41478d44842302b44498691042215dc0fb8d290bd606546fb82848503187414042118bd64a6c05688930d22182c108819f03321b040ca841b0d7619ec342826506aa05a48ff87830aaa0ca41f08c2d0e6e47dc28f81d304a5084630580ad11260a142be819d04220c141d887531c9e0d541ca80dd0caa2c02420d26b15d11d4e1718b00850b4a6c02b83970cae1a4436086bb08ba065420d828500922ca411b829301620c148a48435001a148c15e8841074a0ee41f081a323f2456c17c80ff11ce1d4a594d25515b300d401886bb2212456c06e878fa58e003237ccc3d1969084602b878e83ab2b7c57486f915f102b605681270d220844056857b03aa13bc3428d28842302b42bd81d50d22104c6a78210905f2b6459444138af61a4467285ec842302b42bd81d50126015c10882331662104c0cc84ef0982422406a9108882707540568211166208cc02b860b0126104c1c6882f0af6049c41e84ef24ae4222417c57b09d230bc8444413a536015c86d8093082510c6844882e882715ec09384ef097e42240388c288423015c05681d5046e00c41068b31082615ec44981970332442427784f10396072433f821102e5104e0ea80ad00ae08dc598860b006a30e486d866706e23aec0bc857b08623094293883d0672104a61cc057046e2cc401a820d253630e2635c6850d8130e686d8c298af6167c2188c25024e20f40d181571ff23ce42094c258af6460a598c57b1065084610883569647322c29d8b22944b2fc48bc837916aa160c59848d5a3c2289241fc83f06da2352521c3d50901043677c902504d63fda056c0ad0aee043429388be821b02b40ea8691021a17b43418d289483290c31e8a4089cf0d2c108c15d06a50436056810d0c16224c3488057046e00c410885771a5206542aa84e706ad2db635d8d28963f050487b8bb1161b0b7c12f4a1586de285219cc3392226199a506c2e30ca9279e35d8b2c8f4748b441f46c786a60d5a056c0ad0aaf1a44358450da13e2a2a230d08f06ea0db44fc858513e90e4e81086c3203d04f60c681a303860452056ca0d0afa02b4230810d03aa182c09e82e908b2122a174c50d0aae1e8a09ec057046e083410880312536029c449857d09161e9c96190a901be0374252830b07224424960813d0726153c82a837505d21b0c83e42e985d24b6c840439389e63ac41ab92d7161904f60d1813d0a9e3fc41c98357029e0c9c4f38b6d0d8d04f62798eb106ae04f47f84b0da09a055c7b94a0d815a015c086860b0f1f02cc287c0f525cd0546293851d185904f60a892d71ee502b608681d50bda04f45b2857d015914265068a0e815b029c58f869103aa17b4341868b0cfa2c34056810d0baa1184305828f0cfa1a2c344848b0f4e3bec85480df01ba42bc12f8391253e34cc1ab8c2d0a9e4044978413d83aa182c08684610bda175409e868316590ce61b2836d1f2905e60e985a501be0e4209ec67d0d161a242be819d02f203d432f830b01b6037c16a85a5085e143c06f842f01b6169409e854f0a12321c19c8583167914261cd85090f1e1b0c82a478fa0b63b8c835413d81be10bc06d85a50a4a04f495b815d25ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc11a831505fe028c34885e902f245ac2a786f882f3197c2b8857717e24b8c2bf86bd02f21314314838d0a120dac0ea4629898a0d5c23883112142149c33745098f4e34942518bc882f315dc2b888ef02f20e3487b92b92592033c1c8438d8cbe2fc41c68a250c5240ea0bcc5770ae21af41ab81410f2e1a342638eb102f214223cbc6af20261a3c0b78169259202540d0439b81460e6c2be8491015a028c1cd85178bd6145a3b9c54f185a3af23a9c3671539145e2be86910572139418383fd0112077401886c10d76117c0ca8161259d0e6e05186910736145c37ec1f11a5222ac0d285670d7604843d486d981ba34940064517814602b41cd85170db208cc348854f185a1bf415a863f1d791bf6947840a8db302b4051839b0a2e08cc205866784661a4431f8c630d8221040ca80dd09461e5c2b346298c564b5c9544561815a028c28bc1dd0baa18a2286c87f1df23f6479182691fed0e6e2bb8187017e15c42bb8b650aee15c41b5882f0735102e20582b4830f061c48a45098ae2388428e816f02d2068404a910901aa00da272c2b7057217b417f85d5052111c635791ea850704841414315815a028c18a80350bd6077218ac0ad0146100c00f823503bb0adc15c82ff0521061e1b38702815b02fc33381dd015a149c18a80a30d2211c469481870d0a33fa238c0ad017e202c23844a586ca272a238c9030a722822230d22f0a5a14e45ec41dd817e0c5405681dd0a4e4b141fc918286b324ec29d894483bb07741ac80ad0a4e049c66e435986b202b20eec0bf015a07748d092c4879f02240ba41dd817e02b418a80a3258a1bf41ff83ed012a149c41f92d3006244240e081270351061e342845f09d6061c0b08194815b182c34880ad017e028c0ee90a71e8a0fac80c8b1c83bb1a440568b6d017e449c18a80bf0d22440c1e78660815b182c0568315014607741e1c3f90921077605f8667062a0f0c05680bf106607741b6904506de44ac238882883bb07742848eda878702fc33380ad07a602fc23083c3261215fc97c43c387860db40eecedb03ba0dd48898a410b06239a1e7c1cf25d50f0e87487fb0e421fd41e183cf08e34114503836f21f1118605f90e907a6116440587f5079f1d6c1e7875b06ce11f454143cf88fa2d7a1e1ca051426283c84190db14150e4e3558ea2815b02b405f866685d3402c6dd8fc8854702643fc42858d760f0a0eec28513f102b640580ad062a028c24680a3062a02b40ee85eb0921077618a80a3017e077405682e9079e026434884911b36179c15189870726089c1b48a6887270da44ad42a38f46261c1c9854f1e360a8c7ea43938d760e4c1e1d2c90c490e4e4c383571fa60a8c78b42e98c160ba422c848c867310d40068753074102b623880bf015a182c1c9839b0afe4b841cd83390d8611821c9c691017e182c2388315220602b40ee80a307263c7426483c287273c742bf92e10a9e14342a78f1d0d721fec39083d31176100c540801f00a60a3c1c98371142a444a1c9c57f20aa1b0c1c990331fda3c44794829504da1392238c0bf015a182c18a80a3079e11c48ec84a501be03741c885170736116419c87730d8623cc23045178a2e1b642a78a190ac206940b081a68ac311647d585610a2e4adc8dd4987a5e627b2286c50d1e3e1614286895786ce2d8a46ac0c501a20c2a420c6910d821aec9638d2507d61242405c36b06ca0db44e541dd83ba0c544f341dd817e202c0a8831501460774246480b817e073c0a88471001a0c54596476f83224942312c4c31c0d159e36092770349030e061856688e30f3c23845178a2e15fc312415181be054236cc4f309861b62312c3570c4a130c2a78a188db34a0422c8fab192e17f695b8dd8862b15ec2bb831506b302fc96243158aee02fc2be857b0ae202b630580ac830f014c94e40ad96ca02b4333839b0d86061a14dc371211d08fe06d9162839f4bfc6ad4151819a0c2a05fc0a30d2202fc2bb81f71a5206940d481cf047e2c1205fc3970146195c34881510af61b0435d829b05260c1418f9173056a08d4119800d07624a4c1488e6b1e9a4a7422c90b91dca39f48e382bb0c6e442421a82530db2169424e85fd243a02fc8d1429b8af607bc0e741dd879e4b0a0e7c6910d821a0c22f81cf0bd90546051869103ba0544360829b060a45cc924429b83de073e0d281a915b21dba0a8c1ef02a1061e14d831482a307740518187060a0ad411983b105b60dc472782351b2615f42b886bd04421a441aa89ad072a068406a8b0703a6073c08b8169006e0c742f58b010c560d6448a8151211e0f2459c86950626202a1acc62b211e210462c907a830f0d642b889150c16061a3d4c1cb22110d662be85710c160d641d7837101590d661aa857d0ae20d643d448a38062255a0eec0a30d22077436086830bda07bc22fc45f034a06a404a8ad9021608fc02e800d0ff30f0401b41dd83de07723d4c841062b0c54691429b8182160c14d87a906d2275a381c70316f614e45ca47038a6e4c1218ad0e90fea48dc1b48a31145228843a48a3c85f311d42e983c10bd907762be857101460c7c30581dd075e0dc40568915030f1cdc14d82f8815b02b418a8cc5178229240c38ae8862b239c88940ad815a43a488987f3193643c42c1870306de29020c3d1bd18ba330465a827d062a) (ReplayFast.packedGroup 6 0x147c0e38174941319c433b806f00e614823c0c6bf0f01281e2e2869904f507e635f81f90b81281627c84f71d5d27e6356835293973e8c213861893831a9c90049b38b9618b44e049898c5a19624c3c2791dad0f2e34983ca92b7335c59d49138af20fe42744431886200da488d2050bc9243e1ea8fe2920315bc2b148fd8d221e52479c0ed01de3b7a477c6af02821482476c6930d763952475c5831cb1160634d8581218523962a484f0878701341e148df93f6272c115891a919b1e3c1e0800c91731a5c89c48b39bfa14e48ae489989722262311c62f0c451d5e2558756915f15ec27747d989761f62453c6350d3e4312450c6bf03451b6e24e86da913b13e43d1489581ca01fa447c2dd052122162bc84f090f326fc4a7822d126521a6113822915dd21964328a61044e27aa432c22b0452272203dc03f00f5217e01f807c8eaf0b8c328470d8e1a1d5a42dc2c1225d21660d88f5280f709b403d48578776125420c4851807601f2427c4590ac521261b38a00868b0d1419f83aa8e4745d439148479f5e415216cc21505b20972420c0f905a60c3a241c4831b1217b241fc44f0c2d20d61e091d8905f127c2d7482780ce01a419a412f866a04bc03387be85c30b84131482385ce19720bdc14102f5205e0768e4700fd2036298880c825f0cc419a81bb025d204e31a895490130f5c3e1c659109a177a0f3c1e707120eaa3a5d10506c31fec370918c84170d84105874b24611cb62e3871d0e5a21042f0429b8c5e0a6c1d882e723211c1675b86208d9714b441f46538f7648dc2f2832309b913f6351885921cd0e0e10c8260870306f427b8410859712541dd8416840f06d409740438086239402241938ada1b2a06bc1b101ad0366076807e81ab14142c290c080c703ac022803d0e09006600c80290706149c42f85050b0a149c860402786aa0d3a00cc81301b203542d3885f00e601c403780190d2e018c87487f31936009c2c2920b20ea40247c18f2b0ca60b2c27e8381020206ec09682070f85009e409885b00de01b401340638032217c409806f00da14c442d802782ea0dac0f788de8033217c06c80d50b4e018c485858511de21e4294890100e601bc0368019004e115c1fa8913106a08f41158fe509f23d82031c81301b203542d3890b10be01cc038806f00da018c2c286a11c7e41d48048f831e56205c01e84fd020205d40eb88091202337448785b10f5e1eb49218c9b040e421c93e920b07761efc0c9480989fa1a842c285b10f5e1eb491b8c9b040e42f490583b70f7e2022409c11701b203542d3885f00e201bc00c8027024e0e0c2c28e3f105e40247c1904d02c200047de80eb1026194c1658827049a40c47f5823705260abc19b8f26902716146b7879912010e0e1c1885a8007000c3c2c785112a213a3c2c36b06ca21220ecc49d03fe1e12001c1d9000600a433f82498a4e092434ac57b1629194e038806f20120cb47c141d983b2217c0148695218514f62bd812722a90e0e1b388a683b307640018367115d0766014885f0006216c29880d901aa169c2c281d900e201cc800806f1efa35bc820832d06aa211a0ecc85f0006216c2c280d901aa169c014853103b201c480241d98d2a0e0443486ad108e076425884fd10ae01bc7c1854b10a10e062f980c083b335bc1968dbd0a09035e07581d9242a01f2001c0030053233443c400380061aac411927900061aac411867f005215ec29f84e88053000429e86af110a217c3558865244e0004409839701b2035c038806d00c60a4c014865311da18d484791911b56401c7868383070209ac0768589226900a6014801901461012432c3d300020fe412588ea8a7b036406a853d1aba16943fc83d307ea092c1b388b29047036406a88690a7e35742d287f907a621441fa824b10c9000e357885f113a35742bf8003108e21e442b85371ade0df44244003913a35742bf86ab0d5e217c4668003111e23f429b8d6f06fa22e2001c00103de1abc27983970d2a01cc037806d02ea045c45085370d6e000c3fa923709be0f4c22b8822800701c4037806d1ec63bac7d380eb035e07643929213235601f4001812e913b22742a28850913b00041b385451139239e3708dbe904b209432d48bb8f7645146878841a40e088413c82b2907f43a466987f490673a942f6482f89e609244808529122120ae303927e833f15fc0cf482981624a12405c579241d1dbe2b8876e8ff315b467747a780ce4692005c06700151e162f9878501411e8e0d784108f2f0c0c17e80e08ee71eec2f246fd85de3462337c66f14c51be6415865c8cdf0d9c5874667987e30c429d8c788c530ae415b82fd052115862c190e68a2f029472f450981b6037432844e5812602642474431a5924bda205c139069d0f0e07880b28737034470843918d1619f41a6431583ee22aa0bcc1d3072102b65918b388147028c0bc857b0786182c05640bf897a130488440ad817e30bc05680a3062a139411981791b2208d42bd8430871b11d40064315815a05e4051857b07da1a442f582b705721b046c6887f0d7611d400841798c16028c0bc857d092202b4051851702f3028c056817905720ad4107840a83ab45ac59e8cb482f302b40518691062a05e427286fd0c7e02b405186910cce1dca0bcc39b0ae215dc05f8561015a0aa45f892e31b12)) (q (ReplayFast.packedGroup 6 0x7c42bb92248f1315dc0f884648eff03440628093012e0c3c15a4771896214b426c476b812602543c446db8af20fe427245478ae6151c5d640c38d76034c0678099012a030a363c2c70f4d18866cb82368b4315ac2b4459b8c5e472228dc03500660c7228ac4b908b61dac3e7862089a30adc15c8e631bd5108e8ae8dfa8823124424683d308b23752206c1ef024e34ba1d2c0b10322063c01b83a52532372a1d2c79708d212321b9c6bb17650cf61ff8db484931afc38c420787ba37ea0e1d2830ee1035e06b8ac48373147c2538520823f1a4430c411d812e024c15a883881af0f7455a4047805a025c00d809310fa20e2011c047004639ba023c11d0a4e19dc50482491215008e20680470046149c08b86710cee047c06b81c30a42108c1b940d78046047c1d4811d0d26035c91c811d01ae008c08f83a90f7e0474011811f0752286206bc69301ad047e08e8693023e06e406bc0d7156d047e20680470a4e19c433b811f040e0b862118520840f008c0f78023040e1e8c08e85371431081e34981ef2471047e0dc802302d6103419e80470d26340c01e84fd00fa1ba48c7820708920b8408f4207867a00f427e807d0dd2463c3c6833d008e04740118ea71b0e0b2c0808289040e3ad47628dad0abe1682170c02309aa04646be813108220c9c89e8e7e8373008c0b58d030d22103429380470cee19c429084270c26195c330833d007a13f403e86e9231e06e419382511b0d06e6011835705c20e5c1d284d1037113f60768e5689a31ba48c784111b0d06e67248e1701da09ac0dc82bf0eaa0bea206c11d00461a4c48a81ef25a10dce35f80fb0fde19c433c877f07524584363433d804607bc21b811d0d264b12128c101026107fe0ff826904a10cd6640822b134504760f88022808f008c0aa8e6e8047149c35f85c1067a0cd42938117008e05d4011814101af26045644023866a0cf426a80230a6e297c34e869115c244e457240238a4e0cf43498915008e045c0ba802302fa0cd406b8373086e01bc569894f1a0604ec09f826d06ae374c72b811d11f236b21b9c69106e614dc577894f0452278a1b9c69103d32514570822913b1035e19e8335022e149c02381750d2207a406b840c83d3149c35f81411302170456440d78a4e1afc2e08527022e011c0ba817d066a07a426a802306ae045c35f86910d2606a44508d2f014a02ac67580d7007a33e467187c9081107a619e8693122a045c293804702fa0d5c1cb833509aa05d435f8a25007a06a43488693114234bc0558ceb0a2a107c20481e8867b0cd426a8527022e011c0ba817d0d7e1a44349811b0db60d5c0118373072e06a44508ceb142613f42cd8d2f014a02ac06b851503d20efc20441e98d2237d474e8dc919f20abc11e81b31c9a08340f4826b1c35035e03785270d2219c433b851b01ae37d46e48cf91d224a6c157823d01d638d41d88e4d041a10f415e87d71c36134475040d7872e1a443498409080200d421b823d01ae0e8c19e82b28b371a4420644fd8a4e05d44508ceb0392043c35f81a9004605f41ab806f0d2219d4338867709fa0ec447c88f50a36166c866878124be0b5c7d186128b37166c88448f58a2a23d247cc6bf0ce219dc3cb91090b36158c250851a89fb08841898357074613f447a89ad056523d63488a2d0f9745f48ab8a4689fb0dc4095857f09f91b6e08b8527008e05f41aa817502820cd436d87bf8a6e1e8e1b58c0c8db7045c293804702fa0d540ba81410db51b968c389a48db71afc29385c1142917ee2408ddd0bc90dce1b9833481af338c6db80d71be10dce1b9853706ce2c4a1b9c5270d7e17041b944d184d61b6a1b9c4d109aa1a445a78a4516a90cd62938117008e05d40be833506e617ec3498367160517ee34981410f450dce3498ab70282296a19ac52706e619c43498677066a2adc562851b0d3a15fc35a87f3193643c41be8a6e866b0cd43498f2c881b08e46ff43358626149c08b804702ea0dcc095869d0d6a1fcc872833506660dc42064497892e1a443498a9d1245125e3488693228d1036193817d02ea1afc338867706de103428d88f4881b05f41938357076209040ba802300de0744206842b0d262c144918247146910ae3488612881b19d4338860909560b5c3c0437395be149c08b804702ea01bc095817d0d221a4c20687bf11f204fc0a08357004628b463e8c7515762ccc34e8313092e10ac1b9833306e20ec43cb91c4892f31dc24b85c50bf60cd437287ca91f31a4c5168c648f7f149c08b804702ea05f435f85150f7e23d667591fe8f7f1a4c55b87a386aa48e208fc3671725011e02384d5023e114c74a411f822e1afc44981a8808f374c3df889d1b0e011c08087a30e1e453c08f47bf9ba637fc47a869100a208f410781fd04722c1c3df48f58d22014411e820f0472224c31f82b48f7f114c3df889d82b239ba3dfc5270ce21a4c33b852111ea23e474a8ea71b0e01241db81010f7e2272583c44d0d9a224c15a4adf8a4e284a54ec22b14652a0611489d294931a443498c75133208ac55d4a458d2e194c7614a41887e3a5251ec1ff049f0afc1274a37912e0202516cdd30b5a3b12514c485081128962248cf8882306ec2084a19959228561b58c028f3b1a44349879c838719c433b81c70386147a509c6bf0b81283e3388677027e) (q (ReplayFast.packedGroup 6 0x1b402286710cf206140b5817102b234fc6eb8d69010a008c27c84f706a637346ed81d3021106160228dc1030a05b4739418582b635440228dc100da008c0a980451b8219c433c8d77069a13e427b81c51cd239dc084c4a70211010e7018d6d1bf2010c6a1415b808a05940af8dc0808b0c140228327009b0d5c7374045804a340c022818502b60c1c400804d25260ada0c2c0510291056e73780251a0605946af804503ae3b04042c165060a0d5c19f802309e61afc34985c1185a02140a4844d141102de25480b682931a4417240b79056181c01a8182808b02dc022814d02b235440eb8045060a05340ad8a1302b20bfc73981d70d7e29246f6925d035102de0128d02808b009468180451cde059405b4131804210ba05bc2931a5a357c4848d86808b011432f82af055600943388679060a0d3c50a88930ef2115443f80b7086e0762022c2ab0cbe0abc0128d0310fe011405bc04d160d01160eb86bf0d2219d433886090c2a11940228d0308aa2912022c16502d2115a012c305026200941558e6f06ae0c9c022833b016e03ac32f8e23049a0b141668e44816f02dc6e94045816e374c737814902ba361c737814902d2357c0d780eb0262076c33c8671060a39bc1ab814902ba0d4c193803f0d22040402290b10dde01f421b86150cbe18147438ec91d4e12740c241db804a0aac71e4149804a0aac71e802500ea0c1473780b702620aac1ab8215051205d40cc8327052608040ed8dc51ad205246ca41db804a0c1473780b702620aac1ab821505123a1c0988201004a01d41828e6f016e05d40cc8357064e0a4c0ed8d8b1b6205260a486fe83b7361c0d8802500ea0c1473780b702ea06641ab832702621afc1da81db0e4a46ac09983b98b820cd21dac1b1026208041828e6f06ae0c9c14985ab066a04cc38791e50efa36b2144c327029e0cfc69f8d4b1aa6351c07582c70499085605b83051cde0d5c1938025055604c403a86bf022e05d419f82150b82292210acdd71c82389c07582c5049902de0f880b6830b023c36340b79cde0c140aa816f02c20d5c1938025055604c405b8d631a9634dc19a81971a761bfc0c2871506c6452c6a9833b0c86351a0a4c70f23ca1df205bce6f060a05540b78357064e00941558131007e01945248e411b16023c1008101016e04b438786cf076a1a4434980ab0162102474c83b707723aac7d58eb8804b00941dd404389f2008a012c13104420adc01286bf0d221a4c21b865f0c2a17bc6968ec90292388c0388605042a0b647538327087610f474a8ec1080211e424682a300ba357c737833f02de361c0218dd282930394134929722a238aa09dc05f081104c61448dff055221f43488693052604c44bc805f086e102423c8d2d01ca0522098c4631bfe0aa414486bf0d22195c21b86150cbe17bc09d8d2d1c7a1244764843b059204c4753446385120eee6968293066d04de02c86910d2604da144c2af1bfd04ee21b88f91d2904de1e08a2882633eac75a83b908f6118a08ac94906ce25a2087c6910d26007c2fa41098d220c1c40c8deb01262182012c6910f2637fc0128e6f02c21b3409b86930d2204c400e8033080e1afc01283051cde05a40b085c1086e0d5c19381090d9a03fc087885f066a1ba48c7811482631b341828e6f06ae0c9c01281610216042409b810f026236946be86ff21621bbc520885e826f03ac6e94131860a39bc1ab8327004a05a40b081090d9a03fc35f810f087e217c374918f0b820cd408ac1311b0d043e7378025017b05a4760402585fe00c401286790cee04dc08a81cb0ce20c143668075038205cc1ab835304be073405e86bf0d2616f430292b705fe00c401286790cee04dc08a81cb0ce20c143668075038205cc1ab83530c1e097a012c0bd004a055c08788a0804b1a443c98dff0d9a00fc07f80bd05fe00940158819027600cc00e80311b0e2894374918f14b6112c75382891d8a128c3078eb504be02441dd8d851c45296e24980650d221a4c2038e950cbe185476485ef11223a9c25084a70c0a3ad47628e23037a0b346bf4a258d9a00cc00e86910d26217c94b84371c46101c30a8605141f3a540dcc43b1d4d04ee0758dd302de39ba05ec13b1d8102de19380bd016e06ec1268e8b0676389a09dc6cd00ea009401586710cee149c5128a0f027606e440c4a258d9a0bfc1828527004a00ac35f8293144a17042dc8d71094e39bc0aa8d5f00463a9c27c8d86944b01d43498c2d086e289434887930cf219dc52d811502aa37b45248d5094b7065c19b8d111a2e292619a8022944b149c3488793144a0cd49778dec8d9b00741838d0301121b3422a8e6f0d221e4c35f816502d605642328a459d82282651283351ada13e46fc43358d260cd450485290a622b12504c3351412292219ac691066a29242968cbd045626ea19ac6910d2614a42988334944b008c6af41d98ce219dc29086911bda399473d8e731aee39a470983b709f217cc0ec8acd0456327a50cc4f909ea363a502cd811d5635645028022942b0d5c6784a098a5a2ba24bcc6910d260adc43e9124921736346c482b690fb00d4010887c8f3b01643ce48f98d7e1a44349840100be12341e0840680271e1c0058013082d1b1626b8c9b0cca1b1247ac37d10211f3e2d280c301c11f2649c913112f11efe02980888f47) (ReplayFast.packedGroup 6 0x4b84235857d0aca222c3dd886f10e602c43cb83a51b960ae45ac9293044208d44e58aeb0b8617821c7c6970afa041c57285830b6243fc0eb8aa3059e0e3a1ecc593013a15f421586c0813b2ac457c810715ca164c57b886d10e21ae43fa87fb0ffa1d6c37087450b5e16cc2bf81b31212160c2c4829315b6196432e92e10b3218ec077845915461c2c23e847f23d20f6404e45939212164c2dec1ef1609164e1b885bd159e164c4848b010c56444c57c45bd8c722a8c2de812c8c73041c5728af90c7214dc09646cf860a040c18f463992120c143088aeb15f2183c57890f30b8a1fd43dd8d0f0bbe08841e982b901622ac488b8ac10be315ec3ec45bd95f216f42f88aeb1bbe336a2f8c437014516f60838ae50a762be22ccc47925c23eac53d84c315f2166457886990a8a42ac531837d0c6a1f722ccc6ab1f6d165e34d85372185165605280fc882b15fc20a4593820e2b942b9c53115f1105620a8af9020e2b9429890c10a09140625e853c882b2b3c20a812c8977096410f4415820e2b9420a84438a6e2be220ac10715ca3a0457c438f8ed22b02083c10715f10e2e2a48694820f041c2bf886f10e6441475d87f506e2490c53d8375152207dc1d8836906ba277c1c787970b3216541c5438f820e15fc2cb859307172b3c86e8ada859f12cc86b8559022e28fa112c7670cb1041e2bb8107159e150c25d410795f2041c57b82cf15220e3c3fd86e1044a1972167c2cf14c61a842bb810715ee07ec2dd84650a4e2a8c57c86b30ff61b844a586f90d42041c57b86b30fe6439464d87fb0dc21c841b886c914f60c5c1c5833109fe1d0422142cf820e2bdc57c838f0ff61b841678a9103f60d5441183b2859f2be43508107059e252a1c7c6a10aee0e3c2dc42cf8dfa2bda13ac5390e91041e20a8ab104ea2a8c57c81070a4e152456080a3121e2baa083caf9059e041c25dc1f10b75124e0fd85be882b041c0f882028657150c28e42cf84ea2a8c2b985750ad62b045588adb0a720f54371926684ef0f747dc8eed0bbd09d62a681070b7215cc56090ef15622be4307861115e23f2c575422585de252a101c5750b7904b686d8ac0820f2be4083812d1546080c560852d0f462b3a101c1070a4e15cc45f412d820e149c57c85330a722b3c25d8ac0820f261457c898321d21fcc3d08c9b0ff61e943fa866105ce15fc4a5812d12f216542cc8adb159e12e434b90f10a02140c24e8106825b252c4c28af9130643a43f987a119361fec3d287f50cc20b9c2bf84930b2e164c5678adb0d3612e487885010a06041e0dd886d10e2089457885f10be610543f5827504de041c195803f04061b3c387812c844b06ec167865710da21c42f7860f0c16191c5518aeb0faa1c4c910863900f209dc13a8225065a09524bcc9830cc221bc4398978930b2be42bf80c092f343344bc498395f215fc3158577117e149c06044bb8ae61a4c57c8597097613a48828af90afe1fcc64d90f106e223343604979903241124b3c575117d252629c890e921349c44ef48fb8802101c02c8f448adf15bc667863d19a115be31786351999123e2b7846b07d6123a47cc6ab0a4122860d981b11add16762ce8108910b184405147dd8fba19622fac6350be921f62bc84e890c317448ac4219869a0d3c16f821890bf0d9c5014801862e1faa3b3c7e10ece27023a3c74706491d5e4e986f786ce27ca081c239254e08f2013c4ab05c61bdc0e981a51002009c3ab8095020648423dec36712d917fe1b3896680e3493c57d402997060d9c552402785c6074c1b884ab004e169c1ca86af1c76149c31591130051009e37b88010352009c3de865f2445009e17181d3100201c403785ff10be19e4013839490bf1bdc47d480185c605e237bc5710aee1bda375c6eb1002263a1e4c3c9085920ae54b881b87ba2a62400c9830dd60f544c246eb8dd6260a3e1c62f240d1df61aa92408ef309b440d474d80b6015c0d3474184d61972320c5450c811cf63dd875d1c02178239cc6b505de1d02392c6b5179e09ca38ac3dd0bbd1b3639e88d08d8f131421485208c8b199426c46438cfe1a341a646078eae3b2a2fac5c50f85146625e869719ba13bc29383d30845121625d891287df0fbc44244638a5a3ee2217d139082f0f4c42a440986d229d21ddc1d30b4d0ed601b908907d222ba1b6c2e31ae50cfe2429184859703bc16542f78a6214dc5f942bd857a0bda166c2d924f60ada0ffc1ff007e0b3210cc21904bd0bde14a82f68263022469c813085970b0c8e84215877e085209ac13521660b2a164c31922ca45c2040c26b01b1001e39c9177254a1ba420c800701010a0616482808017002c20b4291843a0a4203dc0ed00f50b962548182859b454403f42c1889a181469c842e851306c4160874c849b43b40444215889219120edc0a503510766831843b1e11071e60c853717f10716042836906da29a20c2c99912ea211c1ba896082db05b458d837d16d105b61bc8375161505864e8815b86ce27c2084c5710a3102161b5836f06ce27b2022c57d091500960128045010a337c0ad816102de055466a8d0719b2008c27c84f719fa342c039810882b700946788085808a0c1404283571b82056c0b6892c82b70c140428357008a37040a98d7702b63544036802309f213dc7348e770213071c084408582b6)))) (q (q (ReplayFast.packedGroup 6 0x153468040738ada309a037c6990c5a209200cc0b10571000e001807300de00642a28e3b0f6d000600088e882a709b4775413580ba4772098c3d70901041616d829081ff18c432c40b58af613c2046ca2f147214b4518406d8a6e274a033c7cb03d1013e04a8d9c80272b1c2c68ad4801f331c6208c7a80130024006400b8da2002c31f88931295002e028820d00160aec8bd878a80170144106917b0262013c033815302ca06ec0af8453086e0834207878324fe0c9c8259023207e127c0de84ff001604cc05a80ef0e2e46ac7dd92a501fd002e009800f0015019e0a98165041a014403388bf24fe412a033c051041a45ec0dd815302ca1e0c027812b0262083412f83d905be037c06d80d1064e2c346c6840f02be114c21b805100da38e42df85a90aa2157c0da902300ce3e7c7cd8f991f1213e424e83b701de002a033c067011a041437f870f0e2e46ac8ba92a5031604d424e80ff05963eea09ad01706c6414a07fc067093a13e43f282cb1f6501b60b2812b0722057c193843700da0f4401b80ff021606d443985a7030a41c409a90788377059c0a9c20d12b6097c06588030376256c028820d047a01d430882210482054a0ddc1df041a256c93f878300a208f42ed8327161a013c2298437026241cc27c81bb04c2419a0ddc251026606ec79f4261876e1c3c38383e51e95085e35785211c3a1a1434681b083bf085c106895b24fe014411e8b0d081e013c110824100ea04c430881df0afe09cc2b782610d2e09c45e786b284e749fc83e4261961a36342b786970d661fcc64d906f20aa12740dd8f47205e406c080808f04c20bcc178874884e309cc4e14217841a256c3c18b0d081e3f3a0efd07d20aa1b0c83d41b7a11213ba0d8c471086106160c284f909ee41c20c2d06f09fe41ea0a9c56f0d2e054c31a863d0ee9054e3928114809f256c3c1804f0682054c7b7404f82a6013c2d5820d12b6097c06f80db01a21e0c0438803026201440a4806d047a17a40c281b1042e243c2d241b18b56037c06d83d90b4d0616106805112b61e0c5868153047a184411b804f1b1a103c04388030262114c0a487b7030a06c40b5834d0d0e1e5415a41b18b5a3da4423839d1eb50616106927f161a097c0688783081e01440368fcf1efe184c0c2856f181a16147c2418585ee14c43fc90891226302c6008c090e6a2f9a0a9c04f041a256c12f80df01b6034493f8b0d0f06103c043880308a601440a48221048201b40a9814d02b20d1c1a183450272050411e8b19006e18444878e250b5206140d8869705ee1acc3f98c9b0f42077c0db84b109722fd20efcc0b180e300431a88ea836f466428141b18b5615bc5ff8c0d173e14a48404185908e16ac7f88905058206140db9302809f08344ad825f01be036c0688b0d0f06103c043880308a601440a48221048201d4036885b047a17a4308804f02a605641a38343068a04e40a0890f006e38942d4888703623fc416081df030a269429689ba83bf0bbc138873b193606dc0ea8712836f1a5c39c41b1983e306c3a58c20809f256c3c18051041a216c11e861104be0aec1938b0d081e021c4018221048201d44bc81d702ee0d5411b82931ed225ec7ba80ef036206dc0ef82730e521d0c02787ff070a0d9c882923a92f70e747ba49799ede05ac7ac43e589aa01241f2485b841a256c93f8b0d1b1a103c098815f029a05947b68f5500d625e47c08f691eca3dd424e80ef011e06c442d49799ed60e747b3495b80a222fa2d6cf7f0b5a3d624a5d2930569243e35d868f0993132c264490983e215dc0d144c9899200da45fc20d22f522565fe836b158522462968537134921ce44385a10b512166028823c8c0f181c0064645a46e1912386c699136516c602b823c858331a46638cab0a5232320dbc39d0e1906d60db81b5035e06ec7c341b7858206b40db8f56858321647a8407f80fe16c401e8f12826311341608605006a04c4065825e8b1b163456448718a7214dc510486f8986147a436c9cb0c25204624e8890834320440d04851834206a42b887a8902338bc0e447d9839a128c8858033258d1f462e28de287930f2430447a792261a245a543ef8a960fba364c69f0b061b223d1c2210bd9190e1ab817687b31abc29082df8c860b7c1ec470d836203bc17a870d03bd1da607287d085630c3c15847678d1608623a4c97b223625f23a0cb870a6e2e2a389ccc122363312148c6810cf21a1c34682908e170df4905470995960d9c5d146fd97560d9c56946f98b063a0233fc52b2169190635586408c731a84870419d835e0672088c0310221093607c824c838b0a4c0e2462581ca21422f0c305056516c601d889483f315340fc459986aa079a0e4c1c92275044600e81108b27049c95045738d761892235c57508c9110e2b892d4887f0c648b844398daa1232130c26104be0c9c15d87a6882b15d42e043d98cfe1c220ecc3d903b210f421c8efe87b341bc82e843f1e010e962298854873f0f7429b895a871f152c5d6412d873e36a204ec09d24d1041e2c2881081ab15ec86f409d820e2b9404e8acf0ae62be40838ae5013a0354567409d825a0274083844315c902760838ae515f2027435d841515b61a5c2c18ecd21fe187c22a8aa2813b0f644848af9082a164c04e90e90fea48dc92187fd0e8a0e3c56d84c30212) (q (ReplayFast.packedGroup 6 0x1c36110837b87a6189a1a3c0db06f501be386834700dd0d0e3408342860f14dc18341118066044222fc6bd08bd21c615c86ed056d1de601f8778851303bc14441ff84d207fa163c0bf0d29082e163820a905321c481c46279106189c41449b395662a0c4ab8a5890e34bd4438853b146126be45986651b4d269636a848a815f02bc02e8490933307940d1498f95860d9c5cd491d923a46ba37bc6f713a60da453746f786de1bda4c2cacb06d63012178c3d305e1260e4bd8b6f152525ee1b28e1492f330641b58ae092bb1c5c5b483671519256e602877117f1255e3179234929702748868a8e9237026c24049138c8633ac0d1490f83a634aa482cbc7013911ae1578d3483f707ec23548e9928a14dc49f48e7957e14b456648bf8a5a329a44bc5370a5a2b22448cc9509ad21f65738537158521ce34d869d167d216e44b8856902f0afc40b470f9f221c3a427cae10a6e2af2401c36706d62daa2cbd05f0b2d1a6634c880282471a24091850290930dbc1b48a76908f431c55f481996a214dc59a480d901a0da41b389c8901b27941b78a52827f04fc32044a58f7a07ce53b836913b5032e06580c9019a07cc1ca855e810b02140e284a51399200e34d869d16811ffe3ca87968f0b1e143f247f994ca0d9c58847e593c20da453e45098a120e523ebc57f25691f3e22f86c08f97499c56e47c197f214e45ef47bd86ce0dbc4fd47b792560dbc4a3416382c605a41d747399b1a1ce23d0c05700b606a2243c48703510cae0a0832a868b20147d583448f2f27741b48a788f2b0dbc1b389fc8f172acc04e845b15b91e161b788488f0741442bf884e8d6f1adc3fa92370eba3b4c192478186ce25823a9c0db01920c323a4c7bd12991ce639c825e8a4b2244292400f8a76003a091c123115d1d0e1fa919a85c31514170473b950e0d94538473985a60aca394cb930a622e52392c12125d114fe4ab8a8685ef0bdc601852d17ed121629f84848e2f0d941b58a768e2707ec232470fa2be32b22cec4c30b39078e0f183ae8e0f152468d46ff8dfe0d9c1b7891a8dff24dc1b489168da3249c4a1468f819247d22d8c6930d7612f4347415782de055c1a7459798ce31d2292c9970a6226621a1c68d06861492275c5a7039a15a2205c2b30b620ad211fc025047d0ed609383b4870b16142cb43458b2242aa16dc31b08150a461c480e084c313142c04187a3c62d1c69581d3102904d648183450522061c1308527024e1a5409a86850fe1098687487f319360b6c130837d070a1584476875284c32df45c085c70d2e098216dcaff11da2c9c87487f319362c9447583690c562c044f441878522061c1a2890309d60b6c1be91130c560da41b38b01139d0b6e1a28903052213ac87487f319362df45ba8b7b03de1bfc1b88d6f101a15842bf8b7716f215c467d818f135a34ac1838b731b960b6a148c11312060d1427586d106fa09cc148852700050a4634e81f701ce15fc101829106ce0bcc54b46d183ee1b441b886ff960a0b6a368c6d11ade15fc40a45dd8ae233ea249c0b10afa06921a2cb8509d6124c16f834506ce2a942ee8527024e10122eec37d0dfd0d1616f84eb09262df453583450a4e1c1c202c135016210121a2d1050ffa1d1434e85dd16f21c1c25e88af07a60d146b54707822e0d143e645dd8bba044c5bd45dd8b0616ba249cb851206124c1b38aa514ae0df42ee86ff9be602722eec52700062452249c2df12062df45ba8b8315fe29ac3518313220a1fd43f985dd16f21bfc293852d0e062ddc2c884928dff45141798cd716e60f4c4148459170218bc8d645dda48612cc36b86530bba0f4c1ee873d16e6045c17846d18a4e1c0c001c0031d750bc62be82f089e30874147426184c229aa275ca5706ce2bfa23dc27d135d10162bd8cdd09d6130496742519e42410c23d903c826b15ec66e84eb09e2130425f8405026a0164128464f8f520ec2198c367066104d609a84048c63344c69743b596560ed22efd1b9153d0bbe177895c8baf0acc15b80f581ea0c3a1e4c6890d1a0f220dbc1cb20ad044e2bd838b024e15240f885bb0226068a000c001036d085e00082168b5b000448744c9800213220d8c001036116a60008e0c8b1b00042eb45818002193a2afc001219d0db6000836c876b00041da455b800245b2281c001163113e600087ce89ef00043c044b980021e5a243c0011e050a8e00082a2850b0004142447180024b4a218c00125910fa60008dc687cb000440c41e5800207921ecc0010fad0f4600090cc81c300040704037800200da1dbc00121110e7622d906087232f542318bd8870b0d9c54f437b80020374706434784f20b9c6e54345845625721a0c6690e290cc61b789ee860f0f741cf86630cca1f042ef42ff8ff6239c1d842f3a22e2cea178c0b11052069c22c855a85bf0b7c16d42ef86ce24ea16fc36906ce273a16dc9ef06de29aa167c36701390aee88b8cda85230d9c54c427386ce2a82138cc3518563112133c3dd17ad098613d895c84a34b340d441dd87d221f2027c0010162006417f83070afa34bc0d3804f255a11a40ee80312599083607d8d7883d310ec7fe40038afe124a000c0030001077e29885808377099c6734185848e121a001c185000506d62c182ce83170c5c122837b0661057e0fd815e830b1534682878482bf) (ReplayFast.packedGroup 6 0x47bc1ce8c10840f44e41eb8266838f1a74230801321b6071c35a87f5228a0dac1b289150a32081c2ab860d108e161c29b8a748b0f245455c845b1ba2184443e4519955214dc55642078d3a1ad43fa87bb0a3214dc10389788a330d941b58a6e838f118400990db17c61a740e386b50aae183486d8be30fe6161c29b8a8b0a32306a2c3c7fb0e56436c2c341c78d3a071c35a85c70fea1eec2c085370e2a2fa22c0d143150915662e584b3219511862c0846106d615622c0c88508c2004c2ef836506d6160453645df86ca0dac86d8a6e8b031a7417987168a33172c86584b3181d118634e86b30fea48dc3f984610026146418b85570a9212cc93386d70b96200c306890307aa2a0c1b38b5e8a933c64544414b8ff61cac3fa92370eba1a4408b8121024a137c26c90d707a612bc33485490d7615c40a585030bda0884119831d0b023c1c49c8a8e8a932a244708f070a061e8a28cd0db260d1186009895d0d3a1acc3fa87bb0be10cbe86d801281ff03fc29c8533156d03fe54d852d1531004e19780ff002614641c5851908c214b429c8789153514661e785190e86177a28cc53b0a662b2226dcb750a662e4a07fc519002603fc44c84db12ae285a26dc0ff0026152428c8801065e226446981f11a5e045c46c84b1082e136a46cc95715a1235e34e86b50fe6326c482806f1295234e4ab8ac2900303fc00985490a320cbc44c869d0d6a1fcc64d87f5246e26cc469895715a2200456148d38a9a0d5c30689050912252c316904e91331e24051450d8a1a225e2f588548a1b02c4149801910aa0b342864633825a2aea28cc6330a921462400d0bf154918ce319801301fe0dac306836514fa1a7435a87fb0dc226240968ae28c6722140094631912621fc15c454980260e2c19780ff0a92156634e836512f604b453a454980260e463a180a2802703fc009839106d61524565852d1579152634e86b50fea45143dd85c72272425c1e9822108c214b438a8aab0c4e46ca230cab70a662a643c483cf912e2adc2988aba87232574009869d01fe1ad43fa836b1b5e088421183d3228a171c1b280850c4e25ca197c36b01fd04b60968d188227466c30c4013810a03fc00985270d3a1ad43f98c9b024e044c05a83d322720cba009c11301fe1a7435a87f31936004c197c36b13be2b2a009c1270d3a1ad43fa91450f76270c21183d306d6466c03989710026430a165c6d3059508c619188d081ff03fc34e86b50fea48dc118838b07220f3c23085490aee07c40d181a9071611840428ceb01361d6c34e8d2f03b60cbc2ac8bd914862f9a2acd237096242f42ac8ece865f0cbc74445598b860c5c3f545498d3a1ad43fa9237022e1dc47388bd9150e0f4c1ea836f17ce215450543cf8aee07c42a68913022e1dc429f439187164c1a1c7c37d1be50e2e2bb81f1024e15241c781a3016a33ac1ff91a9079d08c634e86b50fea490c3dd80ff03e208c41c585590c660e4469780848723118491b83910c6118ce07f857703e21a7435a87f50f76490c118838b0ab2068c675854d0c85156634e86b50fea451491b87bb022e256c3b885c71bf623441ee8be70e1a27f21c5c0ff0d3a1ad43fa87bb248608c45fc869d0d6a1fd43dd88d1246e25dc54242318aee07c41c581270a92370c25781a3016a05fc1e98dfb18221f5c2ac40ff81fe0bdc11885198a9e0d5c82342318a3203fc983853f0962183431984b1151e0c5c11846338c1a0c4c1b3823116d5161e3088bfd12ea18349018bfa8a3303fc28c85868c632fe46028bdf217e2faa1c8d2370f7618c44d783908c632f949148bd68b0f1a7417b86b30fea2fdc6018c190962171c4008b668a331a7407f851905ee021435987f5228a270c0588bf9180a12c458b451981fe0bdc4ae869d0d661fd491b87bb11a22774191836716c21acc3fa923705e61dc45f340ff8d3a03fc8428ec323360f4c28087bb248637ec31840ff824e1a7435987f52486161c66e80b507a6108c318851901460fe407f8b708a331a7435987f52486049c2c38cdd016a0f4c21186310a323062318d1fb0e862fac60c8c051b4630422c3c54b0d3a14642c380a3183e186e31791148b0f2f745048c188a3315ec3498519014603fc1fc8c6b22cd146634e86b30ffa1d140938519026a282460290a50b0a18c228cc69d0d661ff43a287f5248615ec0938519141242b4602451997b22f7c5ea85850a3222645ed40ff8d3a1acc3fe87450ff61b843fa875b11a6186c46d8be711b22fbc07f90ff0cb219742d985870c65186e2bd81270d3a16cc0eb81a90136120423f83d308b6459c0398a89095e3054721861b2229234e46988d717c216cc32c85af0cba06cc41786338c6645a2504c69d0d661fd43dd857b0b8e44e491483d322ce12bc0428e43233a2a0a501c3d3022e02d24feca8706de282a18bc313062d27b61b7809c87e30fc4051420d80320834441481784d6205a4f4c85505464ab24efd17f15c125ce53782f314d925c654f9229155917c66fd83d30b8e1a744b885f112e609ec5458a83073e2a124b9c97505e625ca4b8c5c712e209ec9158a8292e325cc9148970939b44c43e48229139927765438a8308c62a124bbc22b064625d43b88976927324e480189c093932f0c1798b8c920b2414782480390062a3a18bc31714d1270e6d785c70846))) (q (ReplayFast.packedGroup 6 0xc4c35987f321ca209c3fe87450ff61b843fa92370eb61d7431183df09a60c9411185b30cba19642d78a5d036620bc165483399621aac657462389be0c8c7e28fe1048e151464845df8c1a1c5a2ebc32f0aae004c3bb869100ee0be428b869d0d661fcc87288051a52221435987f50eb6004c28b88310bae188c30685bf0bbd188e30b84890b22113c4128f1104da3fb22ebc3d30d661fd48a2923709ae499c33485d718aa35944c386228baf0f4c35987f5246e137c3ad83230bae185c2278fe8865f004c3bb869100ee155c17c85170d3a1acc3f990e5100a34a41cb88850d3a1acc3fa829306260cbc1e985ed0b86174441987ea865f1a7435987f5246e0cbc31948338d3a1acc3fd872b10a212cc41948519976099c65c46338c66315a197c69d0d661fd491b87fd0e8a1fec395875b1066137c933811b196632ec1338cb90c1a30ec2d7832f239e1202419cc7b0df231c2402c683001a17b41b888312382065490c9253086911ae381860d08d614dc38b48038baa140c055862890030d9c30e47f7910a1e123ebc36713ed1dde03b836f00ee221434e87850d6a1ddc937461ba4de1a7430d476986de49ba299c69d0d661fec395876880ef1a7404e88850d6a1fec3708077083b467c55940778d3a221400987d70d6a1fec370878b013a0e5c8cf869d0d6a1ff43a287fb0e561c843fa875b05262b9c3fb85d10c1a17b42998aa507a616bc222832f0902162c03b841c8f971f2c56147f784ce2bca3c5c517013a1a446948b6d0d060be42f6800d0d6a20c41b887f30a46326c67b878a8faf221434e809d0d6a1fec3c286e1233d1f062938d048f7327441b48a6c8f63027488287fb0f2e1cac13347a38a4e3452204c40913b11e0e34b861a8eef35848cf476984ce1e522ebc60d0b7d126e24d806a8b7f16fc1738d188b7f0ae404d91ed090114ce573853b15491446288853b2371070e0e187688a232b242998a9e895b113c2a742579b1a095c2eb41e58d5e087c14381e50a2205e41a941e58b7e12b40f2471b8a72499a0a9c8950eee0b9c1598d8d02a64a8c38d474d8a6e28ca158c0970126031406882b0854f0bac153472997822e742948baa81e71d34079446b88d62eea38dc6a912c225a44b287e10a6e1fda235c6ab1779015e02b846a8e2f2e5c5cc8b9b0d562c0a386c96112ca0e7c4af46dd96ae2cdc5a98307165d1b6e4e48b988d57350438d92028d5325b44b5898912d11a9e7e08c808d0312cc5a646538ca62d0c3528b5a8ca71a9c3548ca88c7b14944dd89ab0a52268a2a3c5470c2d16363c1911a84e316341384633a4ce312a2fcc5c50bf11876394852d0a6e2e822f8c82f0b1203022efcc490df2311a059d2cf016603248844591990a320a268c4ad09a116362c68c8107aa0f6c62f458d87ae0f6c62645878d021a346cf458187ae0f6c51344858d7a1aec00688cd09091566355858d0c1106b60d681af04ca460419443938726098401b45419e8210ec7a1451990a20ec2286c5d50bd910be7bc842f1db1142649989292316249227dc6fb1a9a0ec20a9ce4b1fe6054c7e3405d80ba101a0f4c1e91dd112162488d2488c30b8c28441e983d23ffa217c43b1ef5105e81f8e531ded0f9682590430c3a403a1dec0df23f9003e620800f18650d162a08344873b0ffc094807282471b6c1fc812287171eec8a28dfb23ce46b21a0c191006d01ae03583bd09f61b72197c53b0b661ec48454317a1b60e2a037c06f1065004e009831714aa0d9c57e431786d60d9452942f18cd21372103c5370b65004e009873e838f0d04329414b8cb216cc2d7865d105e0b0c0d99168825b14b4179406f846a0002009c0850296071c0098317090a0cbc037812d0a86164495a412d8d3a0dac1b28a6f14fa04b453a406f8d3a1ad43fa836b0fe6326c91b806f03e234bc46b81170c1a081c8868ac2840f443456e8207154901be34e86b50fea0dac9219237073a0f94037841715aa2b8c259860d122a435c933811705e1105e34e836b07ca04b629b812c87cb2b9c7a48adc873b2b0c0378abf0c1a2454319432f910a021418bc1c70d3a10bc4ae414b810a004c197814b0a861a741f286b48297071c2be831713ce052c00981c7065e0c5c2308485073a18345f183570a19052e34e8013038e0c5c23086b50ffa1d143fa9237016215f4293928d029634bc0eb81e103da14642d98c0f082e499a28cc0b1111606442688d9b046627a2230c485260d0f962308982862f004c0e3869d062e0f92267c5c722721c34468439d8d3a1ad43f9839d00de304c7a48c1a862f1a7435a87f5228a0c5c4ae85c72272270c26787ea87cb436c2c08bf8865f02144428013038e1a7486d83e5065e1ad43fa8519183230447a48bf88a331eec20b8dfa87cb150c4b3432f8b3a366444583e50032088434e86b50fea1eec468895c84cf172c31e89c0840f14e486b41c7840e071c009869d0d6a1fcc64d854303e215dc2dd857f0f71081e0e3832f00261a74103878901461ad42a187f5246e4514133846117fa2f845f78275182911863f98c9b0fae476a1cec39d17f9099e40285910986099c7d58ef4873b2a4c60a85591845099e402898323e6200a103c1c7065e1a741038beb17ca22cc3c48bd4840f071c2bb81f1065e004c2a1869d0f1210041038bf90f822f7c1ea85bb0b22) (q (ReplayFast.packedGroup 6 0x8bc1e5401780c2174410085ed0c1a182c03b8017239a1ab443880590592100c15983bf014a0c3c02a825b0c1104361b384db0a5a4aca04bc6bb111a12f42ad408d8c0a0d0a030c1b300c20fd42094061840206cc03b801703ca018410081e500ee005c12b81b30562025c293808d0aae04341fb83e7086205142638139031a0a0a0a2c3f707ce10c41f48503043e0a1c224817882731abc0a284c723ed043663482f706d60ba204bc1e5040206cc03b8017012e01862f682b104ae1a0c59685ed0baa19f4345868900c2140c09c828306a6066c38082b6812f01dc0f28201002e06cc1fb82b1012e175410b8502812f06cc1fb83e7002e01dc0f28201011a0ac4218855705f212243488097039211242aa810d07d206c4392859f03c207b447e84d0821b06cc10084490392025c0f28077002e095c1fb83e7011a0f4c15884310aae1ae43fa9237043e0a1c0bc81530d96499c0868c0082f3050428e81791d61085e33e868b0d121ce409c828306a649d413e41e58c2206ca09ec1450431023644c808d024e151a046c20104f2005c44c821700ee023429392b50afe1a5c35a87f3193604f44c1408d911215dc0f2808c827b36ac64491a7117e1642046c2570bda175433e868b0d1201842818121027204f4046427d8e020aca030c0ab024a018212bc2570e71085e03b889904f2153495a857f1306396c39f41e589120d148c281410d5e0fdc1f388890862153434885e70892148410b825703c909e644c8616840301dc04241b3910a185a086c4d706ca1a02046c3530e0249b4159407780ee1834046410586aa464a046c0770e86005c03b815f0596023418b8371020a0b9c2ab810d04020f4c18686970d661fd43fd87f3246e1b8464d81b284030d542f684830cfa175416d86290126200a0d9c6970402499c85e889119ee324a086c3550d2215143578141036609f40e44105802e0c5c04682cb06aa01dc0af82ab056609e4082929321ee114c2278697021a38cc292410d8d6604343fa9233228a04548da8748862f1df400b430d98d218741b382e98e96239a100c5910cb6263a046c2cb002e01dc0af8201070e0ba4046838e85d307bc1aa85450366021c18683b284033f3c10082e7011a0c5a165c61100ed0aae23582b284fb1a24341876684030d5495c9101081d072622985ec812f113c2f6407780ee149c00b81c90146341410083031c621efc16583ff07da025c04982ab08e200c4197420180ee149c0518d05002e05f4007866703de0a6a0e4c0770a4e005c0e4857b0b32049c0f782c7034505f61aa812703de0a041e1817c839301dc00b81c905720e0c28b80ab01120b2a0e4c077002e0e0c33388290e060b2c1aa8fcf04fa0f0c8a082e880ef01dc00b80a304020f8c1818e310f7e0ca40e4432f900600dc1478616812f38c418187bf012e185a0e4c355024e07bc06a81c902e50ca671883ed07fe1a4435d8111111a12f4401855b0c2d04a62bd801d02524b3a140c57b2251099600683a303290806051807705ce005c193869107c60c0c71887bf07a6473485d82010c52026c35890e90fea1d6c91b83591aca0cba100c2930d2207dc6948b6d0742117c376833f0836003429180110402456c23b871104ca18dc194835105010f8e051807705ce0c5e3c28d65043b1da404e4097856e025c2e885ed0d5a1a4419e83ed086218a494985b105f2004418b821c8793168441a856485931ab48e68403077e4a4c4478608851f0c6425d421b8d5a45042da828f051a0f8c278821b01be0b244fc8513079111ae286870087bf169c2558660871f1a5c35987fb0dc2088e111878480ef01dc8c9438386aa478a0bbc14102ed0c5e27086c0811b18741b4808c8597149c61681b383de0d540bd407786aa005e03b8017072219bc3fc80ad9d66467a00bc077002e221433787f90f0602b4306874b1031005e00986910aee22640fb855703661b0428b82f90d0600342f684611d9620c468281950a460e841bf9253107e024424c81ad086a005c90441b3901a01de03b81b3062e0e44165432f813a12041b38b8c85970b2c3a443178aae06cc03b832f05971a7435a87fb0dc2195c18b860d05950cbe442832e86b3003c2408632865f26844e28993136243ec4dc4317862e0d9c04e8359071d0c5e8cf896a8597045440986a88447088c1b3836f0f2a26244ff4223813a26243cb41b38366149c6828012836722642bb869d0d221acc3f990e50366155c00982f903ee1b0428b8683001a17b41b884611d961e2c4188d05062647040ca852307420dfc19983a3107e024424c81af086a005e2f7801683671bfc03bc69d00ee06cc009822305960c5c1c1851705f21ad43f990e5065d0e0e3a1836f0e6e14c429d90db143d0c5e16580130366221403b869d0d661fcc87283170a2e0be4197c80507950c5e1b7861b0f090b2e47681b284470c5c0d9c88500ee1a7434887770aae004c17c85170366088c35a87f321ca2014694836708d5088e44285570366149c009807706263414007860d04460d9c2ef42238a6e330c6598fa5197d06ce44280770bae17b42e881b306ce1c5a0d9c69d0d661fd403b83130eee175c2f685c30fd6174434886890aae0be400985170fe64394402867d07062214718832f1a5212cc41981b318aa1aac62941b3896e12d425884b30d3a) (ReplayFast.packedGroup 6 0x1bec01880352212101c41e81d882eb05d40fa4045a1721ed402241758cf60034250860882a711a44458edd12a633ac2a7819902e9015603c81530d2e1acc3fa87bb00aa061c37f405591a202741b78054830f176c432822b0f61054e2ed86971ace054a089c12508dd039e40083ce80f301e410f804880f307dc02484150406149c2bf811300f21ae43fa87bb06de039c468926e81cf176c46f80e704ad044e0588b05004e2c0203cc1f70092105429386970d661fd43dd8203115a15f404e8187071637ec41e862b07a6073433082190fd9012600182210092149c08980791af6198c35a87f50e7a280c3b940798226012403c8367038e1d02089c00304421a5c84b85c701390126001822100921ae43fa87bb0bca090c1e985db0225090e00182210bb61ae43fa82431d1a198c1b387bb11a21b6a122c0351d05090e001816184421ae43fa87bb014b234404e40798bb6012403c406b839a0d1a024c5db0092000c13c879310ba0c14476924900d60ef43d48b0106da0352024c65704fa0c14001924904420dc405285db0d2e44148478ebb0fea1fcc24f87bb0eba43944688161013a1b7418991c11e0e434484b85e5104e0ccc1228243009204042e486470faa46ac369838111fe0bcc47840a584fa0c1492480030bb636642bb81f70f421b3c0528b0107b2205213ec5db04f308e4001426194ea14dc537425b8c560e2a10fc5db043d095e1b389e4843f07ec30c421989460f4210bc3db0e3506ce01981b284231a6c096420187ba13720f6c737081107962ec828e83bb12fc0ee41b3805e09820cdc577133105f63f78486820f1a840834131834a06a408587a880d702941404055a1a2293a001c003002e44143fa87bb00aa05f403581e50262066c88287fb0dc21fd43dd81c7233e48cc1b3822b0bca1cf41e98117016a01cc29386f9176504c60f291050fea1eec3a48131038e06ca0f2d1050fea1eec1b389650fb62ef2035d28b220a1fec370836700d504c693091050ffa1d143fd87210fea1d6c3dd813106ce1d245c1822b212a17920e3d1050fea1a5c0c583670e1a3a3c5cc419b833606ce1b3822b036323445c6419ba20a1fec3708993233e26420c5c7bb036105864db8991060e267a001c003220a1fec370805502fa02740b0841d220a1fd43dd8dfb07a61fec3709229233e466c5524161a20a1fec3708161083905f602a801700f1015602a830524920dc486a41799c3e23aa0b0d19f15ce0c1c561400380aa000c00b91050ff61b840a28aed02b7467c04e4145860a041203cc15f0c3101ae8cf8bc28007000c88287f31936005c5308ae100d6436c53b870b159501ae00b800315c201544338863220a1ff43a287fb0dc20e5c427806b02962bb2035ca61220a1fcc64d83050bc249241b889ad1d761584905857f15ae17745654003802e2abc02a8017220a1fd43ad8697000634142a685bf15d9000e2bb81f70bc22c147278371135a20f4001405580f20154035816106de056c383836f220a1ff43a287fb0e421fd43ad87bb02f224a40988145123d05e61b791050fea1eec1b3822b0bca0f5c0a289ee82c301ac02a91050fea1eec03c816102f2062c0be893c831744143fe87450ff61c843fa875b0f76062c4a28131028a24ea0c5d1050fea1eec0bec8dd0139058688287fd0e8a1fec39087f50eb61eec4e8870713b204c44e781458a9605f2098c7d1026101ae88287f500f2005c035836f03660dbc88287f50f760d9c11585e513e60f744f8406ba20a1fd43dd8697028a05840c5893d00d624fa0c5d1050fea0da43dd8db914de0f743dc4161828a44143fa81c70452057c0cd4145a20a1fd43dd869713a2274c48b814502be01aa03cc01721d6005c42440558dfe005c252869700aa0dbc883809c80ab058400b8055094a44143fa875b00f104c629d85af07ae48a42c1858508fa119c22040798af6436c093828103de026c1e181a319d605d42a581310269016611589e080ab05e400b8055220a1edc3fa81b306de24f44a28307127d015600b817900b21a5c88287f500aa01e41b78229212e066c2e1818b155a2aa43078ab305d64724922862b0482272c1c28aaa83170dbc34b91050fea08a40cd87fb0dc21eec035860f15860bac32e4079802e44143fa87bb0d2e1d5c0b0806b873e0f7403385e480ab212488287fd0e8a1fcc87287fb0dc21c843fa92370d2e17bc1cb8055148e28cc4f588451456210c2f8814b149601ac3078a2280d721143a283d50b5e110422284d70b1601e4035818b13f505e60bc80170e0e071e88287f50f6e06cc1b7893f127a1f0488b41b38f76248448b892303630f740e3419b8f760dbc0cd85e482f31c1c00b91050fea1eec0bc884906de36e40af819b8336428c554419ba436206a0bcd0eb220a1fd40af8178831b0f742f241798f7605e40a28a1b0a72377a0bcc9d3143a08ac2c085e4828b0f744a485e50456273a02cc0590af6005c86d8127050207bc0d183c319d605d42a58614827314ec2d7405982721a5c00b81451ace01640a9c15300db019c036853711d20dbc49141538bca343c42391050fea0dbc39e84d5146901b60338229045601b20a2c6ff101a1ec41b7853324dd04e600b87890c2901de17183b080c308443304059909e0dbc02ac74d148d005e03082010ba217b430680170c62))))) (q (q (q (ReplayFast.packedGroup 6 0x2c246a087fb0dc2467c5de4317971622c45bd85eb00de40f41ea9300862708ac4b240e586d62d9a03fc0e51aaa01fa186c62f000d0c0e5a5801685ff06dc46842f985b24484159401b805a006c31042f79cda0272178c1f1110d0ade2e985ec81a30344069865485131a44430422d90ca24d448c822d12b106ce1658dec8323350c0118e0282c315f40c840598fca058488287f3193629f402c8add1b56255447591950afe29945738ad1036642e41954161a20a1fd491b8161056e2b0c02c81750c1a2a9429c87cb07aa012455941b382c21a448478371001a34a202cc1610d2201645b68ae680b30adc561853702c2016400b85ab0f0a1ae43fa914510ea08cc11a84c9013a1aec348811102ae0e1456882890afe4b8422c8fab20a22bcc30681b30bfa146a144c2b71586095e29b8e8082c30adc561816115a214b457685050fea48dc7dc8ab30d360a220b0c16115ce095c4c14161856e2b0c29b8aed060e1ae455987f5228a058417883d3013a171c313878485e30adc56185371fc62bb20b0c2b7158614dc0b08aec856f44143fe874505e20adc573853121590bc686d8ad085d744e404e42b78e0e493202cd1050fea45143dd8697013a0adc57688d1099e016215bc0490f090a268a287bb013a133c3f24229928208a44ea421989562832106c77b05121d420f0c4eb0b3d06261e7818883870a840e141ad8a0e0ada0c8c0b10821042e26483c5006d03761e9855c809f06b41bf40498d2202c40248d2f0926042c84d855704321ea406e848480930bac058857d03c2366c42a8da111c60fac17881a7009e08cc0ab819100923d3406f8dcb07e203ea027c04f04190bc61f8885507d615f4471812105d6055c10640498092123c1a042eb912e0bac2be8691016207bc69784930216044c28187cf0bd90bae04c92ac8127024c5e642e98bc61ccc17840a183ee15dc18f87a10d9d024e1b38af4802b1a843179188800f16143c88638800b12742f98007014200540028a370831009e1ec8093004d0b6e2a8859e85970b2c43c42378f4208da165c2cb10d245bc4f142cb937e21a4526423b804208bc10dc89301120334891848483cb3d7c04e41b78442000a0c3ca9b06ce2dda0abc235046600da05fd24b129d02ae0c387c9151a089c50840119466266c55e400182a61ab447681530022049c10d85db0476149c35c87f50f76366405581b700020f4c0f240018af613bc000868d017e09640ab81a2836f0044093857b01ba06dc435800d079508ee30784048437176c11c8003010907962f28dfb0442027400180b986d608ac4be401191da432410d8b2b0af6176c471815303ca02e43f882cb0c1e003495687e30476065419c833b00210b2e16586030cc2459c19f887f0b260652165d0b90bb607942bd88e30c1219249618033076907963498035087e09640f292c32172192430441e5801a4ab48a081e4843715ec34985db0d0a1a341fd88e302a60edc12c82cb1016086a165c3cd0e5d086e1fd857b11c60edc3428693255a086c0f2c23903c90b261b59084858f0f5c32c884d0bc9096e2ba825b0cc10aa61548238856f180421940c981b60324187427f81be09fa07dc0fb061d0ac61db84ec83d712ac0f542ab8d86187a037c28d0af6049c037428f851a21c209ec6af086204f401b428d8baa08cc2f642878d120cf41db42838b06438c86b427d8afe4312130c577024e0fe447242578a863412109c4bd0d761a4c8a982128487161410fc5af1a12322210cc57d0acd08261f583fd0861080e84980be83eb08ac54040a9815203f202cc1f500b224c20fac229045a25320f1c6d1124e08a44eb41478712051c1a441dd8a823b520e6c38903c5071e1ed8aa8833b12c42958da6831f063c4f1836914fd063e1b7885e822707bc089418995d2260456241878bb627320bacea90139014e449808900a61242094c893092102ae0558128805f006c017840709c9054e0228012826b101c02e846e821314dc7928f3104c1032e22586088173077423840499f3a4422022c049008a10340f780b9008a01243f888ed213a00340938281067e082205cc0490afa011409381a3036e1a5c05f82c709de149c1e98423043901e630c8613084a115a030c2290dfd01160f780492192012402280b10afa069403081cb135a34ac6e5406180920114058806100f2176c05c852701ce032c1d582fd059a21b476392ac819702c42be81a51a5e053c065830305fa427467985210a3e073425384f8817302c41498619074a10dc05c855500da426a065cdcb0032083c4a840b9889e2152036cd07066e34c2030c0b10afa06941828b05135a372a022c04903de4324022821d0f0a01841b880b880c301e40228785043a018403687f5220901b62ed87bb00da2342030c6b90c5e0bfa02acc3701c101160658371008a18ac847404580c2012484e80cb03a604242be80dd00aa044c2ed860f008a04d46a640458afa33cc08980448197012403c806101b60a3406e805502264924065865f0afa33cc2ed860f008a1bec09ac0352586101c2454045808a1822065c3af03560e5c2a886b10b3a110c0c780e7029e05940b18db11b16375c6838e8b1c820d8c0c4872303390186024807900aa176c41c80cb026a34ac0304135822642742be83af2492157c324860f0eda04d40a9804502ea) (ReplayFast.packedGroup 6 0x1fa45a44037824a0484169802510821afc34886710d2619dc149877f01ea09fc0a4890b04b200dc7378169029e170436381c7005201b421084571a060624151833703c2345c51683350dc9071e21b811e805309cc0148b85220a1fd43dd81e51bf60f4c34b914505be133c0e391670d0a0f2a139c029170a07942e3869704f60bba014c1e5170a09cc44280ad005103a607482a105e90ade29c83848213397408482b685770cac4ae8e5d060e0a5a15bce5d12ba0aec7f183d310aa0a5e14b83168557153422b40e78a4e059427680e684ab0abc00141958f26000a03bc2d700ed034e0ca92530665033e06780d30b4d06f60de83628423224c18f420d85ba39f432a41758d721fec3708af302ea1962086c2ab159903961f682b680af0dac4ed89d313aa08444e8401ba2a2095200ac60d071a0054086838d06ce18341c6801b0c16005488287f5246e1ff42be80490d220dbc1c783310dee27d43b890bd022e0f4c33f8e31041a039200dc0150c1a0e3434891050fea48dc3fe801706ce006c5b98b8717121dc408b836b16be07bc33f80e51a5224240e5838280370e3488287f50eba005c1108367002a18342e886ad246e0c0c192836b00ae182c00d4057a20a1fd491b83670d221ff43a287fb0dc2015c3438347172634a485680e4868f1a441d090bf11360d1a1d0c691114a0d1e0a58d2901c9015e1b78367068e045c88287f5002e0d9c3fe87450ff61b8491b83a111362d740a581ef06aa0394455805723c50e8634890bf07aa22a44fa84d7070208cc2d68680868f44143fd86e104250c0e1c691050fea0d9c00a860d0ff61b8491b866d0c16006c19084d90427467c5cc401b97362ea485f8028802b183400a80a30ba20c0c1c6910506ce1fec370801b00df17ac037401b8036208c4644015871a182c88285d106060d9c35687f31936084c1b7834713ea27fc00a8a00873f0d54042439b815a01621c7c04901090e3688283890c1601621c4c7fb0dc2056a1c3c5371cb90e1629d9300870308d46f38016846f13141e388ee841b07dc69481a315b208da045c08b0419052e045814a86db022c24d412f811604ba1b4c08b1da10d8e045878686b3022c89a4345868a39ca158c4ab0775097e81e85eb1fad03de1cd825e819b033407b848484030f7411582b10cd619b42f18eed040107ae2a284b903d642621a8cc51189a1e6462e41c790560f5c0e3434d9e2a02721a4cadd06ce2ed21a3c36f0fad048e6cd812306050a6614c829d054238b214ccde5053237a21a2c0231aa107fe19381fe86870d0442c43158eaa020a153c3670e51089e70580168123172c316870480d707dc2bb81a500d623da047c0b10629022e1a19105011602443fa808f068902460488367110a0702048c885118d022e3fa808b011f4514528834681170d14047884b01160da441b408b8fea1d6c048808b08fe0124429408f8fea0d141b3874f10420a9c41d8227011d0a9e1b3875b0092297444f408f8116023c1534347859e23021a2c8b506ce219a1a1c87b06ce233a18bca8306ca29b214bc36706d62d7a0e2c1c5052e000c14985db04710a5e1b78297052607b418b836914e6160c34b90ff23f629aa18bc8ed052f0a4c1b7910503da1fd41b486f70a6e1eec18b834303820a5c04e4343926e1eac3078a7885230e1c148433d91da0c1419e4341a54e0ae219ed2cd0c9d0cee8a6823c86330c1430c408d86320c6c01b8429011a1562176c54511dd0ba602f805108ad0b2638a8669040106161be8184856308ac1ee83250ebe1d8438e82e885570d9c5d24229855608a456542ab84560aaa083c52f020d080e1ec83b0830f1e8c05ac0e7016a14c419540b5816a054c293818704963264483836f1472080c34a41878a76061c3a1853b030e02d40a980130a4e32844398acb0d6a0dbc3fa8a3b248615ec34a81270a0207bc20684af191e068c8488c4e8557089c51d4203898212fc0ab82aa816b149c05a8355024e15ec1018694816b049c16480850a4e02d41f782ed002e0fd43088233046a0ac2164c2c90a210ac63bf82b0816b02d439d836706d62d8a05ac5270a621a6c125836b183a44fc05a42ed92f214c44c241c384da070a155c7a7002d094e34c86528383016457d4197832e48f435d92cd0d0e460433d834d02d6094c019878f01be03340e0800d05da18dc3ec82aa839719cc35e8ad9046e0abc2b381cb0d7649cc11e80490db1025e3498096867315ac1e443338d7608ec1c6427384e62df2197d25916a90cae125832986ce0c4a125cae91e6a0ca4573824b065e0114195424b95d23cd41948ae706661844125433395d20cbc79a804515c20ca40518ae6865f07b479a8329028a2b9a125c24b15c10ca6574865706510cae3058ae084972b8c868824b07a60cac42a85db00cd0ca634b832901390cae04e85c715d206dc6bd432995ce18bc194424b84962ba2194c6df0d690c5e35c82df1d361bda189ca7501ca0c4c5e0860f0c222eec4b28a0717710c4e1898bc0840707bc10181a282ef15140bb4313977e02b45de40e581ca2f041898b0914ea0dac0f68b670092005c1aa831686270c9c5e0831306522efa189c0a301cb2ee453a832b17820c4c08b80e503de34bc68f4313a20a1fd4189873c86572f045dc8b7b17160f5c53a91050fea1eec18985e48653)) (q (ReplayFast.packedGroup 6 0x934185827906aa019a023cd0300370044002805500361afc34886930c32009411c8047087237fc165800300ae02aa02acea7000a00a400886bf0d221a4c21e843b1d823a5430c854f080200942d584790472011c02a8dff091a0b2c1e08e6f00ba05bc6af8dd31142027a00dc691052608e400d406d808200fc6fa401b8036001403688931a5901b6149801b1a0601566968047800a1a4430c865f0c2a004435f86931bfe39bc02386d50c0a1e742458e231d2a09a43754047800a00a434886750ce21a4c753860908760b4c74a92911b0610041d1877d026a00d427d401b808e0a4c00d82d1000a004435f869300aa360c2e08c2d054a380a02ac067000a00a400886931bda39cc29c849701fd011e149801b0136011c1528dec808f0b4435f8d8302d206a200dce3d053a37fa002c047000a006c1aa8e6e800b0014120807900220b9c348869304c60b6493d84e30c1e015403680750196036c5628ad3013a0624258906d01ae037444182ca81bb1b3413740db845638241b3804c8197006c35f871280eb1a44002807904c6183c036801b0d7e332c389869119921a4c0088ca501920c3465e406d80aa0b9c002824100221a4c34b81870d661fec3d2826f0fea48dc00d8691008a01e4131860f00da07046518c7f06461dc2036c2e700c71a5c68c4055800a01e4131860f0036004417386bf0d261d24389863d00aa1a5c3488045104a18bc4de40558d26004434889a3129e26fc4d589c709620dbc87e8933132a02c416640058196018c00d84370d7e1a4430980250cbe1c4c11c80db089601541aa800480ab006c03180cb0d7e1a44309871301b6112c01282390cbe10dc02a800599e23fd47348e7b1bda09a400240558022018c129806d0036032c35f86910c261c4c06d8693095a149c0128239061201e421b83a302ba05a403a80450d66000c3fa9237248637fc0b6844300a901d63488239059601d46f08df1065a35b206dc6910c26009411c80111d8201f46ff40cb80c6006c00886bf0d2211543898613004a08e406d80dd00361afc38980ca81bb1a4434980671ce601142cb40db86aa39cc03e8dec80c739bc00d86bf0e26006c1aa80110d221a4c031844b1d8206240648367008a1ca2031c01b074601b400886750ce2182431580cb01b6037421b845702c605746e98d031c463a1c6af8d87065a018a06ec693095a3b0206dc60f00220b9c34886930a4e01f416080c901ba115a065c87f08aa3b0400886930cee062407382a68193165c3534079803601b400886bf0d2219d4338869301b6037c18082d305ae184c065911f1d82169c0c48a2d065100de35f84648037006c0368079010a0b4c07a82cd04fe0b4c35f803702f901e60128084803701e421b869101920094379861301ea17bc07181cf1a0639bc7118e3d1a5a0d5c10282c50c4a0c9c00d40e39bfe01e40648025061e07e407186910c2617bc13f86f3086e004433a867100fa03ac32880ca81d724b468381ff1c4d032603c806d01920c2c94886710cf24bfc1a58353029e068203cc08505ae19c433a806d0d7e1a4434980250c26032c2e08109255d01b6075807905aa0b4c08780c906ae009473080fb00da2c82087c6710cf244b2075c3a91cdd01f63488693031218f419a822b0b2e329203cd0d3004a03ea03ac69104720b2c0338ce31b6e05a40ae8120809b2f4c3178bd0803f1a4405e8e60802300440a080750022013400f86710cf20d3c1d189f880eb00440a0801f0c0a0044026867711f201d403c807d06aa33c203ec6bf0d2221fc22a831911260b2c248827880f3007c3028011009a19dc1aa82ed1bda18fc67840758cf2013400880eb003e1814348867700ea01e41aa82ed02e637b418c928880f319e4026801101d601e403e40eb87520e9c5d8407d802201341aa8dc080f30044026807906aa35da03cc0eb007e007c30280c70afe0044026832709e61a4433c81af026642c4377807d086e0c641658e9f23a5019e3488239036500463488079047205ec026801f0d2619dc0878125059609e40228011023e42640fd857f04ae019a092c1911bd9043e34885450c3101e600f81e500f213cc33b86410a8a049203cc1e5008e05ec348813f0a8a06d437d82cd00f202c4087413f83ca0134023801f0cee04fc25c41e5809a1a4418c40538d7e014a0dac04d003e19d43388677027e07aa0c8c4f30d2219dc30c86410a8a053c0c8417b809a1a4401282391bfe05ec165416d8d7e1a443498067002206d43488762817b2c840a9816c809b02f402640c981920d5c34882391bda02ac1168d4906f2398205ec0bd019308fc06440bd8cf202f416a82d31d6102f60f28025028239bc34882391bfe19dc00f86410052434c12488d502a21a4434982cb056e02f427b41e5803e19dc08f842705d9007e348801f0c2501b6338867905aa01b20e7c6910551007e00f84f30d2219c433b861508aa11342908125829a05641a2406d8696004a00fc691004a007c11c812500da00940bdc0450d22129200fc125003e0094348823906ae28547fa8ded04d22472092c01f004a19e487b8eb106aa073a036c2cb1bfd007e012801f00da1514016c6910c29007e16986710cee103c07c801f005a0224131830b02824404170829080db0b4c012806d04c504866b680631a8501b61cf867902f6) (q (ReplayFast.packedGroup 6 0x860108e6e803f39bc00d801f004a05c4017869300361a44338867702b205946cf8d6300fa03243e683ce805f006c349802900420adc016c1651ac5009600d86bf022e06a44498e6f003605c408b801f004a3b0434984d5145a4c02012c693004a28b4980802d0072355a016c4530035009600d84531d3100860b8801a803f39bc00d86bf02e216ea00dc021000a198401f802503a60b8c1ca8677003e006c176802c804b009400f80350cf200ec758802e807700140128e49006a385c15f8cf501da015401684370042195c1cb831505f5009600f80350cf23ac400f801b000a19c433b805b07620eb40b781550a41007e01286bf0cee007c01f8021000a1984255802d08ca0782012c6bf0cee00ec00f8569007e008400286610956060200fc09900420014330802d007e007c15881f907b1007e01080050cc200b400d80350c1e083422c862b007e1a4400f803d008216dc22b83d3026e0fcc15a8103008e00944958ce9125d010601b802c803f00fc01080050cc212ac01a86710cf24a541ef83b103a20d4c1ab801e807b00f4016801b007619dc19c82aa807b00fc01080050cc212ac01686bf0b3e0604232403b80760084016860f007e001433084ab06ed00ee681803b007a00d4023800505661bfa01ec0050d221a4c02f824500a608e201dc021005a006c01a860f007e017410c8005007613f422b804b1c4600d401684370042195c338867904d60afc04086f10eb20bec1cb80bf09ce004a01dc03d008200ec6ab81991a4d017601080050cc1016e34880bc806b00b401f857f00420014330860f08e618ac6c682b31bfe1a446d582ca8037006c681402f86ae398200dc02d0892006c00280210732198200dc02d004210dc32b8691003608e4149802f00823a52017c04b102e388a00dc01b005a10dc01086570096388c6ff829f102d00b60108029005a340c017802d0052340c21e8ea6805f00143308215148100b6681802d007e00840028661035a3b02016c029005a06e4348869308023a52016c029141e3a9c34886930d7e00bc01f8021000a3b0401685b70cc2016c47d8eb5006a1254032805d1bfd0196348824480bb374c0028e5709fa019401f80210cae09b403d808b0de23a1c3ac83d905c60af4054828b1c79016e6e980051cae00fc3488693078204dc89280fd1bfe0f643bc8e86805b1a4c3488ec108f200fc002854f0a16395c6c3802d1d6a0f0409b91251a5a070c6ff402d800a395c010866109e61a4434986bf005e116424a848d005a180c02d8e2303560da202dc03f0956008432580a701c101560028e1704d6392201fc0551b0e00fc0ae8e6e807f00fc76040558256008400286610d2219c433b80551b3e031c02bc6010c29015601f8021000a198402a847300b61bf43488709025618ac02b405b800a0084330869100aa091402d8ec509fe3a9a02dc4a90f8d015601f8021000a1984315869100aa016c02386031b1a02dc159805d0596030427f8e5104da33f202ece0509fe37e202dc12b000a198431586bf0d221a4c02d861500ba019c4d180930d4a171413b8995138e0e2c3e285f709fe3b12033c0050cc218ac095805b0d22185402e86930d2e1acc3fd872b00ce26742e280c109fe17da033c0050d2204ac02d86970cc218ac30a805d025a0014330862b05e2071428480192316263202ec691137e462c3c489b480b70014330862b0d221924307864b0c0600a402d882d137e462c2d489b480b71a4c02b89a3033a271a02bc6710cf2054c1a983712225015601080050cc21a4434980550c1e180c0148047134e26ac4cb89a907b622e202ac03f000a1a443498055134e26ac4a089970d2e0bcc4c5836f0032249202ac005008e36341598dff0d2208a201fc6bf0ce219dc29385b9007e04ac28f807d1bfe149c3388677007e04ac28f86930d7e16e40108005185a183c348866104720914172845705d2014e09d80b1020500fe35f85270b72008400286610d221a4c6c38ec5007e357c01184f309ea30b4753860f0952060c52482451bfd00fe0a78e6e807314b4011402180420014348842b0bde00e4029803f19da38b470784fd00aa3afa01fc053007210ac2f78021000a1a4401f8239081607f468184fd1c46093c02ad1770dd2015404140538042014c0254039800a395c01c802100a7340c1358e228073014c94d820f1186017c02d80390d2208e41498d030d7e124434886931a5a3a54375843700fd014e0028e57007f340c0108e23085600840238dff007e17bc51e91770dd2071c0404047808e014c671826b1bc1014e13681ba808f00146768de904d2383a010c6910c26340c30281c7008e012c010805280ab10dc30c40218c061a440428397047217bc7648ea71bfe0b0c136803f00421ba4378878d0eb2215c0748eb5026e34b2029c6050bde180c0298ea6808f340c7538603009617bc3488619086e011c029c00509fa3b244088e94808f001402382b9026e37fc75a803f10b60082025c0051cad011e02f8148804b001414c8d211a2e0a5468e402184da036200dc06d19f2012c671401193460f744ca400580220014348865f0c31004600286910c2a006c00286910cea19c430c8025008e182468186910472001400880f90112014c010842d1bfe054413c82ca808f00143488619004a0b4c02380f900a6) (ReplayFast.packedGroup 6 0xf4c3b94047800247ec02791050fea02c491b85db022e1cf41108069008e014a034c1ef005a0dac29f87711cb90186115896a809f44143fa87bb014a08848a2809d0002171c022c37b1bf500060358085220a1fd43dd88d1044237ec1e99145000600040e2836f11ba013c3f6400180ba006c88287f50f76234403087f31936490c2ed88df008a0cac1b388eb1d26245c8cb835d00020d7c0fa404580c2021402291050fea1eec4688221000637ec1e9857d09ca00ec12d88150fda341487a830109461f641488163033501860428045220a1fcc64d87f5228a1eec193839700c201a403585c711a2088400186970c5e1b9c3e18cf7235a15fc0df820b08b21b5c25785531202006a035c0610b1d01a60308a0106ce0162033c5630035018688287f506de1eec03080a480cb064c00d404f88b211ec49b40418082436c15d40418aee00b438c403f86362c7a016c1ef005a054c4ae402d83de436c01f8387005900fe0f8832a805b436c0f78e5d12ba44143fa81d7100e15fc0a086af1bbe00a42a2886f0b06006a00cc3d500510046749832a801b009435d86bd003600fc0068019056607bc08283b107660ef44d686f51a4a068c0b285a2801b08bc0f786bd001a068c01f80470d761a0c33d8685004a0594449814d075e0724008890f1b3e010473c4011807e07bc02380b10d06224c0e486bd001a068c0b283af06e2059c06a814d022e009435d867b0d0a073412a8e7523ee193495e83510c7a08040c4400d807e07bc02380b1060a0bf43418685004a06648c0802d112614f40e4800d06aa37bc22880111ccd003656c86bb0d0619ec12e91b7001a42e476386090c2500b68c081990d7619ec342802d02e6187c1aa825501a6367c0ea40478d7a21c456c81a4807f1af40f7803f03de1af435d8025072e04141d883bd224204c437a80b1055a3494023837f009e10d41f0861f0a4647e485b80691afe25fa023c1ef0d7a1aec1d88131055a009408283b306e21e8400d821b02ca068c0bf8ad9236e02ec2058077110a1834765856f1d263ab201fc2af03960692016c6bb23de0992012c1f70aee1c1c0af8065005a00fc138802506aa0e0c0e68255008d00fe032815f0e0e00b4200803f0c3101960af88ad0aee2cb42ab806b112608ba008c2210006193406b822b002100fe01f80a11126117202fc1d908ae00a2002c0050279017600286b080b700141c94055800a156a029c005213501460028572809700141424047800a159a021c005087d01060ea81530e1d00fe0028d28807b191435b403b800a1b0201cc025001200e400981ef0ed601ba01cc013007215ec004802503de049c3d080f31146155c0594039804a0024110802f005209841fc8049101a07b43c291050a761be43fa801b0f061d74039809d022e3c1a004c025002e048c0128017009200bc014800923da0adc35c87f50dee1ff43a287fb0dc21c8491b84d70cca07b43c290ff040e196432e844123ae162c31d80ef06d9002600280131a5207dc5b6867b0d06006c2f683d308be00e419f88151a0a0034303844708c2243c2c880090c1100e629c86e30e3500be051802582a625740178025008a1ef201bc8ed003500d60028e18805f00a40178035032a00e415b8036807307bc06a833d0c3100de0028029005e43a43f98c9b0fea48dc01a80450c32008c3588c5b260209d400d40358162044c3678618805f00b42bb81f7005e045c4558255242e0dc488e8eba805f44143fa875d005a00940228367161606dc783402d800a15dc0fb808f213602c424980af15b208f44384025800a011430c8025013a07cc69480a10d7608ec44980b1003611d4291845b155d009688287f31936092c0f98023800a0c140bc86b10035008620b8028803f18bc04e401b803e006c2a4401f86ca0dac539401b8a1e007c3a583490a1e006c02281450045007e012801f0a1e006c88287f50f760084001822111a232ec65b8c550002062c63740218042143c00d91050fea45143dd8697099e0d32012c021003e143c00d8045028a2b72010c50f0046006a00fc01f0041008e88287f50f76078c46890650149007e012850f003644143fa87bb0fb63c5200dc01b003e00941b38022804b143c1c491048047143c00f8023000a07dc694829b06e5008e28791050ff61b8400f8023233e32c2011c50f220a1fec370801f233e008c74b80b51d01008e00f850f220a1fec370919f231a32dc48687fd0e8a0e5c86d860d0cce052a010c94306ce258a00fc8850691006e5d7836715ad002e0778358800b008c01780210a4e007c00d80050d7e1a4433a86710cee39bc0b581650cc2170422686130a42182403e800b0085008e44e801a80430084760401f803639bc0b88ec11cde006c0b8816502b2008c017844d140a19dc3388d9f02d61afc2dd801f145a286464e4023803639bc0118691047201444618165000a0d040ac80f110ba05ac005802f0ce219e41ec83530049008e737801b02e200bc00d844d005a3b0401181171cde006c35f816b02b20ee4021402d9cde00d400d8171005900d60178e6f003619c433b8527089a05ac0ac8165006e148403e8d42805f006c449801b1cde059401786bf035100be737816b0035007e737801b02d6007a012c01b010e39bc0ac8171000a190c08e8202803f007c2bf862b1b55)))) (q (q (ReplayFast.packedGroup 6 0x1cb4407869f0bf2018c02e86c9003500461b380108003000495e406d80021932026c001009901ae0008fc280d30004038406380020cba030c001017d016e000809280b30004165405180024aba027c001031d012e00080d6808f00043944045800215ba01fc00122d500f60008876807700045d5403980022b4a019c001156900c60008c60805f000454a402d800229fa015c00114cd008e0008ac4803f00045c8401780022c4a00ac0011739004e00088ca802300044b7400f8002253a005c00105ed002600f81c0800b12f400d4003912618fc1a1400180060004004800521b60052004c0030016000400183910036000c008832b03be005c1b390db021a1d2c5d440058002000c3a18038800700440168367062600040088013000600ac88287fb0dc2467c00080030c1a000400880050006008c0168367001208cc2e88381110a01240078029220a1ff43a281390df215fc2c2801b0d7636cc0888ba9063a016a016c0110002004c44281c1000602b401540098c1a0022015c02b110a1a5c35a87fd0e8a1fec370809d072e0d9c3ba8313117a052a015c60d0ccd008e10e80ad0002000c3058784800700140088013072e0004001802f220a1ff43a287fb0dc2005c1b38313008a14dc0158361116e008a015cb11118a44143fe87450ff61b84395802304ce052c3ba402382962f2a002c01306aa001200bd1050ff61b840ad81c0800b004400080050a4e0adc0c380290c1a008c01585710186130c0168049002e055c20f88ee8057000400880050056366c00b8235005900ae0008011000a0adc0148031030e149c01585d307ce08dc8f84031856e00a42ea8227046600b619585370ded00ae00281870002004415b80290c1a008c00980f7215e051c2d281410d5e161c1a74023806200fa002c02d00260044000802300760c6c019801d005600c435d85710ede0444265810b0946012469e80050b4e1d4c0f3403b80260044016803a804700440168013004600ee00d91050ffa1d141cb832b0076018c17385b303ae0eca01dc05906560d9c01d8b9a8047004c008802d000215c4061803d0ba2005430680510052008c00b8047044201641b38b8f17360f5412f40238ae200440618001009208247188d9b0045011e00a91050ffa1d143fd86e1002e0cac32c85af0b6618ac2bf81d70f42023201ec03d022e011c3c2874b0ffd011e2b880c3220a1fcc64d87f5228a012400b8233046a055c19584c9008e01643ba83670b1a2f2a023d1050ae21ff43a287fb0dc216bc2d9865d0afe075c173856303b60eac2368290807b44143fd86e10446012401e8045931e164432c403d802e088488287fb0dc21fd401e81c1013a26240ba403b8a6e44143f98c9b0fea490c91b832721ae3a4c475871f06bd004e009802d910a0002009c0131305008e2f486171102443c0258014802300044428011004a260c0128013815a1cfa008c011220a1fec37080030026467c2c740138b3627b2008c7f70001002e2b686bb165a0006000800b013a0d9c5e1400b801644143fd86e100020e6c1b3919f1789002e000895d0002002c01284a4801700ec008814500150046000801300820c1402e801b0046032401683b106e20042011c01321d21fcc64d8023065500ee00084a4801700044ae4003800200ec2ff8047000616ac022802901460adc0058748808b000c023803b008a14dc3c04045801618443a4400b800600ec35c87fb0ffa1b843a28367103e0dbc32c865d0b6616bc2c4858b0c760dac005403b808a00ec023c3910e9244143fd86e1233e48ca022c001128d00ee0008947000616ac40e88e921d21fec3fe86e10e8a00ec00b80450e9216bc92386ff231a1be42bf8585001a08cc11a81150036250426485d100b63f6c28d860d085217f2022c0030b5623a487487f31936491c01186fe8077012437f402f8c2200ba001d2470006092c01286fe8007491c1b386ff004a0c4a000c0030d0a0f2c00040038002049c01d8001000644143fa87bb115e0f4c6fd80b9013900ee88287f50f7617941e980450001000e88287f50f76000401d8003044217941e98045915e029408b873c808300341e5400182a600ec2ed91050fea1eec91b80450002011c02782c908c60634191804114e1013e023803b052d011e02291050fea48dc3dd804705920f7438a818d0cc60c8c17540478076000c01d91050fea1eec0008221036100060228001220a1fcc64d87f5228a00ec0238697009e01841b28bef19ee0d6c3e1406186ca2fb2027d1050fea0f740c582ea808f0b3c88287f50f7600ec17f4045800244143fd86e1131e056c88287fb0dc200044c783670425000600091050fea48dc022802900ba006c10b8e5c808b1e2401d80010bb60aea000c145000100ee01d8029009e44143fa8047008a0d9c5d390db00c22e641ed8772808b44143fa91450b8e00043dd88d104420112023d1050fea48dc01d80291c52011c02787bb00d6045c118836717320184034807280d744143fa869b009e45143dd80010e7a0d9c2678060808f013c1b38001220a1fd402780470af202c403592cf092200c41e9887104421dca035c0b10af21eec08b873d09220f4c6fd8060808f44143fa9237007600a400d8217228a1eec0008b990d2e133a01dc153000215f405880471a5e069c0cb803a80d3) (q (ReplayFast.packedGroup 5 0x408b800f00a2013c1b3801503de34bc00f800d00da00d41ee89110bf60b9c04d851905720074081400d86ce013c02880250002045c00a81ef1a5e007c08d811900260c4c00883210646003400b86a309e6003c00d860d00b618d41238659044a1f842e685cf0eca04ba00dc05103de003c1cb8033003200f400d81a90136120439387310f661f9c0a5400d80a20d540bb801904bd00060088051009e00941b3800106260034023806b0076438c686400d809e003c1b3800100ae00340368201003e0584005400d80a20094189800d001e012400f804b00b618d434f90c50cb215fc2c187df003600b48a2806708b23744005404b8c1a00cc00c828309be012c3cf83110e8d015e027800f00a200941b38013062600041cb8221006a012400f805700b61834019801909be1e6c91b86e10f5e052a02bc6350d3e431432c857f0b061f7c00d802d0eb6019c22c847f08fa026c1e9828e80730d9c01c404b805a0a2201ec58323be087c02b8018806318bc018403580da08ac0048058800f001c014c52f005100ce29a8028803715c400d402f8ada006a016c4c30035009e35d801a804703c4066400f804e01a2004c009004e0702004c00900ba006a004c009006a00ca004c65708f200b40288009004a092c23c800f00da00bc01485010046012c01e80390986017c031857f25c211643e9847c80c716bc3d787ad246e1b1202fc4270a4e4264477857f236200aa01ec529000d00b6007806d00b60144012824b114e17d42c2804b21b600e2007c049005a017c013805106ca0704012824b007a016c34f863500c601bc038852704fa130c850802b030a003a038c0250496018c037821f0afe4b8422c8091001501be12580390312090a031c6350d3e436c01c8585218900f6012824b005a174401e8023097a436c1ce803922ce018c1f6837d012e00aa01ec1c100660094266803d0eb648dc3068029122a0f5424084df0136045c0f78e2e807b18343ef87af099a092c01e89150295018e08387430051017e013801b0382017602e824b004a014202ec00b0e6a00cc024806d0e6a058401940578c1a016a017c6590fbe1d6c1eb82c70442015c2ed805f005e017421b831880bf0dd4016405d92360ae202bc8090cc61f72029c01f002e145401d40418006013a013c04f00a2000e012830503de0ecc031810524920be44428041001a014c200805d000600a4330859500ae009c30a854f02d2057430084f303ba10bc553814303d23c2c08088f3057e067c0de4003910a000c10840578cc2015c02f406380162c0430781ef0b7a0864443830507660d541b8888500da18ac02d88bb0f8a) (ReplayFast.packedGroup 3 0xffc001860d21b617443df8355018a1a3c0118055209200fc002400d8002000c306800d11260a02006c5eb001a000c30683550082000c00090db00421b54300800b20960f94018929b04a1003600090db0af247ec00683f9134a04a41aa8020801b00048fd80410c31000e006804f0002000c00480250c2e0fd4146805b21b600440688287002613a42938367001e0c4c121803a802715ec0004011809e000c0128001008a00dc00090db007e0b6c83f400d8082184a000c04f00120d9c0068001022e01440278025001e0c4c00a8047007601ac0f78d2f003e16bc12187af00b648dc85e8fb900321834036400d8022))) (q (ReplayFast.packedGroup 2 0x13402940058002003c002853c801f013c000804121b600241b38007862600ec0268006801b000400183550022009c0028043005e003419d8fd7006a0182006c041000600042e8860d001a38c407283ff001e08bc009801186aa0042009d0db000a015404a80cf00c9004600090db007e0b6c824400f8002) (q (ReplayFast.packedGroup 1 0x486d8005007e003490f8367049600ac01488f4800f000c00090db0082001a001c00123f6001400680410006436c005804f0012183403685c706ce) (ReplayFast.packedGroup 0 0xa2013c012800121b6001c01c80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36463 : (runProg 6 (evenMask 217) (s36463,get4 s36463 0) p36463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h63 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,Z7615,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5232 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5617,Z1759,Z1759⟩,⟨(R u116 Z2645 116),(R (R Z6384 u40 40) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4316 u93 93),Z7850,(R Z165 u12 12)⟩,⟨Z1046,(R Z5340 u90 90),Z1046,Z1046⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5777 u124 124),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6572,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4582 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R Z5420 u93 93),Z1217,Z1217⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,⟨Z3385,(R (R Z6864 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z5127 u84 84),Z615,Z615⟩,⟨(R u63 Z1571 63),(R (R Z5528 u93 93) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2402,Z6206,Z2402,Z2402⟩,⟨Z3645,(R (R Z7286 u40 40) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4135 u84 84) u93 93),Z7684,(R u65 Z23 65)⟩,⟨Z864,Z5251,Z864,Z864⟩,⟨Z1794,(R Z5636 u124 124),Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),Z6428,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4382 u93 93),Z270,Z270⟩,⟨Z1088,(R Z5357 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5803 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6626,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R Z5062 u84 84),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,⟨(R u30 Z1294 30),(R Z5441 u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨Z3469,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5154 u84 84),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5552 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2449,(R Z6256 u28 28),Z2449,Z2449⟩,⟨Z3716,Z7399,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4221,(R Z7751 u28 28),(R u1 Z39 1)⟩,⟨Z917,Z5287,Z917,Z917⟩,⟨(R (R Z1839 u40 40) u52 52),Z5690,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2839 63),Z6478,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4407 u93 93) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5378 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z5845 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R Z6674 u40 40) u104 104),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5079 u84 84) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1376,Z5476,Z1376,Z1376⟩,⟨Z2273,Z6112,Z2273,Z2273⟩,⟨Z3512,(R (R Z7147 u40 40) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5183 u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5570 u93 93) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6310 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3782,Z7489,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z87,(R Z4288 u90 90),Z7804,Z87⟩,⟨(R Z967 u84 84),(R Z5321 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5750 u124 124),Z1893,Z1893⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6534 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4440,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5397 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,Z5972,Z2167,Z2167⟩,⟨Z3335,Z6794,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5105 u84 84) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1458,(R Z5511 u93 93),Z1458,Z1458⟩,⟨Z2339,(R (R Z6152 u40 40) u104 104),Z2339,Z2339⟩,⟨Z3569,Z7212,Z3569,Z3569⟩⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z5205 u90 90),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨Z1734,Z5595,Z1734,Z1734⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6350,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3828,Z7542,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,Z7627,(R u1 Z11 1)⟩,⟨(R u1 Z827 1),Z5237,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R Z5621 u117 117),Z1763,Z1763⟩,⟨Z2665,Z6398,Z2665,Z2665⟩⟩,⟨⟨(R Z190 u84 84),Z4332,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1070 u93 93),(R Z5344 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,(R Z5783 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R (R Z6584 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4603,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1228,(R Z5424 u93 93),Z1228,Z1228⟩,⟨Z2221,Z6016,Z2221,Z2221⟩,⟨Z3412,(R (R Z6874 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z623 u14 14),(R Z5138 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1585,(R Z5533 u93 93),Z1585,Z1585⟩,⟨(R u63 Z2409 63),(R (R Z6216 u40 40) u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3656,(R (R Z7302 u40 40) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4158 u84 84),(R (R Z7707 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z877,Z5261,Z877,Z877⟩,⟨Z1805,(R (R Z5648 u117 117) u124 124),Z1805,Z1805⟩,⟨(R Z2745 u61 61),Z6440,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z289,(R Z4388 u93 93),Z289,Z289⟩,⟨Z1103,(R Z5363 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5809 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),(R (R Z6636 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z484 78),(R Z5066 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1352,(R Z5452 u124 124),Z1352,Z1352⟩,⟨Z2243,Z6076,Z2243,Z2243⟩,⟨Z3473,Z7033,Z3473,Z3473⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5161 u84 84) u117 117),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1649,(R Z5556 u93 93),Z1649,Z1649⟩,⟨(R Z2453 u127 127),Z6268,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3739,Z7430,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4258 u90 90) u93 93),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z928,(R Z5296 u124 124),Z928,Z928⟩,⟨(R u116 Z1847 116),Z5710,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2857,Z6498,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),(R Z4412 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5383 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R Z5858 u117 117) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6686 u40 40) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R (R Z5083 u84 84) u90 90),Z545,Z545⟩,⟨Z1388,Z5483,Z1388,Z1388⟩,⟨(R u76 Z2281 76),Z6120,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3521,(R (R Z7164 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z5193 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),Z6318,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3789,(R Z7502 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4294 u90 90),Z7812,(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z5327 u90 90) u93 93),Z973,Z973⟩,⟨Z1899,Z5758,Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R Z6542 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4486,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R (R Z5401 u90 90) u124 124),Z1193,Z1193⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨Z3351,(R (R Z6813 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5110 u84 84) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5515 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2346,Z6174,Z2346,Z2346⟩,⟨Z3579,(R (R Z7243 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z791 76),Z5210,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,Z5601,Z1743,Z1743⟩,⟨(R u116 Z2590 116),Z6358,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3833,(R (R Z7557 u40 40) u104 104),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R Z7648 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5241,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z5626,Z1770,Z1770⟩,⟨(R u116 Z2704 116),Z6408,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5348 u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5791,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6602,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4666 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5428 u93 93),Z1235,Z1235⟩,⟨Z2228,Z6030,Z2228,Z2228⟩,⟨Z3425,Z6880,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5144 u84 84) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5540 u93 93) u124 124),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2428,Z6224,Z2428,Z2428⟩,⟨Z3672,(R Z7353 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4171 u84 84),Z7727,(R u65 Z31 65)⟩,⟨Z887,Z5270,Z887,Z887⟩,⟨Z1815,(R Z5668 u117 117),Z1815,Z1815⟩,⟨Z2828,(R Z6456 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z293 78),(R Z4396 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1123 u94 94),(R (R Z5369 u90 90) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5819 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3069 u124 124) u127 127),Z6644,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R Z517 u12 12),(R Z5070 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5462 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6086,Z2248,Z2248⟩,⟨Z3500,(R (R Z7090 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z5169 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5561 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6278,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3760,Z7457,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4266 u90 90),(R Z7767 u28 28),(R u65 Z64 65)⟩,⟨Z941,Z5304,Z941,Z941⟩,⟨Z1859,(R Z5723 u124 124),Z1859,Z1859⟩,⟨(R (R Z2875 u117 117) u127 127),Z6506,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4416 u93 93) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5387 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R (R Z5869 u117 117) u124 124),Z2140,Z2140⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5088 u84 84) u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1392,Z5489,Z1392,Z1392⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3545,Z7173,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R Z5197 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6328,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3806,Z7508,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4299 u90 90) u117 117),(R (R Z7824 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z993 u52 52),(R (R Z5331 u90 90) u93 93),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R Z1920 u117 117),Z5765,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4539 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1201,(R (R Z5408 u90 90) u117 117),Z1201,Z1201⟩,⟨Z2188,(R Z5990 u28 28),Z2188,Z2188⟩,⟨Z3357,(R Z6829 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z592 76),(R Z5115 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1553,(R (R Z5519 u93 93) u124 124),Z1553,Z1553⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6184,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3611,(R Z7253 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u78 (R u76 Z797 76) 78),(R Z5224 u93 93),(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1750,(R Z5606 u124 124),Z1750,Z1750⟩,⟨Z2625,Z6366,Z2625,Z2625⟩,⟨Z3854,(R Z7578 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4121 u84 84),Z7674,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z5245 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u124 124),Z6416,(R (R u116 (R Z2718 u84 84) 116) u124 124),(R (R u116 (R Z2718 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5353 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5796,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6614,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,(R Z5058 u84 84),Z450,Z450⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,Z6048,Z2235,Z2235⟩,⟨Z3443,(R (R Z6954 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z683 78),(R Z5150 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u30 Z1608 30),(R (R Z5547 u93 93) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2434,Z6240,Z2434,Z2434⟩,⟨Z3710,(R (R Z7372 u40 40) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4192 u90 90),(R Z7738 u28 28),Z35⟩,⟨(R (R Z912 u84 84) u90 90),Z5278,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,(R Z5678 u124 124),Z1820,Z1820⟩,⟨(R u63 Z2833 63),Z6468,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4402 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5374 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z5829,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6658,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5075 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1370,(R Z5471 u124 124),Z1370,Z1370⟩,⟨Z2256,Z6104,Z2256,Z2256⟩,⟨Z3506,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R Z5175 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5566 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6296,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3775,(R (R Z7474 u40 40) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4276 u90 90),Z7791,(R u65 Z68 65)⟩,⟨Z958,(R Z5316 u90 90),Z958,Z958⟩,⟨Z1871,(R Z5730 u124 124),Z1871,Z1871⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z6516 u40 40) u104 104),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4425,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z5392 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5962,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3324,(R (R Z6759 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z580 76),(R Z5096 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u30 Z1448 30),(R Z5499 u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6142,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,(R (R Z7197 u40 40) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5201 u90 90),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1725,Z5589,Z1725,Z1725⟩,⟨(R u121 Z2548 121),Z6336,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3824,(R Z7527 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4306 u90 90) u124 124),(R (R Z7834 u40 40) u104 104),Z160⟩,⟨Z1023,(R (R Z5335 u90 90) u93 93),Z1023,Z1023⟩,⟨Z1924,(R Z5770 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6560 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4555,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1206,(R (R (R Z5413 u90 90) u117 117) u124 124),Z1206,Z1206⟩,⟨Z2198,Z5998,Z2198,Z2198⟩,⟨Z3376,(R Z6844 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z596 76),(R Z5121 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 Z1560 63),(R Z5524 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2391 126),(R Z6196 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,(R (R Z7267 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z802 76),(R Z5228 u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨(R Z2635 u52 52),Z6374,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3861,(R Z7594 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R (R Z7623 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),(R (R Z5233 u93 93) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1760,Z5618,Z1760,Z1760⟩,⟨(R u116 Z2646 116),Z6386,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z166 u12 12),Z4319,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1047,(R Z5341 u90 90),Z1047,Z1047⟩,⟨Z1955,(R Z5779 u117 117),Z1955,Z1955⟩,⟨(R u121 Z2958 121),Z6576,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4590,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5421 u93 93),Z1222,Z1222⟩,⟨Z2212,(R (R Z6010 u40 40) u104 104),Z2212,Z2212⟩,⟨Z3386,Z6865,Z3386,Z3386⟩⟩,⟨⟨Z618,(R Z5128 u84 84),Z618,Z618⟩,⟨(R u63 Z1572 63),(R Z5529 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2404 63),Z6208,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3647,Z7287,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4142 u84 84),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z866,Z5252,Z866,Z866⟩,⟨Z1796,Z5644,Z1796,Z1796⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6430 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4384 u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u30 Z1090 30),(R (R Z5359 u90 90) u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2018 71),Z5804,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6628,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u78 Z473 78),(R Z5063 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u30 Z1305 30),Z5444,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2240,Z6060,Z2240,Z2240⟩,⟨Z3470,(R Z6997 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5155 u84 84) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1637,(R Z5553 u93 93),Z1637,Z1637⟩,⟨(R Z2450 u127 127),Z6260,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3733,(R (R Z7406 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4229,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z919,(R Z5288 u117 117),Z919,Z919⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5691 u124 124),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2840 63),Z6484,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4408 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5379 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z5847 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z3231 63),(R (R Z6676 u40 40) u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z532,(R (R Z5080 u84 84) u90 90),Z532,Z532⟩,⟨Z1381,(R Z5479 u124 124),Z1381,Z1381⟩,⟨(R u76 Z2275 76),Z6114,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3515,(R (R Z7153 u40 40) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z736 71),(R Z5184 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6312 u28 28),Z2507,Z2507⟩,⟨Z3784,(R Z7491 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R Z4289 u90 90),(R (R Z7808 u40 40) u104 104),Z88⟩,⟨(R Z968 u84 84),(R (R Z5323 u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5753,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z6536 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4444,Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5398 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z5974,Z2173,Z2173⟩,⟨Z3337,(R Z6796 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5107 u84 84) u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,(R Z5512 u93 93),Z1461,Z1461⟩,⟨Z2342,Z6154,Z2342,Z2342⟩,⟨Z3570,Z7223,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z5206 u90 90) u124 124),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1735,(R Z5596 u124 124),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z6352,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3829,(R (R Z7547 u40 40) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R Z7633 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z828 1),Z5238,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1764,Z5622,Z1764,Z1764⟩,⟨(R u116 Z2693 116),Z6400,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5345 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5784 u117 117) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6586,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4614 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z5425 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2222,Z6018,Z2222,Z2222⟩,⟨Z3413,(R (R Z6875 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z625,(R Z5139 u84 84),Z625,Z625⟩,⟨(R Z1600 u93 93),(R Z5535 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2411 63),Z6218,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3663,Z7308,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),Z7708,(R u65 Z28 65)⟩,⟨Z879,Z5262,Z879,Z879⟩,⟨Z1808,(R Z5661 u124 124),Z1808,Z1808⟩,⟨Z2825,Z6448,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z290 78),(R Z4390 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1105,(R Z5364 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5814 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z6638,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z5067 u84 84),Z493,Z493⟩,⟨Z1353,Z5458,Z1353,Z1353⟩,⟨Z2244,Z6080,Z2244,Z2244⟩,⟨Z3488,Z7050,Z3488,Z3488⟩⟩,⟨⟨Z705,(R (R Z5163 u84 84) u124 124),Z705,Z705⟩,⟨(R Z1653 u94 94),(R (R Z5557 u93 93) u124 124),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨Z3756,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4259 u90 90) u93 93),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z930,Z5300,Z930,Z930⟩,⟨(R u116 Z1852 116),Z5714,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2858,Z6500,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4413 u93 93) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5384 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z5860 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R (R Z6688 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1389,(R Z5484 u117 117),Z1389,Z1389⟩,⟨(R u76 Z2283 76),Z6122,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3522,(R (R Z7166 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5194 u90 90) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5578 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6320,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3792,Z7503,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4295 u90 90),Z7814,(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5328 u90 90) u93 93),Z976,Z976⟩,⟨Z1902,(R Z5759 u124 124),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z6544 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4490,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,(R (R Z5404 u90 90) u117 117),Z1195,Z1195⟩,⟨Z2185,Z5984,Z2185,Z2185⟩,⟨Z3352,Z6814,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5516 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2377 126),Z6176,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3608,(R Z7248 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z794,Z5216,Z794,Z794⟩,⟨Z1744,Z5602,Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z6360,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3835,Z7561,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3927,(R Z7649 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z5242,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z5627,Z1773,Z1773⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),(R Z6410 u28 28),(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4362 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5349 u90 90),Z1076,Z1076⟩,⟨Z1977,(R Z5792 u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6608,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4686 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R Z5429 u93 93) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z6036,Z2230,Z2230⟩,⟨Z3427,(R (R Z6896 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z651 u93 93),(R Z5145 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5542 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2429,Z6232,Z2429,Z2429⟩,⟨Z3675,(R Z7358 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4174 u84 84) u117 117),Z7729,(R u65 Z32 65)⟩,⟨Z897,Z5271,Z897,Z897⟩,⟨Z1816,Z5669,Z1816,Z1816⟩,⟨Z2829,Z6460,Z2829,Z2829⟩⟩,⟨⟨Z296,(R Z4398 u93 93),Z296,Z296⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5370 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5820,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6652,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5071 u84 84) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1364 u28 28),Z5466,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6092,Z2250,Z2250⟩,⟨Z3501,Z7091,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5170 u84 84) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5562 u93 93) u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6284,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3761,(R (R Z7463 u40 40) u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4271 u90 90),(R (R Z7777 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z942,(R (R Z5313 u90 90) u93 93),Z942,Z942⟩,⟨(R u116 Z1860 116),Z5727,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2876 u127 127),Z6508,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4421,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5388 u90 90) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨Z3321,(R (R Z6726 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z577 76),(R Z5091 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1393,(R Z5490 u117 117),Z1393,Z1393⟩,⟨Z2306,Z6134,Z2306,Z2306⟩,⟨Z3546,Z7179,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R Z5198 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z5584 u93 93) u124 124),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R (R Z6330 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3820,(R Z7512 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4300 u90 90) u117 117),(R (R Z7826 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5332 u90 90) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z5766 u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6554 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4546 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R Z5409 u90 90),Z1202,Z1202⟩,⟨Z2189,(R Z5992 u28 28),Z2189,Z2189⟩,⟨Z3372,(R (R Z6834 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z593 76),(R Z5116 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1554,(R Z5521 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6188,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z798 78),(R Z5225 u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1751,Z5608,Z1751,Z1751⟩,⟨Z2632,Z6368,Z2632,Z2632⟩,⟨Z3858,Z7584,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4123 u84 84),(R (R Z7678 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z5247,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z5633,Z1789,Z1789⟩,⟨Z2731,Z6418,Z2731,Z2731⟩⟩,⟨⟨Z247,(R Z4373 u93 93),Z247,Z247⟩,⟨(R u30 Z1081 30),(R Z5354 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6616,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,(R (R Z5059 u84 84) u93 93),Z460,Z460⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z6052,Z2236,Z2236⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z687 78),(R Z5151 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u30 Z1609 30),(R Z5548 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2438,Z6244,Z2438,Z2438⟩,⟨Z3712,(R (R Z7378 u40 40) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4199 u93 93),(R Z7740 u28 28),(R u1 Z36 1)⟩,⟨(R Z913 u84 84),Z5279,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z5684,Z1822,Z1822⟩,⟨(R u63 Z2834 63),Z6472,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4403 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5375 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R Z5832 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6660,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5076 u84 84) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1372,Z5473,Z1372,Z1372⟩,⟨Z2259,Z6106,Z2259,Z2259⟩,⟨Z3508,(R Z7133 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5176 u84 84) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5567 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u128 128),Z6300,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3776,(R (R Z7479 u40 40) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4278 u90 90),Z7793,(R u65 Z69 65)⟩,⟨Z961,(R Z5317 u90 90),Z961,Z961⟩,⟨Z1879,Z5732,Z1879,Z1879⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6520,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4427,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z5964,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5102 u84 84) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u30 Z1449 30),(R Z5501 u124 124),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6144,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3551,Z7199,Z3551,Z3551⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5202 u90 90),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1726,Z5590,Z1726,Z1726⟩,⟨Z2560,Z6338,Z2560,Z2560⟩,⟨Z3825,Z7532,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4307 u90 90) u124 124),(R (R Z7843 u40 40) u104 104),(R Z162 u12 12)⟩,⟨Z1027,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1027,Z1027⟩,⟨Z1931,Z5771,Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z6566 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4562,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1207,(R (R Z5415 u90 90) u124 124),Z1207,Z1207⟩,⟨Z2200,Z6000,Z2200,Z2200⟩,⟨Z3378,(R (R Z6851 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z597 76),(R Z5122 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1564,(R Z5525 u93 93),Z1564,Z1564⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6200,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3633,(R (R Z7273 u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z803 76),(R Z5229 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R Z2637 u52 52),Z6376,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3862,Z7601,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R (R Z7624 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z5235,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5619,Z1761,Z1761⟩,⟨(R u116 Z2649 116),Z6390,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u76 Z182 76),Z4322,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1049,(R Z5342 u90 90),Z1049,Z1049⟩,⟨Z1957,Z5780,Z1957,Z1957⟩,⟨(R u121 Z2959 121),Z6580,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4594,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5422 u93 93),Z1223,Z1223⟩,⟨Z2216,(R (R Z6012 u40 40) u104 104),Z2216,Z2216⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨(R Z620 u14 14),(R Z5132 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1574,(R (R Z5530 u93 93) u124 124),Z1574,Z1574⟩,⟨(R u63 Z2407 63),Z6212,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3649,Z7291,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4146 u84 84),(R Z7693 u28 28),(R u65 Z25 65)⟩,⟨Z868,(R Z5256 u124 124),Z868,Z868⟩,⟨Z1797,(R Z5645 u124 124),Z1797,Z1797⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6432 u40 40) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4385 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u30 Z1093 30),(R Z5360 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2019 71),(R Z5805 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z6632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R Z5064 u84 84),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5446,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2241,Z6068,Z2241,Z2241⟩,⟨Z3471,(R (R Z7017 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5158 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1638,(R Z5554 u93 93),Z1638,Z1638⟩,⟨(R Z2451 u127 127),Z6262,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3735,(R (R Z7418 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R Z7756 u28 28),(R u1 Z41 1)⟩,⟨Z922,(R Z5290 u124 124),Z922,Z922⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5696 u124 124),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 Z2842 63),Z6490,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4409 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5380 u90 90) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R (R Z5848 u117 117) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6678 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R Z5081 u84 84) u90 90),Z535,Z535⟩,⟨Z1384,Z5481,Z1384,Z1384⟩,⟨(R u76 Z2277 76),Z6116,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3517,Z7155,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5187 u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5574 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6314,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3786,Z7493,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4290 u90 90),(R (R Z7809 u40 40) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z5324 u90 90),Z969,Z969⟩,⟨Z1895,Z5754,Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z6538 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4453 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R (R Z5399 u90 90) u117 117),Z1177,Z1177⟩,⟨Z2177,Z5976,Z2177,Z2177⟩,⟨Z3339,(R (R Z6801 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5108 u84 84) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5513 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨Z3572,(R (R Z7233 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z788 78),(R Z5208 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6354,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3830,Z7549,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R Z7643 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5623 u124 124),Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6404,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4344,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5346 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5786 u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4633 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),(R Z5426 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2223,Z6020,Z2223,Z2223⟩,⟨Z3422,(R (R Z6877 u40 40) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z626 78),(R Z5141 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5538 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2413 63),Z6220,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3666,Z7316,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4168 u84 84),(R (R Z7713 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z882,(R Z5266 u124 124),Z882,Z882⟩,⟨Z1813,Z5663,Z1813,Z1813⟩,⟨Z2826,Z6450,Z2826,Z2826⟩⟩,⟨⟨(R u78 Z291 78),(R Z4392 u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1108,(R Z5366 u90 90),Z1108,Z1108⟩,⟨(R Z2024 u104 104),Z5817,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3059 121),Z6640,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5068 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2245,(R (R Z6082 u40 40) u104 104),Z2245,Z2245⟩,⟨Z3489,(R (R Z7077 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R Z5167 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5559 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,(R (R Z6274 u40 40) u104 104),Z2461,Z2461⟩,⟨Z3758,(R Z7449 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u90 90) u93 93),(R Z7763 u28 28),(R u65 Z62 65)⟩,⟨Z938,(R Z5301 u124 124),Z938,Z938⟩,⟨(R u116 Z1854 116),(R Z5715 u124 124),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6502,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4414 u93 93) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5385 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z5864 u117 117) u124 124),Z2136,Z2136⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5085 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1390,(R Z5486 u124 124),Z1390,Z1390⟩,⟨(R u76 Z2286 76),Z6124,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3524,Z7167,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5579 u93 93) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6322,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3803,Z7504,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4297 u90 90) u117 117),(R (R Z7818 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R Z5329 u90 90) u93 93),Z982,Z982⟩,⟨Z1908,Z5761,Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z6548 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4502,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5405 u90 90),Z1197,Z1197⟩,⟨Z2186,Z5986,Z2186,Z2186⟩,⟨Z3353,(R (R Z6824 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z5112 u84 84) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5517 u93 93) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2380 126),Z6178,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3609,(R Z7250 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u78 (R u76 Z795 76) 78),(R Z5222 u93 93),(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨Z1746,(R Z5604 u117 117),Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R Z6362 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3837,Z7563,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3955,Z7659,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5243 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z5629,Z1779,Z1779⟩,⟨(R (R u116 (R Z2716 u84 84) 116) u124 124),(R Z6412 u28 28),(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R u116 (R Z2716 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4370 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5350 u90 90) u124 124),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5793,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R (R Z6610 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z436,(R Z4702 u124 124),Z436,Z436⟩,⟨(R u57 Z1242 57),Z5432,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z6044,Z2233,Z2233⟩,⟨Z3428,(R (R Z6941 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5146 u84 84) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2431,Z6234,Z2431,Z2431⟩,⟨Z3677,(R Z7359 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4182 u84 84) u124 124),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z909,Z5272,Z909,Z909⟩,⟨Z1817,(R Z5670 u124 124),Z1817,Z1817⟩,⟨(R u63 Z2830 63),Z6462,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4399 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5371 u90 90) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R Z5821 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6654 u40 40) u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R (R Z5073 u84 84) u90 90),Z519,Z519⟩,⟨(R Z1365 u28 28),Z5468,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z6100,Z2253,Z2253⟩,⟨Z3503,(R (R Z7102 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z5172 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z5563 u93 93),Z1659,Z1659⟩,⟨Z2481,Z6292,Z2481,Z2481⟩,⟨Z3762,Z7464,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4272 u90 90),(R (R Z7787 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z943,(R Z5314 u90 90),Z943,Z943⟩,⟨(R u116 Z1864 116),(R Z5728 u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6512,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4422,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5390 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨Z3322,(R (R Z6743 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z578 76),(R Z5093 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),(R Z5492 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3547,(R Z7192 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z754,(R Z5199 u90 90),Z754,Z754⟩,⟨Z1723,Z5587,Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R (R Z6332 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3821,Z7518,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,(R Z4304 u90 90),Z7827,Z141⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5333 u90 90) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1922 u117 117),Z5768,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6556 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4553,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R (R Z5410 u90 90) u124 124),Z1203,Z1203⟩,⟨Z2194,Z5994,Z2194,Z2194⟩,⟨Z3373,Z6835,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z594 76),(R Z5117 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1557 63),(R Z5522 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2388 126),Z6192,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3616,(R (R Z7260 u40 40) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u78 Z799 78),(R Z5226 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1752,Z5609,Z1752,Z1752⟩,⟨Z2633,Z6370,Z2633,Z2633⟩,⟨Z3859,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4128 u84 84) u90 90),(R (R Z7681 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5248,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5634 u117 117),Z1791,Z1791⟩,⟨Z2735,Z6420,Z2735,Z2735⟩⟩,⟨⟨(R Z268 u14 14),(R Z4374 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1082,(R Z5355 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5800 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6618,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5060 u84 84),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5438,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2237,Z6054,Z2237,Z2237⟩,⟨Z3446,(R (R Z6966 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z693 78),(R Z5152 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1614,(R (R Z5549 u93 93) u124 124),Z1614,Z1614⟩,⟨Z2440,Z6248,Z2440,Z2440⟩,⟨Z3713,Z7384,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5285,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,(R Z5685 u124 124),Z1827,Z1827⟩,⟨(R u63 Z2836 63),(R (R Z6474 u40 40) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4405 u93 93) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5376 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z5841 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),Z6664,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5077 u84 84) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1373,Z5474,Z1373,Z1373⟩,⟨Z2270,Z6108,Z2270,Z2270⟩,⟨Z3509,Z7141,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5179 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6304,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3778,Z7483,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u90 90),(R (R Z7798 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5319 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R Z5736 u124 124),Z1885,Z1885⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6524,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4432,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5394 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5968,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,Z6786,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5103 u84 84) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u30 Z1450 30),(R Z5509 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2334,Z6148,Z2334,Z2334⟩,⟨Z3564,Z7203,Z3564,Z3564⟩⟩,⟨⟨(R Z782 u14 14),(R Z5203 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1729,Z5591,Z1729,Z1729⟩,⟨Z2570,Z6340,Z2570,Z2570⟩,⟨Z3826,(R (R Z7534 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4308 u90 90) u124 124),(R (R Z7845 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z1032,(R (R Z5337 u90 90) u93 93),Z1032,Z1032⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5772 u124 124),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4570,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1210,(R Z5418 u93 93),Z1210,Z1210⟩,⟨Z2204,Z6002,Z2204,Z2204⟩,⟨Z3382,Z6852,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5123 u84 84) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u63 Z1566 63),(R Z5526 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6202,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5230 u93 93),Z811,Z811⟩,⟨Z1757,Z5614,Z1757,Z1757⟩,⟨(R u116 Z2643 116),Z6380,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3863,(R (R Z7607 u40 40) u104 104),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R (R Z7626 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z5236,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,Z5620,Z1762,Z1762⟩,⟨Z2658,Z6392,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z185 76),Z4328,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1050,(R Z5343 u90 90),Z1050,Z1050⟩,⟨Z1959,(R Z5781 u124 124),Z1959,Z1959⟩,⟨(R u121 Z2960 121),(R (R Z6582 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4596,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1224,(R Z5423 u93 93),Z1224,Z1224⟩,⟨Z2220,Z6014,Z2220,Z2220⟩,⟨Z3390,(R (R Z6869 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5136 u84 84) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1584,(R Z5532 u93 93),Z1584,Z1584⟩,⟨Z2408,(R (R Z6214 u40 40) u104 104),Z2408,Z2408⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4154 u84 84),Z7701,(R u65 Z26 65)⟩,⟨Z875,Z5258,Z875,Z875⟩,⟨Z1799,(R Z5647 u117 117),Z1799,Z1799⟩,⟨(R (R Z2744 u54 54) u61 61),Z6434,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4386 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1099 u54 54),(R (R Z5361 u90 90) u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2021 71),(R Z5807 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R (R Z6634 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5065 u84 84),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨Z3472,Z7031,Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5159 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1640,(R (R Z5555 u93 93) u117 117),Z1640,Z1640⟩,⟨(R Z2452 u127 127),Z6264,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3738,Z7419,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u90 90),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u1 Z43 1)⟩,⟨Z926,Z5292,Z926,Z926⟩,⟨Z1846,Z5709,Z1846,Z1846⟩,⟨Z2848,Z6492,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R Z4411 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5382 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z5850 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6680 u40 40) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z538,(R (R Z5082 u84 84) u90 90),Z538,Z538⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨Z2279,Z6118,Z2279,Z2279⟩,⟨Z3519,(R (R Z7163 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5575 u93 93) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6316,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3787,Z7497,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4291 u90 90),(R (R Z7811 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R Z5325 u90 90) u124 124),Z971,Z971⟩,⟨Z1897,Z5755,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z6540 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4478,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5400 u90 90),Z1182,Z1182⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨Z3341,(R Z6808 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5109 u84 84) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5514 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3575,(R Z7238 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z790 76),Z5209,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1741,Z5599,Z1741,Z1741⟩,⟨(R u116 Z2589 116),Z6356,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3831,Z7553,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5240,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z5625,Z1767,Z1767⟩,⟨(R u116 Z2698 116),Z6406,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4350,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5347 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),Z5790,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2964 121),Z6600,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4642 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u84 84),(R (R Z5427 u93 93) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2224,Z6028,Z2224,Z2224⟩,⟨Z3424,Z6878,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z629 78),(R Z5142 u84 84),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2417 63),Z6222,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3668,Z7339,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4170 u84 84),(R (R Z7723 u40 40) u104 104),(R u65 Z30 65)⟩,⟨Z885,Z5268,Z885,Z885⟩,⟨Z1814,Z5665,Z1814,Z1814⟩,⟨(R u63 Z2827 63),Z6452,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z292,(R Z4394 u93 93),Z292,Z292⟩,⟨Z1114,(R Z5367 u90 90),Z1114,Z1114⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6642,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5069 u84 84) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1359,(R Z5460 u117 117),Z1359,Z1359⟩,⟨Z2247,(R (R Z6084 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3498,Z7083,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5168 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5560 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z6276 u40 40) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3759,(R (R Z7456 u40 40) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4262 u90 90),(R Z7765 u28 28),(R u65 Z63 65)⟩,⟨Z940,(R Z5303 u117 117),Z940,Z940⟩,⟨(R u116 Z1858 116),Z5719,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6504,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4415 u93 93) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5386 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2138,(R Z5866 u124 124),Z2138,Z2138⟩,⟨Z3319,Z6700,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1391,Z5488,Z1391,Z1391⟩,⟨(R Z2289 u124 124),Z6128,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3528,Z7169,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),(R Z5196 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z6324,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3805,Z7505,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4298 u90 90) u117 117),(R (R Z7823 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5330 u90 90) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1919,(R Z5764 u117 117),Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z6550 u28 28) u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4506 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1200,(R (R Z5406 u90 90) u124 124),Z1200,Z1200⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨Z3355,Z6825,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5518 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2382 126),Z6180,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3610,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u78 (R u76 Z796 76) 78),(R Z5223 u93 93),(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1749,Z5605,Z1749,Z1749⟩,⟨Z2613,(R Z6364 u28 28),Z2613,Z2613⟩,⟨Z3840,Z7574,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3967 u124 124),(R (R Z7668 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5244,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5630 u124 124),Z1787,Z1787⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u124 124),Z6414,(R (R u116 (R Z2717 u84 84) 116) u124 124),(R (R u116 (R Z2717 u84 84) 116) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5352 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1992 7),(R Z5794 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6612 u40 40) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z440,(R (R Z5057 u84 84) u90 90),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z6046,Z2234,Z2234⟩,⟨Z3430,(R Z6949 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z680 78),(R Z5148 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1606,(R Z5546 u93 93),Z1606,Z1606⟩,⟨Z2432,Z6236,Z2432,Z2432⟩,⟨Z3708,Z7366,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4191 u90 90),(R Z7737 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5275 u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5673,Z1818,Z1818⟩,⟨Z2831,Z6464,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z304 7),(R Z4401 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5373 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z5828 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6656 u40 40) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1369,(R Z5469 u117 117),Z1369,Z1369⟩,⟨Z2254,Z6102,Z2254,Z2254⟩,⟨Z3505,Z7114,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5174 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R Z5564 u93 93) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2487,Z6294,Z2487,Z2487⟩,⟨Z3763,(R (R Z7469 u40 40) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u90 90),(R (R Z7788 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z954,(R Z5315 u90 90),Z954,Z954⟩,⟨(R Z1866 u104 104),Z5729,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2878,(R (R Z6514 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),Z4423,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5391 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5960,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3323,Z6757,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z579 76),(R Z5094 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5495 u117 117),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6138,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3548,Z7193,Z3548,Z3548⟩⟩,⟨⟨Z758,(R Z5200 u90 90),Z758,Z758⟩,⟨Z1724,Z5588,Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6334,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4305 u90 90) u124 124),Z7829,Z157⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5334 u90 90) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z5769,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6558 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4554,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,(R (R Z5412 u90 90) u117 117),Z1205,Z1205⟩,⟨Z2196,Z5996,Z2196,Z2196⟩,⟨Z3375,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z595 76),(R Z5118 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1558,(R Z5523 u93 93),Z1558,Z1558⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6194 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3620,Z7261,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z800 78),(R Z5227 u93 93),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨(R Z2634 u52 52),Z6372,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3860,(R Z7593 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4133 u84 84) u93 93),Z7682,(R u65 Z22 65)⟩,⟨Z859,Z5249,Z859,Z859⟩,⟨Z1793,Z5635,Z1793,Z1793⟩,⟨Z2738,Z6424,Z2738,Z2738⟩⟩,⟨⟨(R Z269 u14 14),(R Z4379 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1087 30),(R Z5356 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),Z5802,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6620,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5061 u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u30 Z1293 30),(R Z5439 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2238,Z6056,Z2238,Z2238⟩,⟨Z3447,(R Z6972 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5153 u84 84) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u30 Z1620 30),(R Z5551 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2448 u127 127),Z6252,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3715,(R (R Z7388 u40 40) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5286,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1833,(R Z5689 u117 117),Z1833,Z1833⟩,⟨Z2837,(R (R Z6476 u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4406 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5377 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5844,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),Z6672,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5078 u84 84) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1375,Z5475,Z1375,Z1375⟩,⟨(R u76 Z2272 76),Z6110,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3510,Z7144,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5181 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5569 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6308,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3780,Z7485,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4286 u90 90),(R (R Z7803 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z5320 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,(R Z5741 u124 124),Z1888,Z1888⟩,⟨(R u116 Z2911 116),Z6532,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4434,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5395 u90 90) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5970,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3333,(R (R Z6788 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5104 u84 84) u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u30 Z1455 30),(R Z5510 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2336,(R (R Z6150 u40 40) u104 104),Z2336,Z2336⟩,⟨Z3568,Z7208,Z3568,Z3568⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5204 u90 90) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1730,Z5592,Z1730,Z1730⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6348,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3827,Z7535,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z164,(R Z4313 u93 93),(R (R Z7847 u40 40) u104 104),Z164⟩,⟨Z1044,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1044,Z1044⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5776,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6570,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4575 u117 117),Z387,Z387⟩,⟨Z1212,(R Z5419 u93 93),Z1212,Z1212⟩,⟨Z2207,Z6004,Z2207,Z2207⟩,⟨Z3384,(R (R Z6858 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z5124 u84 84),Z599,Z599⟩,⟨(R u63 Z1568 63),(R Z5527 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2401,Z6204,Z2401,Z2401⟩,⟨Z3644,(R (R Z7283 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5231 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5615 u124 124),Z1758,Z1758⟩,⟨(R u116 Z2644 116),(R (R Z6382 u40 40) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3864,(R (R Z7613 u40 40) u104 104),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36463 ok36463)
