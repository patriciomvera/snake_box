import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34286 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9059893259) (lf 999880487445512212) (lf 155653)) (node (lf 1368103) (lf 774704904928591900) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1026920777310011446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792527921200) (lf 1130494775330652172) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 106507) (lf 837764092583575563) (lf 8560081973902582349860) (lf 106507)) (node (lf 12819226791) (lf 11543461932) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 1008916274136809536) (lf 14295802005) (lf 14295802005)) (node (lf 1941725) (lf 1130517867088445482) (lf 1941725) (lf 1941725))) (node (node (lf 3422773267) (lf 112156226453515) (lf 936859785516154954) (lf 3422773267)) (node (lf 4362592315) (lf 123159530176596) (lf 4362592315) (lf 4362592315)) (node (lf 6376087639) (lf 1008916275210747976) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 7453151213295266594824) (lf 3227943) (lf 3227943))) (node (node (lf 51129237069837) (lf 868376) (lf 51129237069837) (lf 51129237069837)) (node (lf 56630151028807) (lf 7822320301741961707564) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400238713586335814) (lf 1035945568885227606) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3424599) (lf 7453151215494289850380) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 126452897726488) (lf 828759098526138390) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 954848888547180572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 8265105215404137693238) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 936830094205911060) (lf 2056419) (lf 2056419))) (node (node (lf 112711552835717) (lf 94567329038380) (lf 909818389160575014) (lf 112711552835717)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 14430150857) (lf 116555749425216) (lf 14430150857) (lf 14430150857)) (node (lf 3350935) (lf 138002266783818) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 1117009263874179079) (lf 1071984267414536254) (lf 10537312403)) (node (lf 1441187619047702576) (lf 868442) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 963882476483821644) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 6494001586253917896712) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 6040322072) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874249) (lf 9150503889449974857772) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 1117015860944044122) (lf 57731273498697) (lf 57731273498697)) (node (lf 3514795) (lf 747674508655378444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 7453367393773962166294) (lf 2483200005)) (node (lf 26941055082509) (lf 8412634117704157593628) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724066449) (lf 100063075188790) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 1130496975293464602) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 963872583899070522) (lf 855785096081817648) (lf 1695883)) (node (lf 135802102669479) (lf 13422362688) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 125351439925312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 1130525565414785092) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279781031942) (lf 7114276875) (lf 8191291228506517274698) (lf 84023517546408279781031942)) (node (lf 55530236715075) (lf 16643981418) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181475939) (lf 1026932872743518284) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 8560081958509419560968) (lf 3178821) (lf 3178821))) (node (node (lf 15100780689) (lf 7516930072) (lf 15100780689) (lf 15100780689)) (node (lf 58829979607107) (lf 1026915279752085548) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093896) (lf 1035953266137808996) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375473) (lf 909828289194442764) (lf 3375473) (lf 3375473)))) (node (node (node (lf 319495) (lf 14362435670) (lf 765696603746287642) (lf 319495)) (node (lf 1062944631225090188) (lf 1008892085552283676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 900822187169611834) (lf 14295916691) (lf 14295916691)) (node (lf 17249018089) (lf 1130525563267301412) (lf 17249018089) (lf 17249018089))) (node (node (lf 1187981) (lf 125351036977163) (lf 1071984266475012144) (lf 1187981)) (node (lf 11584834534455804051498) (lf 125357748158536) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241755165) (lf 7896161336625625464904) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 138004683096168) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 9329049706) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 837764094731173932) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425509) (lf 116555346821204) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375437) (lf 8191237149027105013768) (lf 3375437) (lf 3375437))) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947084) (lf 837769590544482358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 1130493675550572552) (lf 7584194605) (lf 7584194605)) (node (lf 3187075) (lf 747678906701889556) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 1138712) (lf 8560226080294565445652) (lf 286739)) (node (lf 10847144912193109417990) (lf 9150404801462079504412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 1116992771199598646) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 137998105100300) (lf 958563) (lf 958563))) (node (node (lf 1155211) (lf 900814492802809900) (lf 7674728330355460833316) (lf 1155211)) (node (lf 1450033) (lf 11543593004) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 112156226453568) (lf 52232641470487) (lf 52232641470487)) (node (lf 25636552766) (lf 101166881873968) (lf 25636552766) (lf 25636552766))) (node (node (lf 14161191059) (lf 112159246647372) (lf 130856783380574) (lf 14161191059)) (node (lf 96111964126363120197550110) (lf 14227996756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376054863) (lf 9150611991234194735176) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 1071938084301602824) (lf 3195179) (lf 3195179))) (node (node (lf 10478164998020038557708) (lf 918828887084204056) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 98531217785703672605851654) (lf 8412616112101741101100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 8486511197877514797142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 828744804203675660) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 85766202163211) (lf 1071953478404145174) (lf 1335443)) (node (lf 102815948431523) (lf 1026906483658850332) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843418185) (lf 1008906378532306998) (lf 62127843418185) (lf 62127843418185)) (node (lf 991349) (lf 1130488178931875862) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 918834388602028086) (lf 8191264187117543702566) (lf 7527046280383705464964)) (node (lf 1507476) (lf 12482773050) (lf 1507476) (lf 1507476)) (node (lf 16711868617) (lf 1026938369496236096) (lf 16711868617) (lf 16711868617)) (node (lf 3383707) (lf 16846274744) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 1026938371845161046) (lf 8560199085085080240196) (lf 117108525670533)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (node (lf 17248821471) (lf 9150548943038434689100) (lf 17248821471) (lf 17248821471)) (node (lf 3473723) (lf 7674593206973476683784) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 109957203165208) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035269) (lf 8412670155297269645356) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 1117018059967332442) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424613) (lf 7231889365801174908940) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 12214951990) (lf 1044917583901933590) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 954848888949997596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 941365585509941392) (lf 918836583665762362) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 1130511268944838682) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433759) (lf 102263910252602) (lf 8191210149419573297200) (lf 1433759)) (node (lf 135801968320663) (lf 737344) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765561280206010400794) (lf 126451354222656) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293455) (lf 138003608223814) (lf 3293455) (lf 3293455))) (node (node (lf 963857191810515078) (lf 9329049690) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042054213) (lf 7527091331768779194412) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 112157703094348) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 936849886690279432) (lf 3162439) (lf 3162439))) (node (node (lf 15033680016) (lf 125351842578456) (lf 15033680016) (lf 15033680016)) (node (lf 113263389532298) (lf 1116987273641672748) (lf 113263389532298) (lf 113263389532298)) (node (lf 1630362445917470794) (lf 1117018059967430756) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3539313) (lf 7674701295563557027852) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 15033171979) (lf 1071950180137648154) (lf 1368199)) (node (lf 3288719399) (lf 1026906484061798428) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 954865382698156090) (lf 1744981) (lf 1744981)) (node (lf 1153058410315186360) (lf 1130507971215212582) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11879456905) (lf 918844280247222283) (lf 999903583229689918) (lf 11879456905)) (node (lf 137451705688234) (lf 136352864600136) (lf 137451705688234) (lf 137451705688234)) (node (lf 15101304989) (lf 8486457146985404858440) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 7231754255613330292744) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897477251082) (lf 11543085080) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125907571875973) (lf 9150422824656682041388) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132901) (lf 1008922872280514644) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178833) (lf 999873890375745544) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 7896044233139708969014) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 138001058430984) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 7674638249566820237332) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 109960223064088) (lf 693636810684973078) (lf 1106053)) (node (lf 1035923583015338118) (lf 7822257242551085383708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 8265060179407863906358) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 138004682342412) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 963864884028997643) (lf 1071953479477887014) (lf 1155085)) (node (lf 62126769446929) (lf 12214337590) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 112157702848576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249009888) (lf 1130511270421233712) (lf 17249009888) (lf 17249009888))) (node (node (lf 945840594210685075) (lf 116557292978260) (lf 8560172060188781084734) (lf 945840594210685075)) (node (lf 105015844192430) (lf 125358687682646) (lf 105015844192430) (lf 105015844192430)) (node (lf 123160269340830) (lf 109958679838792) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391789) (lf 675614715594063880) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 837769590141796376) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259987013) (lf 7822338316140471222316) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1026938370301657174) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178845) (lf 7674521151578461880332) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1089541) (lf 963856087935844363) (lf 936849887629803542) (lf 1089541)) (node (lf 837765199679471754) (lf 1116978477548437532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 8412724203990356328502) (lf 62128917192721) (lf 62128917192721)) (node (lf 991351) (lf 1130507970141470742) (lf 991351) (lf 991351))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012043) (lf 1071984265803923494) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (node (lf 16711950537) (lf 125351037190208) (lf 16711950537) (lf 16711950537)) (node (lf 3293449) (lf 936853183950094398) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 117655261069323) (lf 936859778536783942) (lf 1237015)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 1843421) (lf 112157300310092) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 7231889363602151653384) (lf 3350935) (lf 3350935))) (node (node (lf 1826975) (lf 1026938369496236056) (lf 1826975) (lf 1826975)) (node (lf 15638077641) (lf 9150539918246993887276) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 136347495776346) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 8191120057635816423436) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 524299) (lf 8560226081394077073430) (lf 11074117765)) (node (lf 130303739125925) (lf 9150539909450900865052) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 1008908577555349562) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1130525562596212762) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 112159514787904) (lf 7674728336952530599984) (lf 1187857)) (node (lf 1107986675685179542) (lf 868416) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869909) (lf 7822338331533634011208) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 1130525565817438282) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 123154631311456) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 8412535047308448284716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 8265105231896812109908) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 7231979435594699227144) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 102265050841116) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 1026915280557473836) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 137999045009434) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 8191264172823892541452) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 15436177510) (lf 7453340374375221149722) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 1116978477548830748) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 1026922976333479994) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 892989) (lf 1130517866820010022) (lf 892989) (lf 892989))) (node (node (lf 14027202705) (lf 1026930675263766600) (lf 909834889216999492) (lf 14027202705)) (node (lf 4362575931) (lf 123158993305676) (lf 4362575931) (lf 4362575931)) (node (lf 1008927826794610844) (lf 8265105225299742343240) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3391773) (lf 8559919828922833928200) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 13422362648) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182341) (lf 963864884029161516) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062977070778040484) (lf 9150611997831264501844) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375445) (lf 8191291192222633558024) (lf 3375445) (lf 3375445))) (node (node (lf 11611185315) (lf 7379472334386467536924) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301381) (lf 837769593363054646) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902862) (lf 137997836664840) (lf 16040902862) (lf 16040902862)) (node (lf 3539325) (lf 936849887495585812) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 117656804573208) (lf 7674584207470803320854) (lf 1597573)) (node (lf 58827831877675) (lf 837755300114546716) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 8265096208204882935862) (lf 14966989007) (lf 14966989007)) (node (lf 13651122103079349665842) (lf 1130500273425743892) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81000834017446539126980612) (lf 1026915279751708683) (lf 130854233096230) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 117659958689846) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967038103) (lf 1008922871206674496) (lf 14967038103) (lf 14967038103)) (node (lf 3227907) (lf 1130525564072607792) (lf 3227907) (lf 3227907))) (node (node (lf 46730922074117) (lf 1035944471588290644) (lf 130854634963006) (lf 46730922074117)) (node (lf 860289795624386718) (lf 136353804124246) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 8265096220299510841420) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 6272631650169745866760) (lf 3178801) (lf 3178801))) (node (node (lf 14832345229) (lf 102258876825624) (lf 14832345229) (lf 14832345229)) (node (lf 57729259986953) (lf 8412634126500250615852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 1117010363386036310) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375457) (lf 7453178237092054122508) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 85769020735499) (lf 7674701301061115166742) (lf 4630585349)) (node (lf 26941055131661) (lf 8265042150715703230492) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 8486529194683838267446) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974951) (lf 1130525562327777302) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 102258876825611) (lf 7453340383171314171946) (lf 1433745)) (node (lf 105015777091751) (lf 126456320278586) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475983048) (lf 1026943867054456896) (lf 136354475983048) (lf 136354475983048)) (node (lf 3244301) (lf 138004682752062) (lf 3244301) (lf 3244301))) (node (node (lf 47830836387863) (lf 125353386082394) (lf 130855843004486) (lf 47830836387863)) (node (lf 14161633475) (lf 15435907174) (lf 14161633475) (lf 14161633475)) (node (lf 2105569) (lf 1008918473831350348) (lf 2105569) (lf 2105569)) (node (lf 3473729) (lf 792708305905909768) (lf 3473729) (lf 3473729))) (node (node (lf 12819095703) (lf 1117010363385823256) (lf 12819095703) (lf 12819095703)) (node (lf 1044949476249731208) (lf 963864885371519020) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 123152819372128) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457387) (lf 7674638245168773726220) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 13690830859) (lf 747682205236772890) (lf 13221798021)) (node (lf 130303739076749) (lf 1026906483659063324) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 102262098100282) (lf 5839151123) (lf 5839151123)) (node (lf 141303956300009) (lf 1130500274499485732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3288473609) (lf 117653516058635) (lf 130853695438896) (lf 3288473609)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 8412634141893413404744) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 130855843307600) (lf 3293463) (lf 3293463))) (node (node (lf 153933305774088) (lf 125353654567012) (lf 153933305774088) (lf 153933305774088)) (node (lf 117111747289283) (lf 837764092986343468) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280612) (lf 963886876006727764) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162443) (lf 1071961174046130184) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 116558702215196) (lf 3422904355) (lf 3422904355)) (node (lf 59928820162629) (lf 9150620983040286703660) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 1130480481410842632) (lf 7315742797) (lf 7315742797)) (node (lf 3449251) (lf 675621312663830548) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79174032212100) (lf 16643981323) (lf 936833390257684506) (lf 79174032212100)) (node (lf 16040468655) (lf 109962706092076) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 1008908578629353530) (lf 14295916693) (lf 14295916693)) (node (lf 2056429) (lf 1130507971483648042) (lf 2056429) (lf 2056429))) (node (node (lf 3422724115) (lf 109960491778120) (lf 114361557975110) (lf 3422724115)) (node (lf 4362575901) (lf 13691125836) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1008916274136957000) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 6493920521460625080328) (lf 3195173) (lf 3195173))) (node (node (lf 837755303000948874) (lf 737304) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8412670170696942895236) (lf 1035922479140831276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1117009263874359380) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1071978766232436744) (lf 3490133) (lf 3490133))) (node (node (lf 15369347237) (lf 774704903854850076) (lf 15369347237) (lf 15369347237)) (node (lf 121509793800333) (lf 954863182198341686) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407076245678) (lf 1130531058946473992) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441023) (lf 7453367392674450538516) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 1044916484390305812) (lf 286725)) (node (lf 56628540137507) (lf 774704905331245084) (lf 56628540137507) (lf 56628540137507)) (node (lf 8707854109071898132620) (lf 1035927976698970166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527724592) (lf 1130496974353940492) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 221195) (lf 837764098019508268) (lf 101166076182564) (lf 221195)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 1035937872303685696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754267504860) (lf 1130525563669954602) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5570256915) (lf 112159514902604) (lf 1044946176573243466) (lf 5570256915)) (node (lf 4362592311) (lf 125358553464916) (lf 4362592311) (lf 4362592311)) (node (lf 52232909938719) (lf 8486529204579442917448) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260711) (lf 7674512142180183867400) (lf 3260711) (lf 3260711))) (node (node (lf 10478164998020038606868) (lf 917528) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 56630687899719) (lf 7896107278036934131756) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400238713586335782) (lf 117654858448982) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3490135) (lf 7674512144379207122956) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 9060614168) (lf 7010555464011580047382) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 963856087936139292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1071978771065200842) (lf 8412679167994082541622) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056403) (lf 1130517865612050452) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 837769590141796363) (lf 936839987327451174) (lf 112711552966797)) (node (lf 11289668611578869858322) (lf 12214681654) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711868629) (lf 1117009263874179136) (lf 16711868629) (lf 16711868629)) (node (lf 3449251) (lf 122058139672670) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 1117009264881107028) (lf 936856480001867844) (lf 117108525670547)) (node (lf 175926223028272) (lf 917594) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 8265105227498765598796) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 828753600028393480) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 123151745286168) (lf 6375596059) (lf 6375596059)) (node (lf 12101532526851584983048) (lf 7896161321232462676012) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66528037642343) (lf 1035953265466703962) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539297) (lf 8191102043237306908684) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 7674728322658879438870) (lf 4630683653)) (node (lf 33538124849165) (lf 918820093004709916) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 1116992771199942710) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 1130500273828397082) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 963872580610506763) (lf 101166881488944) (lf 1302663)) (node (lf 135802102669463) (lf 13690830912) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625001034) (lf 125351842578496) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211535) (lf 138004682801220) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145171) (lf 9329000538) (lf 1071984268622495824) (lf 118209782145171)) (node (lf 55531042021443) (lf 16643981424) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 9150611993433217990732) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 855785093397463048) (lf 3195205) (lf 3195205))) (node (node (lf 10604478608) (lf 136347495645208) (lf 10604478608) (lf 10604478608)) (node (lf 99739700883462732043010058) (lf 1035922479141044268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 9150621013826612281444) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408241) (lf 936849886958714892) (lf 3408241) (lf 3408241)))) (node (node (node (lf 581639) (lf 1106010) (lf 7453250302382673575962) (lf 581639)) (node (lf 1062946280693858444) (lf 1008892085954936860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 918836584605384762) (lf 14430134467) (lf 14430134467)) (node (lf 141303956185273) (lf 138004682539044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 7114063883) (lf 882809992917844030) (lf 11879456909)) (node (lf 11584834534455804051482) (lf 126457259802696) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 105180088500219139439820828) (lf 954873078205808712) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3522841) (lf 5460866824533992112136) (lf 3522841) (lf 3522841))) (node (node (lf 50031738707987) (lf 136348770959472) (lf 50031738707987) (lf 50031738707987)) (node (lf 112713432342661) (lf 8264979109117012951084) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497681061) (lf 116555749474388) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391821) (lf 8560172030501967134728) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 100344827939107644646129676) (lf 7379535399074901999670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 1130494775062216712) (lf 7315693645) (lf 7315693645)) (node (lf 3219847) (lf 7674593213570546450452) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 94567060045848) (lf 1071978767037743124) (lf 548883)) (node (lf 127005875298467) (lf 837755296893321244) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 7527172402059630149686) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 1130514566540247052) (lf 958547) (lf 958547))) (node (node (lf 1269899) (lf 954857688062918700) (lf 936838887815823396) (lf 1269899)) (node (lf 62126769446959) (lf 11543642156) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 1008918473160097856) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 138001058758704) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 112157702848523) (lf 130857454469224) (lf 10403111059)) (node (lf 105015911309487) (lf 136353669906516) (lf 105015911309487) (lf 105015911309487)) (node (lf 105784551419033653416149022) (lf 1035937872572366920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 6124994647185017716744) (lf 3244331) (lf 3244331))) (node (node (lf 10537361557) (lf 1026915279751708696) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768159698950) (lf 8486403088396713525292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1008923971792142422) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 7231799293808627335180) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 85771235622940) (lf 855785094336987158) (lf 1597587)) (node (lf 783720904639398026) (lf 1035913683047809052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 1026920777310224438) (lf 62128917192781) (lf 62128917192781)) (node (lf 958565) (lf 1130494776001740822) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 954863185621057590) (lf 1071967773129261094) (lf 7527046286980976582794)) (node (lf 12349374612) (lf 109963645616186) (lf 12349374612) (lf 12349374612)) (node (lf 15101239497) (lf 117654858416192) (lf 15101239497) (lf 15101239497)) (node (lf 3178761) (lf 1130511271360757822) (lf 3178761) (lf 3178761))) (node (node (lf 14295474325) (lf 1035945571099918422) (lf 1071967775142527044) (lf 14295474325)) (node (lf 5033730115) (lf 15033253984) (lf 5033730115) (lf 5033730115)) (node (lf 1843423) (lf 1008918473160212556) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 8191102041038283653128) (lf 3506491) (lf 3506491))) (node (node (lf 1302683) (lf 963882476215304216) (lf 1302683) (lf 1302683)) (node (lf 15638012101) (lf 8486457131592242069548) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 126450951569498) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457381) (lf 765688907164893196) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 12483387450) (lf 7674755344256643710998) (lf 11074084997)) (node (lf 97318390292645) (lf 8412670146501176623132) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 954865381221597242) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 137999044624410) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695903) (lf 102261695397899) (lf 8560145030894435418160) (lf 1695903)) (node (lf 855785096552431766) (lf 15033172032) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765570287405265141786) (lf 7517061184) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 16846274630) (lf 3326223) (lf 3326223))) (node (node (lf 963870385950048390) (lf 136348502523994) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 7822239236948668891180) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1117004865827848268) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 999900281473581064) (lf 3211591) (lf 3211591))) (node (node (lf 15033663632) (lf 7517061144) (lf 15033663632) (lf 15033663632)) (node (lf 112163810721930) (lf 1008900881645305900) (lf 112163810721930) (lf 112163810721930)) (node (lf 1630362445917470762) (lf 126451354255462) (lf 1630362445917470762) (lf 1630362445917470762)) (node (lf 3359091) (lf 882782497476739084) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 15301927012) (lf 828759098794573850) (lf 1122313)) (node (lf 4228259887) (lf 9150611967044938924060) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 954865383100809274) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 1130511269750145062) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 918844284475113544) (lf 1044939579503476798) (lf 14026940553)) (node (lf 137451705688218) (lf 116561923440716) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832804045) (lf 954873079279550536) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 630578719320277000) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897410068490) (lf 12214255640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 900814488306450476) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 9150593983432754987092) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211601) (lf 1044909887320539144) (lf 3211601) (lf 3211601))) (node (node (lf 1315075282931302404) (lf 6715389547731715719196) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130305886871749) (lf 837769592289312822) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 1130507969201946632) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 8560081965106489327636) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 112159246352408) (lf 7453178242589612261398) (lf 1138821)) (node (lf 1035927981061849222) (lf 7896044218846057807900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 8412634131997808754742) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 1130485979774369812) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 94564040146951) (lf 855785095410728998) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 109963377180726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 1117004865827602496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 138000521019440) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 116557561413716) (lf 1071964476204941374) (lf 1220629)) (node (lf 105015844192414) (lf 126458199326806) (lf 105015844192414) (lf 105015844192414)) (node (lf 123160269275294) (lf 1117002666804592712) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440941) (lf 7674521149379438624776) (lf 3440941) (lf 3440941))) (node (node (lf 121506572230805) (lf 100059853537304) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 7896125292435443646508) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999206) (lf 9150611998930776129622) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3293535) (lf 8559964867118130970636) (lf 3293535) (lf 3293535)))) (node (node (node (lf 872488965) (lf 85767946993675) (lf 1044936278686892054) (lf 872488965)) (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1008906379203444790) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 137998776188950) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 100064618741814) (lf 7010555475006696325162) (lf 1187979)) (node (lf 30239992635415) (lf 12482986042) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159665344712) (lf 7114276928) (lf 123159665344712) (lf 123159665344712)) (node (lf 3326217) (lf 1130517868430622782) (lf 3326217) (lf 3326217))) (node (node (lf 30238247673875) (lf 1117010364392734806) (lf 999910174259494982) (lf 30238247673875)) (node (lf 13624713411) (lf 15301689444) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 112157702963276) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 765686708141637640) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 1035945568885194776) (lf 10671579287) (lf 10671579287)) (node (lf 14027399305) (lf 963864884297777196) (lf 14027399305) (lf 14027399305)) (node (lf 128108608659657) (lf 136347495825498) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359083) (lf 8560054939110678544396) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 1138752) (lf 1071971070590451734) (lf 13221601413)) (node (lf 130303739125901) (lf 8412679153700431380508) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 1026922976333267002) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 138004682457114) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 116553870213131) (lf 8560172052492199690288) (lf 1140957193)) (node (lf 1107989974220062870) (lf 917568) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869901) (lf 7896125307828606435400) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 138004682850378) (lf 3211543) (lf 3211543))) (node (node (lf 153933305790484) (lf 123152819290123) (lf 153933305790484) (lf 153933305790484)) (node (lf 112713432342723) (lf 819749697295401004) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876069) (lf 8412679184486756958292) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 855758700689211400) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 10469507100) (lf 2886000675) (lf 2886000675)) (node (lf 51132727140427) (lf 9150611975841031946284) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941613) (lf 138001460928574) (lf 1941613) (lf 1941613)) (node (lf 3375481) (lf 1071967771384430604) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760533807327459983364) (lf 1106026) (lf 7674701303260138422298) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 100067101294636) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726246480931749908) (lf 1035930175722438714) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 761917) (lf 1130525563401519142) (lf 761917) (lf 761917))) (node (node (lf 1204243) (lf 1026930672914726923) (lf 936856486981271620) (lf 1204243)) (node (lf 4094124077) (lf 125358016593996) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 8486466154184659615816) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 5534689829625983565832) (lf 3440925) (lf 3440925))) (node (node (lf 6862900449933387776138) (lf 13690830872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670172896167502018) (lf 94564040310828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1044961022799544484) (lf 1035944469642133588) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391829) (lf 8560226073697495678984) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565667) (lf 7527046286976412385308) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 9150422830154240180278) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 1130514566271811592) (lf 16040902830) (lf 16040902830)) (node (lf 3359103) (lf 1044936278552674324) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 9060433944) (lf 747680006213517334) (lf 1138823)) (node (lf 58827831894059) (lf 9150422815860589019164) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 8412670160794827784246) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 1130507970007253012) (lf 2056439) (lf 2056439))) (node (node (lf 112710479126669) (lf 1035922481624170540) (lf 1071961176059396134) (lf 112710479126669)) (node (lf 97318457409680) (lf 12214550582) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577650839) (lf 1026937269984591936) (lf 16577650839) (lf 16577650839)) (node (lf 3252619) (lf 138004682637360) (lf 3252619) (lf 3252619))) (node (node (lf 83418980732527781374738436) (lf 116555346771979) (lf 8191291221909447508030) (lf 83418980732527781374738436)) (node (lf 35738356260913) (lf 15033172058) (lf 35738356260913) (lf 35738356260913)) (node (lf 53332690051153) (lf 8412670172889455689804) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195187) (lf 828752500516749320) (lf 3195187) (lf 3195187))) (node (node (lf 990878240020267148) (lf 102262098051096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874309) (lf 8486421102795223040044) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1035951066443415642) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 1071941383104970764) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 85769423388683) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 33538124898341) (lf 7822338307344378200092) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085573325) (lf 1026920777712959542) (lf 123709085573325) (lf 123709085573325)) (node (lf 974935) (lf 138004682424342) (lf 974935) (lf 974935))) (node (node (lf 1695889) (lf 102263910039610) (lf 1071961176327831594) (lf 1695889)) (node (lf 105015777091735) (lf 12483117114) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354475966664) (lf 123152416636992) (lf 136354475966664) (lf 136354475966664)) (node (lf 3260685) (lf 138001863196740) (lf 3260685) (lf 3260685))) (node (node (lf 47832447000599) (lf 125351037190155) (lf 1044957166320730182) (lf 47832447000599)) (node (lf 15235375299) (lf 15435956326) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 1008918474234003532) (lf 17248821457) (lf 17248821457)) (node (lf 3506497) (lf 7453277314084833198088) (lf 3506497) (lf 3506497))) (node (node (lf 14966579351) (lf 123151745499160) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 963864885774172204) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 1117015860944126048) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506539) (lf 8560081960708442816524) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 6494019610548032061466) (lf 1105927)) (node (lf 792728653582860428) (lf 85769423896604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 1116994970222854202) (lf 6107586579) (lf 6107586579)) (node (lf 17249018103) (lf 1130507971080994852) (lf 17249018103) (lf 17249018103))) (node (node (lf 5435957257) (lf 6040322059) (lf 1071967773800349744) (lf 5435957257)) (node (lf 34638710399019) (lf 117661166649416) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 8486421118188385828936) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 138004682899536) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 125351842578443) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 7527109346167288709164) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678058756990325784612) (lf 9150548947436481200212) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195211) (lf 882780298453483528) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 117658213859356) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 94565517049900) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 1130484879457419272) (lf 7315742765) (lf 7315742765)) (node (lf 3473785) (lf 7674521155976508391444) (lf 3473785) (lf 3473785)))) (node (node (node (lf 900799099506311300) (lf 16644137080) (lf 7010528450110397169700) (lf 900799099506311300)) (node (lf 11745452199) (lf 112161729380396) (lf 11745452199) (lf 11745452199)) (node (lf 117112149942421) (lf 954873077803057216) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 1130511270018580522) (lf 2056413) (lf 2056413))) (node (node (lf 1812127763) (lf 109960223391816) (lf 122058139484230) (lf 1812127763)) (node (lf 4094009373) (lf 136353133035596) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 109958277054536) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 828743704423596040) (lf 3227941) (lf 3227941))) (node (node (lf 837756402512576650) (lf 15033171992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 94565114052652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 1117009263874408532) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 1071984263790657544) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565637) (lf 8264916049926136627228) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886822541) (lf 963870381587300406) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407076245678) (lf 138004682309640) (lf 131407076245678) (lf 131407076245678)) (node (lf 3473791) (lf 7674728321559367811092) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 117656804573195) (lf 7674755343157132083220) (lf 548869)) (node (lf 10846928735012479320070) (lf 9150359765465805717532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 100062672191542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312604388730732592) (lf 1130500272888872972) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 352267) (lf 94562295316491) (lf 7674701308757696561188) (lf 352267)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 109958276907072) (lf 1761367) (lf 1761367)) (node (lf 7986733119) (lf 1130531061228175402) (lf 7986733119) (lf 7986733119))) (node (node (lf 10134659219) (lf 1008918473160097803) (lf 1044949475108126800) (lf 10134659219)) (node (lf 4228341815) (lf 126458065109076) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 1026930673317609544) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 8191020976244990836744) (lf 3309863) (lf 3309863))) (node (node (lf 10478164998020038606860) (lf 16643981336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 56630687883331) (lf 900814489514475564) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 117655261102166) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 6124994649384040972300) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 136348502523928) (lf 7674638250666331865110) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 85767947288604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 963870383332311094) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1130525562193559572) (lf 1859795) (lf 1859795))) (node (node (lf 6346382602072256233604) (lf 100059853537291) (lf 999890383050162214) (lf 6346382602072256233604)) (node (lf 12416491669) (lf 12214730806) (lf 12416491669) (lf 12416491669)) (node (lf 15101255881) (lf 117653784674368) (lf 15101255881) (lf 15101255881)) (node (lf 3482023) (lf 138003608961118) (lf 3482023) (lf 3482023))) (node (node (lf 14295408787) (lf 117656804606038) (lf 999906875724578884) (lf 14295408787)) (node (lf 175926223011888) (lf 16643981402) (lf 175926223011888) (lf 175926223011888)) (node (lf 193520556802128) (lf 8412679180088710447180) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391803) (lf 7231871349203642138632) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 7114063896) (lf 4228112407) (lf 4228112407)) (node (lf 12101532530700077006856) (lf 954857685043019820) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129454243913) (lf 125351439925338) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375461) (lf 828755799320117260) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 936831191234428950) (lf 4630814725)) (node (lf 90673421238059478307651620) (lf 918820093407363100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1008921229322191048) (lf 1116992771199991862) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 138001058578458) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 102263641817146) (lf 1044936280431722544) (lf 1433735)) (node (lf 105015642742935) (lf 14227767360) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 1117018059967332416) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 138002265882694) (lf 3244303) (lf 3244303))) (node (node (lf 118209782210711) (lf 9060614234) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 6863008545114027376684) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024067) (lf 1035940071595622476) (lf 6913024067) (lf 6913024067)) (node (lf 3227973) (lf 882806691161735176) (lf 3227973) (lf 3227973))) (node (node (lf 123155906789520) (lf 123152819290136) (lf 123155906789520) (lf 123155906789520)) (node (lf 927853687049044106) (lf 94565114265644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930564976683) (lf 125351842627684) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457393) (lf 1044936278015803404) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122439) (lf 1138778) (lf 7674611231267590848538) (lf 1122439)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7896161328929044070458) (lf 14430134419) (lf 14430134419)) (node (lf 17249018041) (lf 1130496976098770982) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940557) (lf 9329000512) (lf 104465953243198) (lf 14026940557)) (node (lf 11584834534455803985946) (lf 13422641224) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305045) (lf 8265096218100487585864) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 5682227753418909384712) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 10469212184) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 837764095804915756) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 1117009263874228308) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457357) (lf 1071964472581062664) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 10469851164) (lf 15235113123) (lf 15235113123)) (node (lf 100344827939109294114897932) (lf 7527109351664846848054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693613) (lf 1130496974085505032) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 8191102047635353419796) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 94560952975371) (lf 6125012669280108625942) (lf 548899)) (node (lf 127005875364007) (lf 7379535384781250838556) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 900819987072614454) (lf 5436465223) (lf 5436465223)) (node (lf 958515) (lf 1130517865075179532) (lf 958515) (lf 958515))) (node (node (lf 1400971) (lf 954857684640038923) (lf 1044925280483328036) (lf 1400971)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907479) (lf 1026932871938015296) (lf 65427317907479) (lf 65427317907479)) (node (lf 25636356158) (lf 855780694075883568) (lf 25636356158) (lf 25636356158))) (node (node (lf 14161207443) (lf 1117004866834595916) (lf 882809985267433534) (lf 14161207443)) (node (lf 105015911309471) (lf 14362034262) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269340878) (lf 1035937872975020104) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309867) (lf 828744803935240200) (lf 3309867) (lf 3309867))) (node (node (lf 10537361549) (lf 94565113888792) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 900814490588217388) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 9150593984532266614870) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 675616914617319436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 900805696709787676) (lf 882806692101259286) (lf 1597603)) (node (lf 837765199746654346) (lf 85769021030428) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192777) (lf 100062672404534) (lf 62128917192777) (lf 62128917192777)) (node (lf 958549) (lf 1130496975025029142) (lf 958549) (lf 958549))) (node (node (lf 7527046286980775231620) (lf 963870384875814966) (lf 8191291208715307974694) (lf 7527046286980775231620)) (node (lf 1343636) (lf 112162668904506) (lf 1343636) (lf 1343636)) (node (lf 16711950549) (lf 1117010363385823296) (lf 16711950549) (lf 16711950549)) (node (lf 3211529) (lf 138001460543550) (lf 3211529) (lf 3211529))) (node (node (lf 14295408773) (lf 117654858416139) (lf 8191291225207982391364) (lf 14295408773)) (node (lf 5570601027) (lf 15033303136) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 1026932871938129996) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 8560036922513145774088) (lf 3522875) (lf 3522875))) (node (node (lf 1302679) (lf 1026932871938015256) (lf 1302679) (lf 1302679)) (node (lf 13490495625) (lf 954857686116761644) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738633) (lf 126451354222682) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 7453250294686092181516) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 524295) (lf 8191264178321450680342) (lf 13221568645)) (node (lf 97318390292621) (lf 954848890023739420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322158224) (lf 963872580610555962) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 1130514567479771162) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 102263910383674) (lf 1071961176730484784) (lf 1695919)) (node (lf 1107989974287311014) (lf 15301640256) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810525) (lf 136347495776320) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 1130517869235929162) (lf 3178773) (lf 3178773))) (node (node (lf 963870386419851398) (lf 123154362876000) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042021381) (lf 7896026213243641315372) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 1117004865827897420) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 1044936277747367944) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 94568469331996) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 1008900882047959084) (lf 113263322349706) (lf 113263322349706)) (node (lf 1630362445917274154) (lf 1117019159479058534) (lf 1630362445917274154) (lf 1630362445917274154)) (node (lf 3391859) (lf 7453367388276404027404) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852209157) (lf 15436144742) (lf 909828290133966874) (lf 40133852209157)) (node (lf 3154468903) (lf 1035913683719208988) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509879364) (lf 963872580879171642) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958525) (lf 137999849930790) (lf 958525) (lf 958525))) (node (node (lf 1450129) (lf 954873077803057163) (lf 130854635896894) (lf 1450129)) (node (lf 1126004372998013082) (lf 117661435084876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832803997) (lf 9150539933640156676168) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 7453115184498247565320) (lf 3326235) (lf 3326235))) (node (node (lf 87421711769747) (lf 12482723864) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289221) (lf 918828887084367916) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 1026937270387376212) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 7674755336560062316552) (lf 3244369) (lf 3244369))) (node (node (lf 10773348923200854310916) (lf 6862963500321660567580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 8264979114614571089974) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1130511267736879112) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 855785094202769428) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 116557292929048) (lf 7674539171474529533974) (lf 1204357)) (node (lf 1035927981531652230) (lf 8412553052910864777244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 9150503894947532996662) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 1130494775867523092) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 94564040146955) (lf 101166210400294) (lf 80999653353768227677749252)) (node (lf 97318457409680) (lf 112162400469046) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104419007622332438) (lf 963886874261880896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 1130514568956166192) (lf 3187075) (lf 3187075))) (node (node (lf 46730922074131) (lf 1026937272333533268) (lf 936853181466984510) (lf 46730922074131)) (node (lf 105015844126878) (lf 14362165334) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008928926440472734) (lf 1117002666804641864) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 8559964864919107715080) (lf 3457325) (lf 3457325))) (node (node (lf 10537312397) (lf 900819985864507416) (lf 10537312397) (lf 10537312397)) (node (lf 57729796874311) (lf 918828888023990316) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108013067185963174) (lf 9150621006130030886998) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 1026906483658555403) (lf 130854232965142) (lf 1409359877)) (node (lf 26941055131685) (lf 7822320292945868685340) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 1008906379606097974) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 1130514567211335702) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 100063074762763) (lf 8560081977201117233194) (lf 1187975)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475983060) (lf 7516930112) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178765) (lf 1130525565012131902) (lf 3178765) (lf 3178765))) (node (node (lf 47830433718291) (lf 123151745499147) (lf 999913472794427462) (lf 47830433718291)) (node (lf 14161584323) (lf 15301738596) (lf 14161584323) (lf 14161584323)) (node (lf 17248821457) (lf 1117004865827717196) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 8560054936911655288840) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 117654858416152) (lf 12819095707) (lf 12819095707)) (node (lf 128107132035209) (lf 8265105209906579554348) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1026943867859796064) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391851) (lf 1071950179198124044) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 1071978767171960854) (lf 11074183301)) (node (lf 97318390243469) (lf 963856089278496796) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1035930175722225722) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 1130494776941264932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473613) (lf 116557561364544) (lf 936845484885590064) (lf 3288473613)) (node (lf 16711622839) (lf 16643981376) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 918844281186779208) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 1130525566220091472) (lf 3227927) (lf 3227927))) (node (node (lf 1261021641035644936) (lf 125353386131556) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 117111478853827) (lf 819749697698054188) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731139018789) (lf 8486466160781729382484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457353) (lf 7674701293364533772296) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 109961632350236) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 1035922479409578028) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 16845283398) (lf 7584194667) (lf 7584194667)) (node (lf 3408249) (lf 1071971069919363084) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 1138800) (lf 8191210137324945391642) (lf 9740205138888510980100)) (node (lf 11879702695) (lf 102266124582956) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509764628) (lf 102261695660090) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1711431637323710524) (lf 138004682555430) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1543675923) (lf 1035937874518523976) (lf 1044942878038360132) (lf 1543675923)) (node (lf 4094124061) (lf 126457528238156) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 963880278534307912) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 6051198663690790535176) (lf 3490077) (lf 3490077))) (node (node (lf 711654513434574986) (lf 14227767320) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7822338331541218279556) (lf 1008900880973955116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062975421309026468) (lf 1035944470044786772) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424597) (lf 1071971069650927624) (lf 3424597) (lf 3424597))) (node (node (lf 15369281699) (lf 7822194192156302082076) (lf 15369281699) (lf 15369281699)) (node (lf 114912724033677) (lf 900819985864589366) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 1130517864806744072) (lf 131407076245678) (lf 131407076245678)) (node (lf 3383707) (lf 7674701299961603538964) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 123154362794008) (lf 7674593214670058078230) (lf 1204359)) (node (lf 58827831861283) (lf 900805692213428252) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 954863184077553718) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 137998641971220) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 94565113888779) (lf 882796791127900198) (lf 112711552868493)) (node (lf 11879694480) (lf 123157516910646) (lf 11879694480) (lf 11879694480)) (node (lf 1108007568553951382) (lf 1035944469373550656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 104465953628222) (lf 3260675) (lf 3260675))) (node (node (lf 10182981044251920580612) (lf 116555749425163) (lf 8560226103384309628990) (lf 10182981044251920580612)) (node (lf 1441187619047702576) (lf 15301640282) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 954875278705459276) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277107) (lf 7231862342004387381256) (lf 3277107) (lf 3277107))) (node (node (lf 1302559) (lf 109955995140120) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 918828889097732140) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243941) (lf 123152416637018) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440993) (lf 7010501415318493364236) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 8560145016600784257046) (lf 2483134469)) (node (lf 24741897609229) (lf 7896125283639350624284) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 1026920778115612726) (lf 123709085573321) (lf 123709085573321)) (node (lf 974903) (lf 1130493676758532122) (lf 974903) (lf 974903))) (node (node (lf 1302667) (lf 900822189384204346) (lf 882798990151155754) (lf 1302667)) (node (lf 135802505339063) (lf 12483166266) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189259) (lf 123152819290176) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293453) (lf 936856482484977732) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 125353654517850) (lf 130856782643270) (lf 84022336846697872777953286)) (node (lf 1017928978064244931) (lf 136354877866086) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859683) (lf 9150593979034708475980) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7674638242969750470664) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 125351037190168) (lf 14966841503) (lf 14966841503)) (node (lf 58829979623499) (lf 9150548925446248644652) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 1117015860944175200) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539307) (lf 1071953477733056524) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 14227767307) (lf 7010528444612839030810) (lf 73735)) (node (lf 1062946280693907620) (lf 1116978477548650524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 900822186095870010) (lf 14430150867) (lf 14430150867)) (node (lf 136905775456441) (lf 1130514568150859812) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 9328869440) (lf 1071971072335282224) (lf 5436219409)) (node (lf 34638576115755) (lf 13422510152) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 918844282260521032) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 130856782831710) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 7822257251347178405932) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 1008922871206723668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244363) (lf 7453367386077380771848) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 10469720092) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947140) (lf 1116987273641803820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 1130485978969063432) (lf 7584194661) (lf 7584194661)) (node (lf 3506553) (lf 738671707447132180) (lf 3506553) (lf 3506553)))) (node (node (node (lf 900799099506311300) (lf 819749699241558060) (lf 8560054952304818077732) (lf 900799099506311300)) (node (lf 12819226795) (lf 116559775957036) (lf 12819226795) (lf 12819226795)) (node (lf 14832804037) (lf 963880277192015936) (lf 14832804037) (lf 14832804037)) (node (lf 2105581) (lf 138000118366250) (lf 2105581) (lf 2105581))) (node (node (lf 3422740499) (lf 954875280517398604) (lf 127555697705030) (lf 3422740499)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 109958679707720) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 15301640216) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167501956) (lf 94565516705836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 56631493189671) (lf 1008923970718351446) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 7231790286609372577804) (lf 3359063) (lf 3359063))) (node (node (lf 15369281669) (lf 8412490002516081475612) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132676) (lf 100061598449718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454063665) (lf 1130488178260787212) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506559) (lf 909808493555925012) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155659) (lf 1105944) (lf 8191291198819703324692) (lf 155659)) (node (lf 10847144907794593103878) (lf 8412535038512355262492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898083468) (lf 100063074844726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 1130507969470382092) (lf 974965) (lf 974965))) (node (node (lf 614411) (lf 94567328645164) (lf 882795691616272420) (lf 614411)) (node (lf 8781505959783715651750) (lf 126455380754476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 109958679560256) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636552798) (lf 138004682588202) (lf 25636552798) (lf 25636552798))) (node (node (lf 10403094675) (lf 112157300195339) (lf 130855843856464) (lf 10403094675)) (node (lf 4228341807) (lf 14227947604) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 1026930673720262728) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 8559955857719852957704) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663780156267462668) (lf 900814488306286616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98530627489893313900199942) (lf 8265042159511796252716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643239) (lf 1117010363385856086) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 6272568601973985820684) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 819740897712504843) (lf 8560081966206000955414) (lf 1597579)) (node (lf 102816082665643) (lf 1008892084880932892) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750395977) (lf 9150548930943806783542) (lf 53331750395977) (lf 53331750395977)) (node (lf 137455464104146) (lf 138004682407956) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 7526974222789667537028) (lf 900819990092513334) (lf 1044926379994955814) (lf 7526974222789667537028)) (node (lf 1507492) (lf 136351656640566) (lf 1507492) (lf 1507492)) (node (lf 16711950551) (lf 1008923970718318656) (lf 16711950551) (lf 16711950551)) (node (lf 3514795) (lf 138004280049768) (lf 3514795) (lf 3514795))) (node (node (lf 10537312389) (lf 1008923970718318603) (lf 1044942872669372484) (lf 10537312389)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 963882477557563468) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 747672309632122888) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 963880277192015896) (lf 6375596055) (lf 6375596055)) (node (lf 14027399365) (lf 8265096202707324796972) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 125351842578522) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 7010528436916257636364) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 12214255627) (lf 999881586957139990) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 9150503880653881835548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8265082710607389065360) (lf 900822184887844922) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 1130507970409906202) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695879) (lf 102260621656075) (lf 7453340386469849055280) (lf 1695879)) (node (lf 135802505322647) (lf 14362001472) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955624935450) (lf 126450951569472) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260687) (lf 138002668585030) (lf 3260687) (lf 3260687))) (node (node (lf 819742003734659206) (lf 7516930059) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505183301) (lf 819749694476828716) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 1035940071998275660) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 101164197134344) (lf 3342661) (lf 3342661))) (node (node (lf 15033680028) (lf 125351439925272) (lf 15033680028) (lf 15033680028)) (node (lf 927853687049044106) (lf 94565516918828) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 1117018059967381604) (lf 58830516477995) (lf 58830516477995)) (node (lf 3482023) (lf 7453340366678639755276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 15033491552) (lf 8560054946807259938842) (lf 1237127)) (node (lf 3288719403) (lf 8486529180390187106332) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 8412670162993851039802) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712016057) (lf 1130500274633703462) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187977) (lf 7516717067) (lf 936853188446388286) (lf 1187977)) (node (lf 105015911211163) (lf 13422690376) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 8412670170690432434248) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 828739306377019400) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 85769423388696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111478853765) (lf 837764096207568940) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307766132933) (lf 1008922871877861460) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490125) (lf 936823494653034504) (lf 3490125) (lf 3490125))) (node (node (lf 1017906985415508131) (lf 10469900316) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 114912724082885) (lf 7822257256844736544822) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1130500272620437512) (lf 7315497005) (lf 7315497005)) (node (lf 3391869) (lf 792714902975676436) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266648) (lf 7010456384819777716246) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 7527109337371195686940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 918834385582129206) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 1130525561656688652) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 963864887317676076) (lf 1071984265669705764) (lf 1663115)) (node (lf 62125695672337) (lf 102266795671606) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 112157300195392) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 1130507971886301232) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 963886877550231636) (lf 7674728344649111994430) (lf 14161240211)) (node (lf 860289795624386718) (lf 123159664394326) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926440472734) (lf 9150620998433449492552) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375405) (lf 7231799291609604079624) (lf 3375405) (lf 3375405))) (node (node (lf 14832345243) (lf 94565516541976) (lf 14832345243) (lf 14832345243)) (node (lf 44535120453701) (lf 900814490990870572) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365787996386) (lf 1026938369899003990) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539291) (lf 7453160222693544607756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 101165136658454) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 85769423683612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843385361) (lf 1116992771199811638) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 1130500273559961622) (lf 2023543) (lf 2023543))) (node (node (lf 253963) (lf 100061598367755) (lf 8560226090190170095654) (lf 253963)) (node (lf 12349374612) (lf 116560715481146) (lf 12349374612) (lf 12349374612)) (node (lf 16711852233) (lf 123151745499200) (lf 16711852233) (lf 16711852233)) (node (lf 3227913) (lf 1130514569895690302) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 117656804786262) (lf 8560226106682844512324) (lf 954848892909928580)) (node (lf 6644342851) (lf 136354475212896) (lf 6644342851) (lf 6644342851)) (node (lf 15101305041) (lf 1035940071327088716) (lf 15101305041) (lf 15101305041)) (node (lf 3309887) (lf 6494019600652427411464) (lf 3309887) (lf 3309887))) (node (node (lf 1564831) (lf 1026937269984591896) (lf 1564831) (lf 1564831)) (node (lf 128106595131529) (lf 954857686519414828) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 7517061210) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359079) (lf 7674611223571009454092) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000375941) (lf 1105984) (lf 8191291199919214952470) (lf 10000375941)) (node (lf 95119232770189) (lf 954848890426392604) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229187940496) (lf 102260621705274) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 1130517866014703642) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842271574581133446) (lf 102262098051083) (lf 882802288686039088) (lf 7600842271574581133446)) (node (lf 1107989974287310998) (lf 15435874368) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510321755) (lf 136347495825472) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 999910175803162698) (lf 3195157) (lf 3195157))) (node (node (lf 7896026205551422750854) (lf 123152416636939) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926090784102505085681668) (lf 8264961094718503436332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 963886874530332756) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 130854232850440) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1026915280154820652) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 136347495825514) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3424627) (lf 909804095509413900) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40133852274697) (lf 15435874315) (lf 1044936278955327514) (lf 40133852274697)) (node (lf 4228243499) (lf 85769424027676) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879316) (lf 9150548933142830039098) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 893021) (lf 1130514568285077542) (lf 893021) (lf 893021))) (node (node (lf 1712273) (lf 109960491647048) (lf 107764488126532) (lf 1712273)) (node (lf 137451504222362) (lf 13690945612) (lf 137451504222362) (lf 137451504222362)) (node (lf 14832738461) (lf 963880277460566088) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 7674476113383164837896) (lf 3375389) (lf 3375389))) (node (node (lf 102815008792731) (lf 524312) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840311429) (lf 954857684640202796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062977070778040516) (lf 1026937270790029396) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342673) (lf 8560199052099731406856) (lf 3342673) (lf 3342673))) (node (node (lf 1315106069256880132) (lf 774704902110019612) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871693) (lf 8486340043499488362550) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307430383788) (lf 74774642999304) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506557) (lf 101165002440724) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 117653515730951) (lf 8191048005539336503318) (lf 1335429)) (node (lf 1400875) (lf 837755299711893532) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 954863182601158710) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1130496974890811412) (lf 679987) (lf 679987))) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 1044936279760633894) (lf 81000833945388945089052676)) (node (lf 11879694508) (lf 116560447045686) (lf 11879694508) (lf 11879694508)) (node (lf 14430134423) (lf 116554273030208) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 1130517867491098672) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 1026937272601968724) (lf 1044939574134489150) (lf 46731190542357)) (node (lf 105015575691422) (lf 14362214486) (lf 105015575691422) (lf 105015575691422)) (node (lf 122609909481630) (lf 954875277229064268) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522861) (lf 693629114103578632) (lf 3522861) (lf 3522861))) (node (node (lf 14832345237) (lf 100062672109592) (lf 14832345237) (lf 14832345237)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996326) (lf 1117010363385987158) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342687) (lf 7231817308207136849932) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 1035913685262712860) (lf 7231979443291280621590) (lf 2483101701)) (node (lf 33538393350187) (lf 900805693421453340) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298454544) (lf 9150593966940080570422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 1130517865746268182) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1116992772206690358) (lf 1044936280029069354) (lf 1302673)) (node (lf 11437512784544503578646) (lf 125356808634426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136353804878024) (lf 136347495645248) (lf 136353804878024) (lf 136353804878024)) (node (lf 3195149) (lf 1130531062570352702) (lf 3195149) (lf 3195149))) (node (node (lf 30238650343447) (lf 125351037190151) (lf 1044949469739221062) (lf 30238650343447)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 1843409) (lf 8412724216084984234060) (lf 1843409) (lf 1843409)) (node (lf 3440961) (lf 7231916385199915925512) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 117655261069336) (lf 14966579355) (lf 14966579355)) (node (lf 15638012041) (lf 8412679162496524402732) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 9150612004428334268512) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441003) (lf 7010555458514021908492) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 13422911560) (lf 1071984264730181654) (lf 13221666949)) (node (lf 130304007577765) (lf 9150548916650155622428) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 102261695447098) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161204) (lf 1130496975964553252) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957261) (lf 117656804573248) (lf 1044931877553094704) (lf 5435957261)) (node (lf 16644513974) (lf 112163608428616) (lf 16644513974) (lf 16644513974)) (node (lf 6510321749) (lf 8265060189303468556360) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 1130531063778312272) (lf 3277079) (lf 3277079))) (node (node (lf 153933305790472) (lf 125351439925259) (lf 153933305790472) (lf 153933305790472)) (node (lf 125907571876035) (lf 9150404810258172526636) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280644) (lf 963886875604074580) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490121) (lf 8560145008904202862600) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 112160655638556) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 1035922479812231212) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 16846274677) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 1071984264059093004) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205143287027277830) (lf 16644104312) (lf 7674728324857902694426) (lf 9740205143287027277830)) (node (lf 12819243183) (lf 11543248940) (lf 12819243183) (lf 12819243183)) (node (lf 14295916741) (lf 102262098313274) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 1130500274902138922) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 109958276907019) (lf 130855038550084) (lf 1812111379)) (node (lf 4362575917) (lf 13691076684) (lf 4362575917) (lf 4362575917)) (node (lf 6510338139) (lf 963880278936961096) (lf 6510338139) (lf 6510338139)) (node (lf 3522845) (lf 6124985639985762959368) (lf 3522845) (lf 3522845))) (node (node (lf 837756402579759242) (lf 14362001432) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8412634141899923931268) (lf 1026915279751872556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070777794724) (lf 116555749605460) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473749) (lf 8560289124092278980616) (lf 3473749) (lf 3473749))) (node (node (lf 11611185285) (lf 7895981168451274506268) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323533) (lf 918834384642506806) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040706222) (lf 1130525561388253192) (lf 16040706222) (lf 16040706222)) (node (lf 3408255) (lf 882786895523250196) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 125353386082328) (lf 8191102048734865047574) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 918820090991345692) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 963870381855916086) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 1130514567077117972) (lf 2023635) (lf 2023635))) (node (node (lf 112710479093893) (lf 94567328989228) (lf 7674728331454972461094) (lf 112710479093893)) (node (lf 11879678096) (lf 125356540198966) (lf 11879678096) (lf 11879678096)) (node (lf 15101255893) (lf 116555346772032) (lf 15101255893) (lf 15101255893)) (node (lf 3318163) (lf 16845832262) (lf 3318163) (lf 3318163))) (node (node (lf 10182981046450943836164) (lf 116557561593940) (lf 1071971073274806334) (lf 10182981046450943836164)) (node (lf 175926223028284) (lf 15435874394) (lf 175926223028284) (lf 175926223028284)) (node (lf 193520556818524) (lf 9150539935839179931724) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359031) (lf 6272640657369000624136) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 116553870213144) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 918828889500385324) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 123152819290202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 8560027917512914272268) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 11543830572) (lf 882787995034877974) (lf 4630618117)) (node (lf 33538393350181) (lf 918820091930968092) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556937) (lf 9150611981338590085174) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798679) (lf 1130494776270176282) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 954865384912748602) (lf 1071967773397696554) (lf 1433739)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 1117015860944044096) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326221) (lf 1130517868833275972) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 126452897726554) (lf 130857453813830) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 917610) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1026932872340865100) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 8191147077034557440008) (lf 3547567) (lf 3547567))) (node (node (lf 15100797085) (lf 7114276888) (lf 15100797085) (lf 15100797085)) (node (lf 58829979639883) (lf 1008900880974168108) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 1035953265735155812) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 882806691430170636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 14362402902) (lf 7231889373497756303386) (lf 188423)) (node (lf 1062946280693907596) (lf 8412724189696705167388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 8486403096093294919738) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 1130517866685792292) (lf 16712130745) (lf 16712130745))) (node (node (lf 9731940489) (lf 123151745286155) (lf 1071978768916791344) (lf 9731940489)) (node (lf 34638576050203) (lf 123158724870216) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 9150503904843137646664) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 138004683014238) (lf 3424537) (lf 3424537))) (node (node (lf 50029859659795) (lf 7517061131) (lf 50029859659795) (lf 50029859659795)) (node (lf 117111747322053) (lf 7896044227642150830124) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304034852) (lf 1026937269984641108) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342667) (lf 7674728314962298044424) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 123155772080156) (lf 15235063971) (lf 15235063971)) (node (lf 100344827885064449117683724) (lf 1116987273641852972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194637) (lf 1130488177992351752) (lf 7584194637) (lf 7584194637)) (node (lf 3539321) (lf 7674584206371291693076) (lf 3539321) (lf 3539321)))) (node (node (node (lf 109960827576454) (lf 837764092583575559) (lf 7010555471708161441828) (lf 109960827576454)) (node (lf 16040452267) (lf 117659287601196) (lf 16040452267) (lf 16040452267)) (node (lf 14832803989) (lf 109957203165248) (lf 14832803989) (lf 14832803989)) (node (lf 2105565) (lf 1130514568553513002) (lf 2105565) (lf 2105565))) (node (node (lf 5570224147) (lf 963882479503720524) (lf 15973417030) (lf 5570224147)) (node (lf 35738356244535) (lf 14227816532) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 1008916274808094792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 666607516339306504) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 15435874328) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359235) (lf 1116987273641459756) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427854647335) (lf 1026938369496268886) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 666609715362562060) (lf 3408215) (lf 3408215))) (node (node (lf 1026915284114751620) (lf 8486276978811053899804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117504253868195217548) (lf 1008906378532094006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792527921232) (lf 1130493675819008012) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3539327) (lf 936830091722801172) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p34286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f443a65253849e08b2928c06100c639b2927c1d3040d20f6044883ca49b0cc4245838aa49700a411852038116480a906c0f301f648347205249967e086455e524780e2000409e43b580960ed2922c417019d48ee0d7923aa47b48f405852438fa21b52920c6d5247f1f44362523d8d8e469c09e523b850219ac18a5239833e068c71c5237800a0e2291ac083010a3902919c0dd01b237d28fdc089032a47ea917c7e10da148ae03880b123ff47fc355522989160502374c7bf0dd13aa633582b90621087610e921d1d350876754821d0cf20a2412e827d107d47f613480610cd602c4362869b06221c0415882049d5306bc754519fa3fa480476d91f9241d3aa68cf82b12456087412a8e9b245e37ec06c805d049e3a1c13392290cd60c540e18281032a39d47139209006a1bf434a86ab00e23aa40a882bb1c7548c60c69210a45f48ac0288065245201e2916c7e10df948ae10e921d0cf219ac12f8263011a09f491252298cd6489e05b80b9062948960ee82308a770f3c1f683e91d963b0c76d8063081a0ca41c792231dbe107428985170a32121429d47498fc21d22911c40d00c6068c05886c10d8a1a5434d87690e9a10cc27a8386a4431f8c361521d835e19ac909c2770629087610e8ea8a42319ac0bbc08b02ed48360da91ec8e071efc3815205827a01c436887e10d55087641f80c5043920fe33581af062908768cf82bb1c76087441f8e870cd602e413b8e9b046a08e47318e11054a014471380791bf605444b682191301467e33583108d9f1f8c367483f8cd60234908483d87d20f2234fc08f233d19de34f8704843b188c30d8a81241a08740de8edf0a02127453f421d951219ac53a884324263a1c10d821d0cee2a142eb8541107a20fc4208a81240a0bf41888315056202e414082771cea3a6c10287010d361b1490e80b101aa03647088dfb243f011c03c521da3f20efc34685c924371fdc90cc7e90f69485e15d8146a42b1c14058869f0d91480e3359202a42719ac908c27d0459483e8c28edea41b3aa433582bb062148160ce866b240a0c52905c08b240548260e98204a40b067405f80cd240a3b7c903c52b0a25481633581a7034638ec7299203821605ea900c29301621c648ffc7e10d8147f606e82930e321a5436080b1081a3b2a8fdc04f014947e620a8ecaa3ef02dc05c8318913701a414081db041d19de3358311113619dc30d91f705aa19a28fbc89b0cce3aa28f9c0690502076c10847c58c021a9635287c49137226c8f98a8ca3eb0e5c2c051f38b362f0e17e8b9b8c622e2e34491630ca5226e33c86210ade2a348fa8b8b1dc219e4310856f0c36168c2c7889a97172e3c4508bdb178e0d841ab91f3173d226e5c5889b17aa2f0c1b0835723e62e6a8facee10b5e2a2a8f9c3cb077a3b4a8f8c0e700f147be21283fca3db19ac189c08b02f50c4618980c9062147ae0658314a3d3078c31346a78d4e1f728f3c4db0a3d4796399831e8137026c20351e38c66169c32946a98fa61aa43f991e18c621a2a8e1d1c30e451a8e3eb86a30e6e0c728efc79f0d4e1cec18f51dd822647328edc673063d47668d0802ea3af1ccc35487f323ab18f4345471f8e661fd438f51d38a3a47463b987e90f35473e3148656856f04ec15b51cd85aa0aa23e7c7cf0c311bce37987758fb21dd23c2c7850fea1bba370c6a70dc1472e02a81fea3931e343d0872aa38f1dc48e2c7f50f09470e3fa87d28e431a8c39082b68efb1fd43be42eb8cd60baa8e0c029005615428dfc1e504fe08aa8dec64308b704ec249432d8cea1f943f586a90d461e143d787a90986155c2ac8611065a01142c181cf08b546ee13d822a8e8313ac2f4836b07f9116e22a845b069e003c3a087e10d2546e634385ff0fe61fd43e051b78a3a113e3eb87d90f39111622280bb089d46d6316845308d946ce00a802b06e946c60ee82eea35f0bac177808d03ba09f411551ad80ca03a403c51ab8d1e170a177c66b05dd46a605d80cb038901ee03280e700f5469e3df86d6a34b0304063802ea34719d43d487d90fd546860ef8626a33f10741e6519d8cce12ea1d9c06501de0ecc03d519b81ce06b40e151998842033a8cbc10908cd465627384028a1f06c4287452189ee14828c9c0e72323019403c518f81ce01941d6807aa31b041409741cb89ce101a0e3c1cb016e071a1dac065076a01f28c5c5ed0d05462603283af875e01f28c3c0ed053914ee1c384330e921f843b445338a7614cc34145119be613046fb43c5811e0ccc1e2450d8a22032c2865185836214b629684190a250f161f384170789460e33a831d0fce1fa439a518183fa07d4017517f89de1a0a8bec4d3077a176426186750f0a45ee3fa87e4a2f309fc11651778bb20ef42e651758c5219542ac91738faa1e9e3f487a6848b09148b8c6750e2a1f1c3f6516f8bda45b62738682a2d7134c1de84c8a2d3133c26251678c5218c42ca859b0caa459634491638fa645863fa87f2a2bf18a431a8656a2bb043c0ba515b8c4a187c2ca858f0506083a8acc62922af18dc32b4a2f945e0bc417c8a18945f28bc17a8c58a2ab328417b8baea2a70be417d8b7ca2a328bc17b8a02a29f117c230802ea297452c8a6c5db167d452e0fc8a8aa2930a8417f82f105c1451e26784f508ae130a8a2c28d0bc20912329c6290ca5) (ReplayFast.packedGroup 6 0x33c11880e31ced397611883971cde07741388e5d268b02c401b93278d8a49e403a406f8192032c03785f7264d4d0e9738e8680df032c03780c90bee3b2a0cec537089901be0d881af035a01bc973861b0cd6188c24e930f033a3a1c75c82df18da4cfe76f848b1c750676987819d01b6034c9a0933f1da54d06708883d1db54cfe0d8930f267b130476f53019d6a3acc70384c126014cee7418e031d02130441e8e7e8d971b2c05853399c72130471a5337a64a3ae299ad23525e605ac07d8e3aa6670f3c1e45331879e10ca997c151027d4cb61c98074833b4be40ce532b802e0842994c48b1c694c9e0d58e52a64b09bc74353238562083a990c3cd1cfd06760ce80cb019217dc74d531f84de0b7c005800d02d60f04112419d819603242fb819ca63b0e6434ac05d0d29067603792e724764ac40d59235033a032c05e805d1d72394c97981ad036238ec76f80fb23f202c436186c50fc61f44373874d02d6130476983cd1d960c9c199848b070e0e4c7615319891649d298acecb08223b4a989c6c101614c0641e8eaea5634c0c1358e78a42b074c104519f882a3ab2627ce7504e23ae2037c1ad00dd082690a820680df01bc06580c9256101be30d8131189e4c4c98082fd05a64c648cf81b1056a4c5407d82b504e2032c06480bd00ba19ac03782df263a08241028579039a17ec1188e86a63b067438287950db205042808bfca62b19ac74c8bfd262a2f828cfcc4f26264c04098861b05fa0b4c987919f03623b7a8cfc05d04e20ad406c930f2632020c0d5819d019202f4037866b233e4bcc119822ca63306ac95ac0cb01924ad2037c66b00de2faa989d31326034c64980531b8256120a3e6c7e90f9a1862980c0cb01924c0298cc0c9107d1c0e3819208a62f20fc75a5313989e04c430d82fd056a0b4c9895315810609c406480bd00ba19ac16f815d1d0608c411692ef039a08cc707820501a600cc04a86bd8d7a1c12989c66b151f0c04547531183a60b7c119821e80df03ec041819d0cd6141427b850124ea2fb45f484a5132201bc5f152ff86062fa297dc30325f5313e06480cb25fd2ff63358bfd060a313a984c05d26114c3e06580c90bed4c362938eb2a617121428c850ca61300dc03853078af217ea982ce8725c6398a981c26f04ce3a3a980c5f71d714bfe2fb8e74a53f00cc01a8e01253e385297ec5790421481602e92470f2a1c14102800900064812923c05d0d621b64923523fa47e082297dc66b06022faa97cc0b701920a7297bc3051171488600780b124421a5a97ac10505511b26364821f0e1b1e543865225811a4892979d2f31ca54b8e0ee92e2a5e70b7c74347458fa21d12978c7310ea54bbe044866b049a08b2976c2790bed497692e80b0a5d71b0c05852e99cee0b7c74752e7811a4b1a972c0e305294b8e335808d049608ba970d2790d714b7e267845709ea131296ec0ed25b9484e33581b524254b76901861b243a4b3416952db810a087a96cc1b505a51f5e31487d6a5af0bc4180831ca5ab19e4335826304c24b4e1398230a58f19ac96347258fd21c92968c065009247c2967c7310d7d1af63ca86bca59b09d414e52cba5821cda350c6a10edd4b260f482aca58f078413d8230a58b09d410746558caa4b0e33a87d50fd21f9a95cc39723ff02c48ff8072a56b17dc72952b18bee38ea8f2c62925611a9e35387789ba7113c28f47d78c6219523c3c7f70e471fa43c342218cd62aec568830105e208845518657a53a1c8c3fa91e4844319ac55d8ad105e20c0495c81310c3608846e982cf063e1cd439b87e90fb21c943eb82e30c26195c95a42218cd608840d592bd062908863358abb15a20c04723921d035e0c4418a8e430562099413e82811c7e08841468b3ea5831f643eb52bf8d9202c295cc66b15764ae494c92baa57b0a1410e52bb9c8e480c71852b986022b4295bc7830f421ff295ac2d516814ace31486312563195c22a84d10faa11bc3b9c7e90ee508860308e41246a074c1109208a55f089438587d10e024ab692792ab8af217c2954c63b09f21a2a953c08b0cd608bc1168029019247b2952c1ab24614a8e2cf9174a40706cc901529f811619ac94f52a1811619ac01980351c0e386c94fc107032205e294ec2a1060a0b8a8fdc0e123f54a6e20d85f6a5334a3410e45118a22377a94bc4210bed48a620d80cea41b017c7418e7d241a069c91452958662003a949c4151cd94a4633581b905760c62947c0df24b54a36142883ea5170a142fb521780ce06e490b5289881217da72bc0cb0bed37fe72b8dff1c054a1e2938512a3fb023413e866b046207348fe528581624a0e91f9208a5031f44380527f9c5a385c6f2927d82a204f293dc0d901aa376272bc2410472395a93cc7d10d5d499e0309266a4ef037c03c527580be02c49208140a4e7121424585171ce549c606e80b0a4df1fd4391526d81de14dc0e4526b811e0f2470483e91d8d37fe11a8dfea4d3012403d5267806a01c2932c7e30d6d45ee30c867522f61f2a931c68b0fe719d48bd87f2a4c345843d2525f81ca0144052422184421bfc3f18708a47f48fc380525d8d821f8435a525b8112011c05252598cf6011c024819a907b105c41e52578ea61a8605886a10d951a6e34d92378d8a02c234ac0b10d821b1434a869b0d561d3491b8074a4ab)) (q (ReplayFast.packedGroup 6 0x4cc41e54eb9a3f209bc02e80b10d8a1f443a686c10fc21da435a8ecb1d363ae404793411db608e420b93330a754c86037928523f2017405886c50fa21d3436087e10ed23b2c75c8edaa55f006c05592af011e03341e68333064e09948fc81a301060174990930101614c8636287d10e9a47e402e8ecb1d860e4c2808386a55f006c957870aa50b023c94252af803602ac0af81a301060b7c957930181a6036c9a052af9cea074c137808f23f2017405886c10d861b143f087e30fa21aac3b487090e9a087c9578e9b1cd608e41998e1107da0f2a957cecb011e47e40378eb91db64a1620b80f126420f3275cc05d072e023c28084f7070e10cc19383cf0795057e00d815f0e17087475c415f8156057c06682650e1609cc942929181b2036c98b883d1d2d4a1600d80ab011e0f3419991f90346020c02e8ec181621b043f086ab1cd701747658ec300724cb2385c01b1d0d057e055801b0e164d0c0af470b811e01bc33580d101b2034c06d933b0462007c06784171d2e4bbc706415f80360bf462780ab23f2068c041805d01621b043f086b502bd14ee019809882bf023c041806f0cd63a1c1168231046600b40ee83cb1cc60f3c29d803701323842055c4c11da6006e041805d003602ac0af808f083e4d5c1e68ec91d060ccc7608039072639ac76a883d1c1e034c9ad826504f20a0c74c8e730472074c10f807524f21c2a735c08300ba036c20685f704ca0a1475a81a12429057e055801b01060174768815f083639ac132827905060a1413f8e991ce63ad474180d903a6068494283bf255d4a1620d922380ba3a82735d29b02bd398606c84112639057e0558ed10106017476a80db0816057c066826505060a1413f8e731d6a3a0c0e981a11d41057e0af85f682c7102c02e833102c51a6e02e8163872e0e220afc0ab1da23b540608ec906620e5c0b18eb502be3a0c34d929124711a6e1cb80ab1da20cc4205805d0d363b4420580db010601743a687d10d8a02c4133935c82bf01bc335831905623b5406d808300ba4b1c1188e73039a0774730803700ea1aac3f08693001e057c942416381563b241cb83310182102c06d808300ba06840b18e8304de02c436287d10e9a1a6e1c486958af217ca0b1c05d0cd64b1c1188e7303ba09c49a28e608157058c21280ab04fe0a0c13c8265019a02fc26081a301064c041e4883d07ce0f341939223262e01742f885790d361a54736469b80ba105434d8e6aa62f03640698e049cd701743a6870107120e4c9278e6aa447068c041805d267639f473d80d300661054911530184fe0a0c13c8265019a017473f8e951cde036434a52fd846e45ea8cfc0d9082a15ec98e469583a617c42bc85050411058e055828504ca033405f84c102c63ab47578eb307920f341e783272691058e055828304f2099406680bf0982068c0418163233e0f241e683cf064e0ccc9558694a4470e4c90ad32701611a560d18083242a3a5c7638ebf01b210541c98694a42b068c041805d01b6103c9a492151cd9467e02e8ecd1cde036c20781d31d434aac1044163815609fc06281a302c502ae94d85f70156488c26081a3010601bc3358409083e3b147578ea11d9a0c6499c80db056203ec245927504ce467a911c4c1034617dc04180c10812107c7578ecd1cfe036c9638e6f23fa467e90e8e9481574a6c05541618cd60234118801f260102ae9ad816104de4bf426081a30036020c02e93391d9a03ec06d840f01621b0436186c50fc21f8c3e887690dce1c243a681650bee3b3420780db0182031c05d8ec5072e488c055821e82c313040d1808302c2467c047841f00420f3297ed29b25f94c0633c866b011a08b411880cf03ba4d6297ec0670036467c137935b0bee020c2608ecd01b6068c02e840f01621b143e8874d0d861f8c38486e70d821f843b4806700de030405d8ec5072e488c10f80ab02ca03cc0058387252b12140a4522380ba073400681d307124bf473740ab82fa19ec33c823324460294055805307f9488e766840f1c16024c27b8432a33f13040d1808302c24d5c0b1d3471cf90586766840f1cba3b1200dc16102c6006c8cf8285252a3ad28cfd295262d006e0ae81610106017400d9223084a4d441328279050a09fc9808e79233e3a3c06980330472497404a53218042033a911c01b010619ec33c9321011e107c1e483cd079e0c9c199840701224d4413282852602488c7565351a6b64c8600d84c1251a3aba00dc4c10cd60b7c9a8801f0036008406280c704624c82948d2911d494a1676a808308164d7c741826d25094d7e76a840b010647f49aed21d1d314a56041866b05be3a0c04692c704fe4d5c1188e731da207340ee82711cc200dc94a929b1da94a5602e80db081602c436187e30d2e4a54764535b883e17da750ceaf050a4a44750535189820b7c9a88e7d26ae3b129acc0e504c54d5e3359355811a09fc118802d083e0f329a9c57904114d4616f84c102ba0584041806f00ba10549a3842501de106c9a68e7f2676023c1e480d30066033c1e7809704ca49729a3c4150982020c037867b0cf23974047841f07920f341e7802d064e0ccc203934701c24d24067827f1d01397602e866b1cfe3b3404692c704fe036c72e534f84ca17da9a6c41b269709fc2fb53498106488e06d839724454d1e335826504d6) (q (ReplayFast.packedGroup 6 0x4c141e1857b05be0f447708c5d07563b0a977c3311da51d2e1c3832706621dac769453b8a763ad473481a30e160334206801b0106017420f8eaf06621d2c967c69502c51d2e3a5874d0fc61f443ad86c5078602c41ea826d1c0e057c73c453b872e1034212808300de01740d0853b189e108c05886c10fc21da49678485267e031c06081490ea600ac28c9326a59f1b143e8874d0d861f8c37386c10fc21da40d080bb01820e5c206801b010601bc02e8387064e002c1e58167079e05f42198519038914ee0d080cd018e0304206808300de0174335853b090a4bbc058826f04e239cc732848b046238ac01481488ea702ec0e4453b883e068406680c1072e1034041805d0cd64c34058826f04e23974732833102be08b41c38e0104661d4c1ea92cf0a754c3602e86c30d8a1f8c3e886e70e9a1d441c352ef883e033420686c30d8a1f8c3e886e70e9a1d4434a869a8ea3068400d808300160cc40b582df1cb9088e945870a8037088c00d870a8e0f02c4920813e80371c1c945801b04463ab200dc2230e161d4400d806f0e0e144c111928b261949ae0028074a4a7461475947518e0e088c3a8932d0e151d4600d806f0e0e145c24282230e1609961cb840d00ba17dc132828504fe39e473481d30ea20e1c19383310ed63aba3a8c7510f2a1c1495582069d830b1418c476b811e0f323a1d2ed0e151c1e111801b0d5f1084385443980660cc41ea80970d721adc3e887e30e9a1dac9294223803601bc111920686a301a413a80ce865b38340af8e80844b3a1c0af8e108447088c06d92c70035088e00d8ec104de0b7c111841d24d608949968eca844b023c00d841d079a0ccc75d8dd500de144c28c832707920f3c1dd84f3010639b476592ed1d264bbc0e9803900ba0e7403a86ab0d5a1abc3f087e30fa21bf438387430eda081c112821f069e0d4421c85430bb608dc268859d065949ae935801b04461074760840d26624cb475fc08f083a0f3419983270056008403785130a4e09bc041806f00ba39c475f81d300720e4c03a86ab0fc21a4c37e800f241203ec15881471c6d4cc6998801aa4d7006c0378223083a144c28c8517090a023c1e68333064e0f241e78ec104de0684041805d01621b0436287e10fa21ad43b4874d26823aec01c93491cda4a14749935124d608e404c5351873a10ca942c08f079a0ccc01083c90cf209d494280cf01c6072a9a4c223011e006c20e83cd066601bc28983c9079e0c9c28b84851d8209bc04181a100ba02c436087e10ed21b143e8874d26824d1e05584991c654d0602e9253070e0e4c2938ebe8447006c11182871d8a006c111828708164bba143c06f0812144c208840d050d088e111801b26663b2c9969340a68709d42fb534180364ccc760826f0106068473681d324463b2a99dc05d26a502ae0d0808301554cce2108ecaa6570e5c143c5271d99088e00d828704463b4c94bc4212659088e760826f0106068402e80b10d8a1f443a686c30fc61c24373801b00de4c7c11180cd0506145c2898485070e0e5c9704287a52e3b0413780830342017405886c50fa21c0436187e30e120b7c00d84f3050e39bc0e98225043e493c2ed85430b9215fc3dac7b50fd24c2e3fb8686850f3b0413780830342017405886c50fa21d3436187e30e121b9c36087e10ed20b7c10b82fd003601bc98f9333258e4c2c28b8287090a4aac1c5529780364cec13a8223252e3b4a111c0691d8209bc04181a100ba02c436287d10e9a1b0c3f187090dce1b043f0876905be006c037866b263e4c2c1cb816324a60e1c2bc83cf077a0f54242932b119a088c28b8233017610840548e10a677006c99d92911da54cee760826f0106068402e80b10d8a1f443a686c30fc61c2437386c10fc21da416f801b00de4c7c99992c72616144c13c92e0a66701bc02e839724a60e1c1de8485044a145c0e984211ce94c2e037805d258e145c2898485071615e42fd92e18a4e3b6a963c41908423b6a929c05d072e0e1c98584329d83068400d80830cd6494c047841d07920f341e7802d06663b049579357045e08cc765840d1d864d04735803925c20262957ce7d081a46147404ec1883a023c1e6833305fa017495792c726ae313c76052af883a023c1e6832700ba39f4957874d0fa21b14058826526b64c92957c06f00ba145c2898485070e0e5c95752efa30a3b1a929c01b25de3b4c929840b2663461476d52539d0e023496382fd189e0684041805d01621b0436287e10fa21aac3a68ecb0a5b01bc1989253072e14b476d5253811a01bc02e866b070e01d42428033006e145c7088e63019a494a982c6c50fa21c04743808d258e39d417e8c4f00de0174335930504e6073c1188205003e00a415882b5028e38ea977c42125de4cb614185f6a5df4a4473392ef26434c847628e7d08164d3476353218822103473f934d1d99399e13582711ccd4bbe21081a10106017405886c50fa21d3438092ef1cfa4c0413f9306a60301743358e6d1cfa023413f8231039a081a977c06f0842145c242851300ba3974198838b070e15e41cb85fb04fe4abe2938e809cbb39fc9a68e5ca523108497640ab81f60ad493a401b803602ac76f4eb984ea461a0afc27325dd02ae0af801b01564abc38581a301064c0413a9291260209d475c5301a60209bc9908eb8a64f) (ReplayFast.packedGroup 6 0xc3358e711d023acc138808d04fe08c411681a10207073411981028017060474d800b05fa000c0c08e970836088a005c1811d3606040018e9708364cb40c08e8f0342020c02e8e6701621b0c3f186e71d26060474781a100063a5c00d8083269a39dc974800b02d605a41c980f301ee05f47488e1900ae12040974003800610242068ecb251610342058ecb1c12006c3358ead1d8a4d5c99392ae82030b7c15a8bea800704040018eca8207020c02e80b10d8a1f44380801b2402081415892fa8203000c037866b02020a1418c810305723a7a081c1811d264a2c037866b050a0c64158808300ba10847368ec904d2068c8fe80b1250639f2080c0030302006c041805d0cd6086c13292e7265a4ac4210841f247e37547628ec91d5a39f405882df0d8631d43f185c50b8e1a1437387090eb64c7c0b583c30012040c08083d325fa087a132c003259a000c10d82650106108c734934b04d201dc73c442381060174001821b04d602c436187e30dce099400d85f108460b7c0b58009267639b2211c00304ca17c42bc808300ba02c436287d10e024c02132c08300ba0334210923f1cda3ab413880b10d8a1f4438086951cda0174927930084370604749407783a6488a001c077043a01dc29680770e1601dc00192e7266e020c02e80b10d861f8c37386c10fc21aac1cb8e8705be375a001c0770436020c02e8c4f000614b40584003989e0e5c03786c10d8a1f843e886ab0e9a1c043a584850a2e4cfc033848500de017473a933f00ea000c10282b1029901de10d928b04364cb40378077034248fc28b848504c901de10d83970302020c037805d08464c0c05886c10d861b143f087e30fa21aac373874d0e02375c16f8e6924d6482403a80770af20ac400285fb070e0314242813b029a38c2005c08300ba060498180b10d8a1f443a686c30fc61b9c10b801b00de19ac97488c502d603cc00580fb070e4a5471744238302108c34d8e6704d239a234dc21b072e020c02e80b11d824d5c13f93070d353b060418e65255649aa211c1811d1e39dc9ab827f2661086e10d852d08464b9c10d923b266e4cd2752c2df0e15375e00d808300ba05ac00080748437108c066806f0cd6108410d923f1d8248e210dc41f0842108c97380cd072e060400d806f00ba186c33586231bae0c6415882b9058a12749068ea504ce4c146c1821b18d93a961cb808300ba02c436287d10e9a1b549708ea5259e4ca2982ce99091638ba906ce831cfe38b4198920d09161b6c97883869baf107c066818101060174988841f08464b9c06681810106017473c8e7704d6375a211d305084614b60d0870a88474c142968423042e4cd61cb808300ba02c436187e30dce1b043f086ab0036056c03a80010e164bcc0b5452d843a313a211c67903020334060866b084a4c14743822d04620774131802d0106017405886c10d8a1f843e886ab0e9a4cd4211852d1da54cd61e583ed1cd54c16066806f0cd610849828315247d4b3e041805d01621b143e8874d259d4c1698280cd266719ac0378314a64f0b7c5595305883e033406083970302020c02e866b264e4c1411881dd266239a47478e5b04d24d12998c181010601747338dd6a64f107c066818101060174988d3031baf375c0585305819a06040418e771cf23994135869524d54a16204840d0816382428992851d894bbe20d8ec69d8702c476186c29d77108420d8ed483034bbc3858ebb030209d497380690036056c037866b01da033c97988c8a5df3aec9a18180a5c30e1c0058331028238d2966c1a11d5948fe0d081a31d693aee05d92cd0301375e34a869b8d8a1f443a686c30fc61b9c0b1869b0ea23aba0c0d21d03011d0e91f80b08a7709b4904418183021d0c29d81811d66106c38541818a7606042048dd725da10246394dd79bae47e476f4dd788124bb20c0c1810a764b1c9768c7380de4b8428941818d5e4bb473a81a10106017435792ed189e02c462786210c36166476586c30fc61c2437381a10036020c3358edf1bae4c1416f81d318ea05a40b5821f18e61a1407b8103020208cc17d85db0afa45ec713818123f63842357c0cd230d14ee75d853b0d5e1d0a761c7e30eb53aee75d8409081a4bba75dc53b1d764bb46278ec2a61b023413980ce9d8701bc28b848525da020c0d0805d01621b143e8874d0e964d1c73643c9811e0f223a5c05d072e1d2a75dc53b0842313c73a8ebb072e4cca75dc0830342017405886c30fc61d6c38486c10fc21aac210841d018e006c9868ec51d763b0c1e1530d8106068402e80b10d8a1f443a686c30fc61b9c00d806f261a0b7c0b580f3001603ec1c392951c754c3604181a100ba4c140584e09881e3b2229dce090a764bbe9768ecaa4d7017405886c10fc21aac03a80030411382629d8ead0a76006c02e8ecb0342102406680c1010619ac20f8ec51cda09c405886c10d861f843f186b50dce1c243ad8ebb0786001498f8e7d02be08b4704823301313aee13880bb0182020c1e783d107aa3aec704815f00a639f498880a89d870174935453b8a764bb4385853b25da313c1cb840d0036020c0ad806f00ba068405886c30d8a1f8c3e886e70e9a1d2c24280ed1d86023c1e680210056033c139814926693b0e36287d10e9a103400d92ef0d361b0c3f1875b072e020c3358ed31cea)))) (q (q (ReplayFast.packedGroup 6 0x544950805d0812107c2108eaf1d6a3ab4198831882c709e42fb821d050e0894001806f0c3619ac31180c10812107c210816902d6058c7278ebb1d9a480c0bd80871c6e1274079848b18da0c1c132416b800610840b48409018e0304143822504f201bc02e866b02d6392c042826f240605ec0588e3301e6041c3628e1d0fa2054436a813d07520ad47364163800610840b4841f0812030410e8287044a09e4037861b0cd6188c0b181811c9a3b44042826f240605ec71a849d01e6122c6368265860a49d20b1c26525ce000c21081690812031c0608287044a09e4037805d0cd60cb4901817b005203cc08382110af2058c00d874f04de1efc7418e2d1c2e1b5c245932e865b09949738003084205a42048287044a09e4720826f00ed0996001842102d2107c20480c1050e089413c806f0cd60cb473781811c9a3b44138808504c90cb6001842102d21024060827900de19ac196817b005208c41e2826f04e239921e2c287044a09e403b432d800610840b48409050e089413c8e3f04e201da10ec287044a09e4001806f0cd608747238eb3011605ec00e835100064aec723866b011601bc0bd81071c360544950822100ba102420f84211d5e3ad41968eac8783022c0bd801d06a303b4067421d84f20a1c112821d0bed0896001806f01a6036c70692311c9d0876001842102d2107c20480c7018208741378085050e09e4037805d0cd602c436287d10daa08941d483511c9e3aec901817b1c6e03cc083848b265e388a1d4c00300de01743358e4b240605ec719802901e6041c70e8151027a0ac49624351800601bc02e866b00ee3934768920302f638d4079810709164cbc70f4225843a02141378003084205a4204805d01621b0c3f18697083e0304143827907520d441128ecc87530214001822100de01743358e4b1cda3b140bd81d3078203cc083800f006a38721a8c003084205a420f8409018201bc33580771c9a3b447378265a40605ec71a80f3056a4c6210ec28704f2000c0378265043a4b9c7408e41250a022c1d480ed06a10ea60018e41240638b4335808b00de05ec0838e1702a200d4110805d083e10840c08e8302d60cb61e08319872e122c03983870e921aaa143c41b25d90876976826504f2000c060841f084208740b5818102d209c4112426581a6036c1964225810e102413c800300ba02c436287d10e9a01dc7278ebb0d2a480c9268e3682d7000c037866b1c9605ac73e421d800601bc3358e3f02d639920c0c00300de19ac7268e7f02d7492c0bd4169834a06a471c92031ca101de34a801b80ba021c92b81628007000c06c801b00ee4a3474d4077a43a006e03b801b0e15058639f873d0649006e335801b264e000c06c80771d36000c069822500ef058420d92ed00060364037866b0036036c03b93271d1d058600180db01a6036400d866b1d2e3acc993832c801709e48c3400380060874001800b08124a2a001c00b02d2002c00182832511000e0018ead02c20b7c335801b1565000e132816b02c2002c204806f082a000c9438eb48007002c20a84110006060400d82df06323afc1434319842e19e43358ed1107a097c707829384722d82132c16100063acc763800b08124cb40018411082a3b3475f8ed482d7002c204932d03023a3c0b0816b1d25086e97d8bfc82d7002c00181810822105474a8ebf1d310586005816102d347e490780031db5058600581031cfa10549578e82820710249a540779d2e39dc13f81608017002c10e800b050a4cca005c1030e160a4c081800304ca020c02e800b030201dc97392b101621b0c3f187090dce006c33582df119205ac0b4800901ee05f410f8233047208d476d8e271c22398c02a821a852701dc9738e870207000c132808300ba002c0c0807725ce4ac405886c30fc61c24373828302060a4c759841b0bf615e42c48ead263a3ada149c2830006006c041866b05be23240b58169001203dc0be821f046608e411a929b1c46383472f932d00aa02ec052410385064b9c740841b0bf615e42c48e7d263a3a1203bc10300ee3b2a111c08d01621b043f087190cd61d0c10482b1039a4bec11782330525040e00182650106017403b8c4f01621b0c3f187090dce1b043f086ab00163b6c0818ea50036020c33588c902d605a400480f702fa087c7138e6b046608e402b8e1104370394052410380ee1c2c03b8e750302000c03b8edb04ca313c03781031d0e058405c801b00063b6c041805d01621b0c3f1875b0d821f84355800b18e639ac76f83c5233e3b4c77083310752088a081c00300ee0994627800b0cd603040668e870462040c1164077800609940c0808304364bbc18c930308460f4c03b8e6887a7020c02e80b10d861f8c38486e700064bbc005801b0cd60b7c464816b02d200240be821f046608e411a922307a5108e00182650106060418c930304364bbc03b8e708633000c132821b25de4d2c73e42658342494c91f421b843609940c093030016006c041805d0cd602c436187e30dce1c2418c8e6905be23240b58169001205f410f8233047208d41e9ce0124be395218cc6c50fa21c0420d805d25590996001801b0cd64c9c759421b8036020c02e821b08364d349a78e79034202c476086c3071a0e4c3f18e7b0dce1d6c1e287510bee397405c822387860f3c224421b8016) (ReplayFast.packedGroup 6 0x37746f58511020101ce30d82d31cf239fc7328e2d056a38b430d8623252239f424e8e830916130460f401b801601bc033801b233501be0018dfa803749648f8400380064af441f8003800601bc335801b1c8e022c0bd802b00e63abc1e6841f0e1501ce001801b2576391c335808b00de05ec0838e1b02a203cc00e802902c60f0404380731cd24b9c0c0870b050608740b581a7252e3ad20b5c05d02d602c210ec4111d5905ae02e86c50fa21b54991813c80e7021c001801b2576391c335808b00de05ec0838e1b02a248440be816307824a8493386ad0fc61adc03981a71d6a494c9188e0707aa025a039c16300363a3c00192bb1c8e19ac045806f02f6041c70d81510782499c35587e10da21b04134808701e60174058813f0812104c24285171d69006e0b18003003601cc9738181044a0874765808f00de19ac183816b02f60f040158107079a102420b805d1d0e38ec7138edb010a00d40a892b8860f000c9018e52844b107c996421d82d21074211407382c6006c7338073011e01bc335821d02f600ac1e6832d082e3b6a10ece6702d601ce001806f00ba107c9ab876b00560ccc8f68e491c86392c71f8e4100720e4c06c80750d561f8437e92ac8037006c0b5920306a201cc762801b044a4b9c0b5866b011601bc0bd810702c60f04901932500ba021c10e83070161087671d86c10fc21aac02e8e27006a0872112c0730752480c11281a51c6508960b1801b00e6313c1d4866b011601bc0bd81070782480c380801b189e058c03983a9044a0c1e209840b241e3b6a112c0870cd6022c037817b020e03cc1e0920300ba0c1a10ec15100e101ce00d8163044a4b9c0b5920307820d440b5866b011601bc0bd810724064c9498a805d0632087473f8e351c3e021401a815101621b043f086ab00e60e5c99592c70a2508760379207010e01bc908817d258e10e410e431982d619ac045806f02f6041c0799203262a017418c808701621b143e886d51c764cfc9978e268633017473f8e351c3e3b44042815109161c1a112c01b000605ac112816908460cb4963422582c6006c627816b0cd6022c037817b020e03cc014920307820894903801b189e05ac18c931507890c660438ed2844b19ac06682310631006e00d932d0036108c0b1801b044a0ea4045920300de0f04335817b020e17dc13f80f31cce01742968517090a12fc7328e2b1c2a39bc0428151027e1b4436b87e10f7e1aac36383d3016112fe00d84bf0be11a6e53b830114e912fe00d806f0a5a145c2428163044a0ea40459203078219ac0bd81070bee09fc0798e6700ba15e425f924f010a074c382933b0f2a1ac436c83d31c6a0ad40a043d3881646141e9452d82c6006c11283a90116480c03783c10cd605ec08385f704fe399c02e852d1cca4a7c7158e151ce602140a89293245514b60b1801b044a0ea4045920300de0f04335817b020e17dc13f8e67097e17c434d81d3010a01742bc933b249e104c3828e391c4a1e5415a8151248d12fe70b852d1c59099625f84bd22f5089600d932d00360894901842302c60f04335808b00de05ec0838e670bee09fc13287019cde1a6e71a8e1f0a5b0ad40a892048847000c037920702d10f060379231262d09961988411010e399c335808b00de05ec08380f32406017405886c10d861b143f087e30fa21aac34b86d50e0209941e08e2b1c2a49cc99743c18cd6022c037817b020e03cc901805d03a6003c01a8e13056a4822132c66b011601bc0bd81072406385c71683c11cc9089600d80031c9a4cb40b180031c8601bc90380031c7e17dc13f8e4103a61044043826b01b201740b48ea080ef0ef456e401b82c6000c037805d0cd6030406380cd0812106c210822502d20994901817b005203cc08382310302006c7628e331c3a021c0a880b10d821b143f087d10d561b54933813d264639b200dc1630cd60334060806f04ca05ec01482310302041c9018003084205a420d80c700ee08442bc85890035060698192b11ced006e00d8ed71d023b3474b80851cc101de33580cd018201bc0b1826502f600a4118810701e6480c001842102d2106c112840900ba399c0c0808501621b043f086ab07a601dc7378e350782387a1e9c2251ce238dc71183c182a2499a03bc40902c6399c001842102d2106c11280cd00ed0996001842102d2106c1128409019a390c7268e4f1c9609ac03b416382c61c2c0b1806f0d5e099413a83c102d509961e98163189e1abc037866b0752022c901817b078203cc083827300ba38ec7438e75034a0ad413287030dad0f4e357806f240e058c357800300de0f4c04783cd005647b472943d382c6313c357806f262a05ac1e082731d0e02141e2c66b011601bc0bd80f32406000c0b48e3b267e39d415a927501a608721e0c66b07810c66204805d0632060620480cd0182017403581811cca38b404382b50162490493f43a98006392a00dc39701b6102406680c100ba006c0c08e351c3e021401a815123fd0cb633580cd018201bc0bd80290462041c0799203065a0d460d28e3a865b4c9406d840900ba3a1c18cc085060f02c436287d10daa099673a805d1c76389c15a927c843b48c4708416b8006394a0b1c00300de19ac13c8287044a058c7238eb3011605ec00e835100064aec723866b011601bc0bd81071c36)) (q (ReplayFast.packedGroup 6 0x1716045915c82eb022c0ba4173811605ca0bcc08b02f101e6046807882d306840b443b581d60ed2296c0031bed12fe0018df48873000c6f94423800637c220cc0031bd90f4e0018de6879b000c6f243c58006378a1e0c0031bc10efe0018ddc8767000c6ed43af800637621d4c0031bbd0d460018dea865b000c6fc43198bd21a0a183c7c70e290a1e06c926684cb03840e1414780ce06b40a342238bda0972110c0b90bf1087e298821b8a721a0a0bfc7950e5d05ee27c8bb282bf1cc43af40b1a43a006a018c7e10dc9006e018801b0116000c33581ab02f6007400a91f11be637ac04381ab2422062c0be92312406000c6f38ddd24f637646ed826b00be069401d815f012a1adc3f186c3060e02c46fa8413230a37da0afc003046608e49538de4806300c4034801b011619ac0d5817b00524b7496240798cd64b4a018c66b0036022c0d5817b002a007407692030c360b4c001803100f237aa018c66b011606ac0bd8015003a48c40ad8221240600c2039c0031bd100c607680790436000c33d86791bc637cc6ee82b5077a00c46fd8287080500c60af8bf68037006c0398e4d1c96018c208821f1c86391c72280031bbe039c9738e4104de48d4034816b00f238f400a8031008e013411a82651bfa392471480d507ae069408040738446006c0398e8f000637ac07392e71cf23abc034867b0cf205ac03c8e5b04ba01240239259009a08d470d8e0702fe3aaa039c0031bd6039c97380690cf201ca111c22301ce006c034816b00f20a4e02482ac84cb01a40d682bf028d088e11182df003619ac0378ab300064a5c288422380364b9c10f8069000637940738e7f1cee19ec33c816b00f20974024804724b2013470b8e031bfe39ec0bfc40502fe0f5c4f9421f9d72006a039c21f00e603b413a8298843f01a402591f08207076c0ff4073a43e098200dc0730036391c72180031bbe19e4335816b020638f4720825d046a1a6a0c0c08d22f101ce00d80731d5e1c2c0c081b104c9060675a84c1000637ac0b581031d1e396c33c8e7904ba08d454040f780ca012c03e407380e63b4c00d80730302461407b421d8a5607220afc30102bd03de73381a101063a6c73a8edb00c2102c06e80b10d861f8c373870901ee000c0818dfa81ef000c6fd80e70342020c74392f303a6087c11982391c22496c8fd817d01ee389a0c0c0731da601cc00d81808207039c032808d0cd605ac08180788303399c0d080830006186c6fd8e751dbe0194073806123f2130410d816b05620b4c73181ad2336073c0e4817d040a146438287950dd61e4c0b3850b01e64a52081c017008e4b541174073820601cc13f8e56820719e400d8073011a09fc335822d0462077413180e1003e005c73381a10106040c067841b084249440c0927704fe000c6f1851124661a541114181800649dc6f34073a61e006c73381a10106000c0398df31cde39fc03081d305be089473f8e950cf219ac12f8e0b047203545b0821f0e121f8c36180b10a0a3b448c28ecd081a3b12039c01b00e6461410e8319030208948c280030a220b7c3358ab283030b7c00d8e670342020c33c866b04be0a4c0c0823901aa2d8443f8b6509820efc73980b103a61b22149c0030cd614441498dd886330b7c8c280030cf219ac6f38e99098205ac12e8e5916c208f47028047076508760018de501de087429b81c4843b49648c94073803601cc132821c860f102c93842658842481a10ec225043903de07b8164844b011c0329276843b19ec33c866b04be100c10e82df0302089474b8ed5047213045b041818cf2097c3358e051c1e13040c08b60844b19ac1ea8b5b18c608e42608e98843b19e412f8e771c063a0c74084c107aa2e540c0cdff02d7012c8c940739cce068404180031bc637d46f28de700c2037420582df03a602c436187e30dce1c2410f8233047208d46ec8de1011201448fd80e11bb6029407b817d02c9006e00d80732569058e02591ac82bf19ac5f88beb077a2f92039c01b01964bb4385801b01964bb4769801b036201cc00d80cb25da058a039c1ad003719ac00d808d04e608c400f807300de03a40c040738cd6006c04682730462000c0af80bb00e608746ef40738036057c05d866b011a09cc118800300e608746f5415f84e617da039c08300e60a1c00d808d04e619ac116823302be4b8c10b9251264205ac97680bb0cd60234139821d046105ae001816b1be5087600f8181802e01e20b5c0031bc637d46f08dd904e200f41ea80d70203497404c407380e6391c948816880e74a4491f401b80e61c2c0398ed3020201cc729861b00360b4c0b1806f030210640b5418181d201942898517094a01fa0b5c2df00de19ac0c0816b17d5060673a82b51c7505ae05d80c70c3618842cc867b0cf219ac5f88bef077a39d47658be50af6100c1fe8ee1008e0eba0b1c61b05a64cf410d41019d0e01ce30d801b05a601cc7238e4d1c8238fc71482b50442171c2e28dd10c3619ac31192911c961274728848b17d2307c34282db05ba0992039c01b00e6186c16986232522127408081631d5e3ab475a8e310916130458641638c46186c948849d050e19ac16f821b2672058c7378ec51da20ad42458be882c719ec33c866b2672130473982b517e20ef45f2840307fa011c8c741018c360b4c001866b1bc6) (q (ReplayFast.packedGroup 6 0x1f163e286b09d8b1ac436c85569d831be42e54ebf84be3aee05f80b305393ae60fc82609d4337ac2e547f38fe61a224b0c2f31d41228635886a50c05227e45089610bc2227a450c5d50bb62282390c7210ff13ade22684029d6b13dc2624df99bf21a72714ce2908d9195631486549d6709ec0f082109d5f014c0544ead96062bac1a38ad89d57176c752c6c10fee3a3a750c5db04321adc93782e09d3f07943134e9b8c4e07941774e998e463a5e3cd851e9d2b021413392be9d27076c10845158a561452748c271035248da0f5c1cf03d53a3e31c86889d0f06bc0674e858056396c8a7812e9d0716b42d48d0c9c8717747214e818b46169c2cf8d069cff16a42af8e7da2e6194a73dc2f7063d39e62a0855c9cef01643df4e7587aa0f447be4e679cce0b5a739c6291ce3456417b92c29cdf0bdc14691829cdb1804735c6a50fb539a63ba87b69ccf06bc25381c89ccb1e1c2624e6389820f0a730c277062d397e38a86c28e0f017c3834e5d80b200ba72dc54d1cb319343134e578aea17a42f580ac829f06cc085814e9cab172c728c2fd1c9f085c1744e4b8e121ff43c586f90b9239263078686853f127c2528374852f0a7c05c82969c8f086485d425984b206541564e45a2c21a1a508ca1105f2312a721c53f0ab138fe229846e9c7b160c36a87a49c6f114c71b4e3b8a3e38e638a87fc9c6f4aa423787750ff105ce08381729c6b0bf49544e3384fa0c5a70dc2f11c3538c6072844a9c5f155c716c7310f6d0df6714847486e70dcc00c837c8c0b1ac435286049c57014c1f6833306e938a638186c29c4f1a3c3414e2589ee388e267851e9bb3175c6ec4e1f8ee61e9c2ab861508d9387626e834b07c5132e28084ca8b9b17542e64e1b86020b9270cc1f90559385e327849c9c2b193c1674e138d621be42e74e118dae1c3a707c36b0ae91c9e3ba87269c1b0bf41754e098dea1b0a703c6d70ec138163b984f91c031e6c28e4dff8a9600ba6fec4f7098d37ee38187dd239d37e63ba846e9bef18c48e74df58faa473a1f0c42b0bbe0f826f9c129090537c62a58549005d37b626d8dd49bd71b5c35b4de988da0cfc20384250a4931b62688c6c9bcf4b2c18f4de5838206fc0674de383d2378609582ac9bbf0a341234ddd8ba61a0a6edc1dd04553766043808518e5375e96087b69bab020c04082f90309374696f878918eb4b048e74c738a82173a636c4550991318e02980a6989f0f243b5833303952ff6627819f17f9313e627900f034e41d2627c1a5034206a480b4bfd8346068481d4bf181b6034c06c8fb897d7106c2fa41478216051a5f4c1b3021605ca5b0c5ed0809231605d80b90bed21fe074804d231120f608381ab031605ca3fac5350d051fc60d781c88fdf1fbc207841522611fbe8a0840d226515462a886268fdb02240cd47eb8eb60dd239fc73f0f12130a3f4c0ed05291f9e22a84c28fcb03c414e47e38d56103c39647e181c60a723ecc71f06391f4606481c28f9f13ac34147cb84ee0a723d8c1bd0f611f1e19483868f7f1d6c1bc47b989ba19d2006c207001a0e223d9c2c70c4d1ec6142919882371b3c08d47af89a6460a3d5c3db012d1ea633382d68f4315ac3cfc6670b851e5e12c86828f2b15e42e04793a34207fa3c8d27900e91e3602591908f071c6c33a4781835e070a3bcc5dd0d811dbe14283148ed31da42194767a34615723b2c56b06f11d8e33a875f8e360c7a3adc337066a189a3acc05104b20fec054475783461cb23aac04923211d363a681488ea3199c2e04265832a09923a6c64f0599040604081008413018410440ab84e202aa3a5c66b235d1446001851080eb017403a407180ba01c22adc62b0ab51576315855c82cb020c0b2420580c2081204cc0810131059e04181668713018c1c44095810202521c3c063070d0e2e031838a840f0184103414180be050209fc05f027d04f602f813c8787021c1e140978102025a238c62d08e111d6316847488e718b4239446f8c5a11ba236c62d08d91d1e8a991508e870bdc8a2455f8c56157a2abc62b0aad156631585588e7f1f643e7473d8fb21e0236fc7d90dbd1cc63ec87a88d831fa4360472f8fd21d8a388c7e90e211bc63f486f08d2f1f4434b46fb8fa21bea396c7e126251a4e3f086928e3b1f843ac471b8e7e1cf238cc73f0e591c5e39f87168def1cfc37b46e38e7e1b8a38ac7a10f3d1c263d0878c8e0b1e843c147038f421de2380c7a10ecd1bf63d087568deb1e8437a46f98f8e1ee2375c7c70f611b9e3e387648dcb1f1c3aa46d98f8e1eaa30cc7f50c311b5e3fa87b28dab1fd43d746d18e621e5a364c7310edd1b1e398874685471efc15146998fc61a6234ac7e30d291b163f186f88ceb1fc433a46c38fde19d2360c7e70ce91ade3f286748d631fb433a469d8fd619d230cc7cb0c31138e3c884e285471c7415146998e360a8a007c69d001d1a5e34c800e8d2b1a5c00746938d26003a29dc0610a751a1604691be8b8f02348dd40ad811202b2054c0890151083e034820e878f023c1e343cb811e0f2a109c069042508460348210842b01a410a4231811a08c2115c08d045508b6046822c845f0234117414d80ce05320a7c067029d01fe032807e814f022405340a5811202920a5c06702950526033814880fb019403e42ed8cd60bb2174c66b05d1) (ReplayFast.packedGroup 6 0xdac1048519233908260328ef70ad63bd41b58ef900ce3bcc0d383b3079e0e3402d8209085e035c77183f9233a14e4484442f8d4210d2104c42f04113bde04080871dc60fb4780420980ca01a477b81cf1df2019c77981a70412031c06280650af217e4784493f8e0e0e5c038839500ca3c1c33390068e0f01c47828707127e3ffc0328eff0742400c7f3866700ce3f640d3840f01b601a47f0838d00b63dfc91b86fb0b86154c2b58fdd006e073c0f74ff1839e08127f3c0691fc209a49188fe69eff031c04080871efe483c7fe494b8432452249fc071090200441528021071a0de495a8f0509e60dd403284230dfa199425b92910ae2166c19f80671fe2252c48886310ca61f543ed87730dd611c42288615093a192c2c0893e8d4f1a9c3eb529180ce189430e849c9fe30e34038806508460084008848106ea1bf43328877090218c48f2885a9fdf0c0c7474707871a4a34297806508461fd2038c707071a01c40328073018e02d422687f59ec21fd277dc5370f211c1e032870709023bec7f783971fe11c1e0328073071a1c1c9488ff11e920e6433f9104a5231c1c1c6806500e60e5c92f867f1df51c1e0328073071a3fbc7a390f9074243f433fc02100220dd437e85390cc212ea038c06500e60e3433f847d0e0e01c49488fee8e0f0194039847d0cfe4a4477d4071871a0084008847d06ea0fc41cb8399220a1d94153400181b209a439687070d560004038483f818e0314010876b107e006a955c48b10bd4a86245892f925e16bc4994f61818e02d47b0488f80061a0a405c101101604e444746a98d521f5a948c02100224a82892c4e706e90e0613481cf0482040404c83810d724a041034f1f80d2019413482671e3d3c6611c82411e313d861f984489e0b495c29b8f048dfb120437e4f05a24a495c782838d00ca008400892af252214b47b8838f25563d8237ed2b50df93cc6206806500b64ae4798808504da1cb435a85c3018e02d40328021002217a42f5856901520f1c78e8ee91eba08f41ea8098a573031400f822b0bd6170a95ac48125593db67b683d71ddd4ac62688ecaa55f449403292570a563da2892d257255e4492845c2a521154abe1c9839d0a6e14ac89a51259e0a495c2959124a55b008400883790bd20dd2892c003071a00840089125072e14e4896848125430de49508374a25b14dc89651258042004489292ab89020de41ba8539254317a437e529f889217a42e15295804200441bc831906e939163298e450fa5401e1c685c29e0b495c782852b20013c1694488671e0a0e5c2958537200d4a4e25392569e0b019478292918a56495a77cc06500d23bdc06280b504d20a7477c41d783ae075430c528d871a1e42944c51924ad4a1e1c88f5ea50b15042eb8558a46720948e791e30fae18bc410859b0b5a48ca941c5470ae11bf600e801122fe04ba2bfc6fd0fb90a662fc8f748267170c2e085470ae903fe06280b50b8617ac14c40fd84d2016c97592bf0eba1a5433b857f0afa03f407f82050c3204cc3e986531049165e22690088b27165c30e8592a4ff43e493ec39321e51d9601080110ec949ee30b86130921242634185e9121149e62b38682a4ef200c39652738c621a1a938c5ed0146101a937c30123c149ae276931aa4cf493c7a3525f80ca3d1c1ca8f4ca4bb019478383951dfd496e3b9879b24b3135c28f5257818602d40e44f1580ce019478a83951e21494e1ce903ea4a301947a25221a4420e5c1ce8ff6a443019477f838f1df904de2679262826704dc0999220a49f0e5c1ce90eea49b1aac3a483869eef0e5c1ca8f76a49717ac34152478c920b549114837a2fe20da920c151206148fe06380c500d219142fb8596a4730c7491ac71b0ffd484690891bca467487c40f5231818a02d414e4811904220441c18818a45707e4153522380d2019c168521f80d248762a38594a4231df43cc4791818e02d4226475d84d2082238fc71f063d10ce175823081bf10cc3c8876c808f011c06f474588160f441e1834f0e8a1d723a9c0cb0ea5088605d8220a41f0fb4906c333078d48268f4820ea40f067c07d8140a40b118c901c33b0c4d037e06f807ca403379c3eb51ff8eea1cda8fec6b10df217228fcc6f90f1547c60a482d2a37f1f543d385568f0b1e140c251bb8cd61a0a8d7c6330ca546b622e919f8c9e189a8cdc349228315042ab47b58baa13dc8a086150c221ed42e4514189ee1754725918e9c6f135c71b46e78a8e45021f2c6b10dce0f92717c5dd0a8238bc2e45199824a0ab28c7c4cf09ee130a8c4ce790a821e9436b85c8a30b150c2e4517b8bda028c12f517986ae0da4017515d860639ea8abc113055d454e31484db1dbd454685b8fc5047243128a2c4df022e38fa8a0c5b30add40ee26b862d20752546089846e9287254427b8942a26710a42ff4f8ba2663e441e88f8aa2670f541eb9042a2630304059844ca177397c28f503b854240ea83fc2f31da318a47685075a2c21a2281dc30512c1405e381846ca01f137476f4fb989de100a7dbc6c11f3b1f543eb4eb9811202342f58eb89efb1a0412f4ee18112022c276812b03353b7e63a869c9db708f411a8fb69daf3e7411c907e9dab15042ac4ed38d3a4b046fb4ed1a586455a766c3bd09853b2e22a846e856f190c15b4ec98d4a17fa763c6f90e51))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc1ce839f226d0cbe89183a1224d0a6e06280b50042004414d85ed0bd60dda18cc21f24ad02ae23e8374800701940008f47000602aa159c08503a61a52055d25700ca019c78880f5018a14dc2958f671ed202ac402831900ca019c78881a7081e01a479380c5018609a406e927505620ad418b8f528157019429b80671e2214ac7b481a71ece103c29c80f5053e13a40348f27018a02d424f82b31e2e020c19791871e72037405592751ea60ac4733432f80ca01a479380c504d20c668c38f38856701947b3817d00d23c9c211838d018a016c0c68eeb0d06020401d80d7255a3d6c3d591870d6a3ce4134872c853f030c05a81c28533193c1694139804200442729124800701940388f6724ae019c7888f4708460e340108011000604ec09c85310a7214ac7b482b30d060a642f685eb06ee170c14f4299881e01a40328f27018a02d4197829904d20c6214cc38100d2019479380c500b6007c91b92810a760a621c0c0c500ca007c0428298865f031405a806501ba0c6614a8f388567019429c853108460e3433384ad0701000e03280711ece495c24280671e223d1c2958f69034e1234244840f000612b418c4003904a2004159800310450ace0328f670002019c78880f500d23c9c6f780c500b6010c1cd8653230e1f4c79c81d704d2037491b923d0d2e0acc197861886330194211838d096e0c64333868f09ce0e0694a829e863320541c68065004200444098375068a3d6a00ec56f0013189424140038b5e194c2bf83a280030e3406380b500061134000800900ca00747a38f45071e3d2200ec0090002007414fc06504ca3d6c7b3839b1ed509962178f63071e3dca00ec00100120e040618003016a07141c6812b2339000e00080091e0a0314061806700ca016c00f80030a2200747ad8f111dfe14dc0d38f6704ca103c775803f01ae0f6c8c38f3904d204041198239053308ac799401d803a0e34061806700ca0c6414c8efd1e1e069c2458537043610bc7af8265053e3d8c77480d71e6200f478e85690b850a6629b8329071e105406380c50186019402d8381086a069c24582651dde461c79e852f25e20e2c2bc82988a5f020413480d50d951446000800900ca3d1c7a2838f0a6e3d2223fc0690c96165207fc26901fd007600e80110a5e1394274812f070110d603380651e1e0e3c789442f872a4a1a1c0c06524423c0a18cc4f3018e030c033806500420074311861b077e1dac8f6849d0916144449240fd81fa1f5a14fc065003a004433384a70d1e12b47838f63065a243c0978349068a13a4494831911fd03fe1368f2e80070004004838d00d201947938f231e4a0e3c1c88f291e5a14bc29a866700ca01a41e2838080030e34034800300020a7c1ce839f01fe42547f090a3214e199c3c884350a6a0e06217868281ff03fc1c0847f0a6a14bc447447fa51a0e0607f829f073e0e740008009071a43e47ff9137054a0e0221ac01d002211fc09784e909750e06333813281ff0a7c1cf839d00020e341c0859701fe073c2fa8435211517d6152908c8b2f3ffc80184358cce10ba1c0c29f073a00241c68efb24fd03fe14f839f073a00041c680ff1df644da07fc29f073a000478284f3071a031c03380210cce03fc217904521aa069c06c83811006170c2bc875d0bd2104c1e387ee885f031c05a929e8133090404c4381818e031405a85b90bd211242fa9138853f000400180091e0a0e3403390ef1fee40fc0d382092246036c20783a1224e199c92b85310a721a0c1c08069213a03fc8678269053e1e54103438180d242740e782a5210d0a7e034909d04d2016c9408677246e3a5404090bd1f96094c8fd4209871a3bea101c5470add000692b8399072e0e4c782800900ce01c48218ffb225e122c000885e80e314dc92b4001872e0e4c0048069213e43cc242801d0022127c09782a52112073c7828397072600240339043034e43cc3338069213e3af420a80c5031606548c3907717e24344041800106fe1d72004cf05071a031c05a802100221c1c0048375090201c410183970732402429b8446840701941c6802100220dd424080c7016a019c779925d1e0e122c7818447053e12b449740fd9d921f6a038c38d00420044004837509020ddc036c56b055900260388f0509e60e3403380210022002424092b506f20a9403685710cce12dc07e86230c36127207ec38d00e200242408011054a00841bc92b51e0a13cc036867f0ae101b6240862125221bf433284b680131c1c1c680650766082400484e700da03f41cc87f5201103f603280fc80db0824004806500da03f629b8f0280db01c43338f050e0e0824004806d0916069c20a8069246203f410183f507da3f8c7108fe9200a021c1988000840714dc7c140fd882a0f3c03681a7246214dc1c08fe880db139c03283b3071a019c3fa8fda80130824383838d1e0a019c004848b0f223f6a004c2091e0a1c1c20a8071071a01a4033842f073210d433387911fb63f8c71081a70b2e3e0c1f69005066248c47f48087000309a406c839900b6000491b806d24aa03f41c58009040649d22cbc38d0f220f3c1c092311fd10e06069803300d23f8c02d8011003e09a41c081011fbe08cc2b581fe886b031c05a8596885f019406380b5089a3c0a104cf050e0e1054038838d00ca0e5c1ca8f07127e) (ReplayFast.packedGroup 6 0x6a33fc615099119de043892d228e25022fac1db041d17ce25884ad11e60d2c4764247a2e2091a2f8c06b067e0ee22e3c2750429084e0ed82128b73375c8e74597884215fe0de85128acf284417882f5144114ee17882f51445122626884888a230d2c73c450b8a1614442ef85dd1a7d14462858dc50bc63522285c5d50bb2175c6a04495975a17846bb448f88a61252244c4df09ba28fa1d2c5ab074911fe2d585a50b5e370a23ec397065d10d632685470b1d0fe657485a315c50efe57083a58b5e2cda18cc34b06922b5a159c59d0b5616a4687429b9a123a04681428783ba07fa132c6270eb6086e2a7802e841318c4722420783c2171a0f7c10f062507b620e8512839f17c406685f2827f14fc71e8e42823b073c10281ef02371b1437f40ff8bc6155a020c6330a7e46fc32940038bc645d2000d2570a6e019c03280ff0082000c1c6811b023a3c4c78a866707f2000209cc6b90df607b2000c001000603fc08d811d00ce01947898f15071a04e41df81130d0601b48d5411d871a000c07f811b00ce01040008035072e0e64828866700ce01a480e8139004200443d085392032073c918902501b209a408e856706ee16e41e783fb0af23e4410386bd013104760338065077e1a0a08dc067086a0e4c1cb904281ff000c07f813f07260e5c08d852b225a069c08e411b8082000c09f8393072e0e6407f8209225e199c0008151006a0e3491987dd0e2a046a0cec4eb0905047628c8001027e05440018399072603d420a848b023a20640ce86db094e205436888250a160a1c3eb413f81fe00040208003027e14dc10d800301fe019414d421b818e03142fb41c5831a029a09fc1c5071a04fc25c41c5871a01943338efb04c904fe089838d018602d409f84bb08ba120c27681c4827f0e3403286670f22099207fc0010912010409f86670b3603fc19f83a50dca1f6c3eb8876834b134422a846c823703d440e84bb0a4611a4292811b023904fe07f80410006000409f8151071a0c6410d81a500ca0dfc1598f6124ae127c29592a11ee10dfe29c9256856705441c6831908fa0aca18cc83f004200441bc8375255a0dfc18c8547243e11fc32f84b686ff199429c84ba863301a403281a5063215ec77d8f288633246408b8836834b019477d8f72827f04fc0d2821b895a495a0d2c041027e197c1c68003004200441bc921f2526204209fc80101fe0e3419f800101ea000c0108011104a18a418c8379096e12ec24791cf0fb61f4c372821b243e20841bf85a7074a00d409f81a7034a1aa209fc48500b604fc36986951df601a403390af03ae14ac228849c84370e3418c84bb255a04e430d821a8633209407f8319103a48cc3ee87150a4a133c40d42878faa134422a8286891f18bc319921f10410c6618c8003033a0dac245848f103e16b4722431980060e34010801106ea12b40ce88250916123c136c68722c6473a07fd25701fe000c1ca8397071a01040328139107e14e413685111de20fec18c45118cce0acc1fcc5670b850ace41f868284db14e41c6813900060e541cb8065004200441bb82b304da3bc2159c83f016a004405485eb063109b61c6802100220ddc41f927881ff000c00080f5008200ec288852f24ae127c23e838d0042004441f85390a5603fc1bb9279072a0e5c0328f6f1eee0f5424588fe81ff14ac06b809101020e542068397084a0e34062806900ca016c00f83cf232a17b411580ff1e5a3dbc79a8f77066209b415981a725d503fe04080c500d2019402d87a1230e14ec7908f3f1e763cbc07f81a706620fe229dc06500b63c7c78c880a8a5f0084063876a8a23008406380910ed60e34956802100220dd421280c3016a14448ca84ef03891446010801106ea4ab420144ff8d461f5a246ce5f0a490fe615992ea87034b6c3868e9485373dd41c78f64850f1dcc236421d88ce189a08dc4db02361b4a055c5e922fd010e30f82d280830004403806500060e3403380411e1a0e5c77d9240808300044038003018602d4032815100860104245821d1e95010e0328003071a49441c78efb1e9101060328807000205441c68efb1e92455c0328807000205440218ee7010201040348f2300060e3406180b500b60084008840d072a497c06b856b0eca0ddc1e79257038614ac24f84ad02fa3d2c46b8933012e069c3eb86b50fbe1cb438d826904e20c8a021c06500e60e3406180b501550106032880700020544039838d018602d401d804300823b9c7a28f1b015702ac3ac86830a7207220cec49f103102ae010801107f202aa08ec1a7091604fa001c38d018e02d40018287023a493c0ce411d80060a1c1c680c7016a047487e83a1033b067487c411d8002019c143902f01ea000c0a88035071a3bec87c80db05361aac3669309023a420a14dc2870006019c817838d1df643e406d92570a5643ec0d3840f0a7214c403284230702430c14d8682870301a484a805b04d249da08ec76508d20472143c38d0702000400181131df60a1c3d082ac850f48c4034805b091a054407a880124ae14ac28883a12146435489a826901b20a1c0d386ab245e1cb409f84ff103514460a8806900b6429c89b90d7227609a406d8287034e1f8a246c067208a0e8482443818006000410483810913054440343a3851a0e2e17b83248703019c9299044865f)) (q (ReplayFast.packedGroup 6 0xef44d54ee7833603840e44d9d9dce10123d7d1251a7236e45e58d9d19760a343d7468585d21a14313525f877a1ed2892d1250bb2176c2ea8b9ea4bb150c72a8e8ea4b7496c6d785db178d496e2ea85e11789455e8ab85db0baa2f7a7a5c2171e95494e27c8eeb24e549461468ca4a37318c42d191b8a4832f142f38d30a47b13e46525233877a3f6a8ced19b05fa45de91c868898430ef48bb87370b92085c17e861505da056c8b54c1198220ef48ce8c210c7a46ac6534c119916384c608522f8e9615da3fac3bd09a61fd435886b7042e1be48b082e905fa1cda910c5d50bb62f3290fc7d50fa648648b085cd097a49ca907c50124e5481673687d6a4070bf48cd51fd8b4617fa8f0c20b0b29475e2f48e44a38f17a47bb51bf9c260c0c91c5087899e1adc8e286b10df213dc36d918f02b6185430885cf24c6085c84351af89f208228d5c5010d0d467661a8c290b9a1cdc2e4821705fa1854176815b099130862e68737042e0bf47a58c209de3115c778519b8c92462617482eb040e05bc0b891f098430c0c61484cb18411cde2e4860f0d111c4e14687130e6e1d0c10b82e905fa0c828c2c6c10e6a0c928b8d28f0771455e6e785e117b944f66b090c31ae544ee26b84cf1ac144e627c91e6a24b44946a485e717b544d626d84d9148544b63c4873d2379449e19983caa24b177c2f08b9ca2471cf43c44dc59b8a17842ee8bce9b8b37142f28bda9c6b458471a50fb89b6060a877c66b23593b5e27b8ed69a5b13642678d2ca1d30c0c95450c389ee362285ecc2f060632da857c64d0a9e189a853c50109ee3632532d0a71b42135453250a7899e136c52e509f89ee374a844c6250c3e422284ec2f70919425617782eb04fa08aa618cc31099e30aa846c4cf09b23222845c4cf13b9289e51284cf144d42261058598a10f0bf4176508382b60bba6e9cdd3239d41de19f8482a093015c1bb4cbf997e136c518503f8c523b4a80cc22904c1405e241833f0d99402632586269e7f175c79f500786160ba2801d003148e1364532500389c2136c69e4fffa3ae0c7a52fca5f09b2136c5204d3789c2277a52fcd3709c2297a7fed1e11fef056c7064fe9a30a3f9e90d8e8e9fc719ac3248626982f305c2678c189fbf115c5d14fdda36e1f5a73ec5d71cfa45027edd185243636227ecc5e50d813f5e1a48fd5a2823f2e80b87ac813713bc04d4fbd8bc63dfe1a58e289eef19ac8bf4f7588aa38a27b8c34b1c3d3dbe31882f71dbd3d9617b86c29ec3134426e84d71a553d2e0ad82ec9e7f176c5bb4f3b842e31ca784cf090f593cd627c86869e63375c2e446d58daa1f4a797c53f0c664a8a6ffc5770ae20dbc6ff4f2d8c9a0b42447c4f9111d38a63168e289e5339443444f2197222eac2ec8f209e4b01440564f238672480a790c6b10df2461278ec5d71e393c7e39885109a7f34fc2f285e3173934fe5e785e71a7d3c762ed85d917313c6e228846e9e33107c2cc4f178606306278ac303063d3c4e144825c9e1f03940534f098e0611d2783c09104c51a8e27c925b0d453c16325858e9e0719ac72d4f0189f242ea3afc75f0ffd3bfe18682e89dfb0ba40da81749df715042eb8ef9a346156277bc5410bae47f277ac339021e46943b54ef39faa3ef42fe8fd69de314042614eef8c7614049314eeb9c721472773c76b082e101a771c0cb062d3b6e015876a9daf13e46bf4df389d60db46f94ec98f6e1cc48a0481b8606206a75ec6351dbd3a5613982309d2300a40158231019a1daa729c0c90196394a741c27d036a0c52700c7231c013a063eb8e4b0b5e2c7c7228adc9cf3118c0174c738bae31ca709c63d06061a226f4c33b0ed519fe27787d50fba1dcc38a8de88c131c0c3d641018202182430585cf23f21322080c6b71c26471433f403b80760402734c33b066615ba72fc1e503ba15c2729c2311c9b00b43b545b98c6616e436548138b46362440987f89c97168c8d74e4586c21b9a721c5a3173539061678e3d8366042c0ba4e2d81de1132710ce6908dd385e19f84729bfb056c1754def8b62151c6a042038b62080a6f5d2191b871f0c2ff4bf18a022fc26c4c6390d0d3506322858e97e30e0c89e4a218cd6191c9024a1188ca189a49fc45518da24be8e3846c925314046c4490f88ca050c70b49098a0243a247fc11723c923ce06481c8889f113c3eb45d18a861742476c5a90411235e27c851e911f4aa441bce3924b1208e062802e90430d842ba481f80b2101a40ec6f90ff61a2240dcde722b107ee1b781fb0ae9204e96087d6902306ac067480b8a821fba402ce2d0ab120062ea8dc88feb17342ea8dea8fdf18c48ba47e384e60a723d5c7d50ca51e866eb85cc8f2318ac3c846fd8b561bf23cac1e104f608c23c8c5d70a82384a3b2cdcf0bba371a06fc0db01bd04fe2ce813e8083167c020475d8c7216023acc0e700fd1d162eb918886570cac3a2470d9db63b5a383c0611d2114462eb8510891f18d4247447d884a11f204cc03d013110be1cc842e8dfb175c8cd46fb8baa392a0f5c03703d51b962cf8e828a2b06c428a44cb88ae132a36dc4cf1bf9148626785208da713bc93846d1835a0522366c5d71cf11b2e2ea91848d8b167472146bd86064752351c4d71c7d1a8604180871c9a021472093571ca51a5e3358179005605dc065876b036a) (q (ReplayFast.packedGroup 6 0x2c6c24a8ed91655125643185e90a5e39141b79291092a2c8427b8ce91aee204c6b944958bd2391424a8aff24b617a426b87af1d021f543e9921922c2497458f44958bd239141b084ef09292516231833c892b13dc674849516121ed41dd83fd084a46e4582486386de4a444318b2119d22c1a431d2911ec20dbc8928dab0f5e2bfc89586311c96494c983929f0cd6218c5868b1f255e37ec8ee47afa60e4a7c3358d63128a18c495791cf0faa1f4c3ee87732432458438a925d1b5a477446b8d8486df14bc9488e5f06de36ec4a68d670b6e18b46758bcb19760bdc3d782fd06060ba48618c3286df397c2978ce506c20dbc2f48e051681339672f9291227633946b08bc5248234c43168daf085642746594ce5a52233945834e5f9cbe2c6c72f852f21ba0d841b785e91c0a2c9286ece5f21ba2c928eec64b0c4e1144232846308de46048bec1130559228614682f71141437629792911ec22bfc59190dd225710ac57750dd8c5a2a049208e970c061f0c72a86c109f212a49814e97851a2b2272fc52f1d2e3b641b78b2f0bd20d842db922f0ade022c2a48e5e9db33a5c9488b01165a3b6457850c3840e192416a82cc9db318b495a8eb78fea3aae54182f715953a5e2978dab06c2471c1b785e90d2238162db922f0ade15dc045817102de15249894daba5223394575925f1611339627b84cf19ca3a5a686c4630c4d340620b83c88a5f14bc94884ba99ff3fdc75a4ceb8bd24aec0b89307253e4abc2b7857106b64602674c4f709ae18c463a87890ff23ff475a4ce588aa1dcc391846d08de3ad419f811302b64b32640c2f72175302e3148f6e8f8b4864331d16124b9196614687c48a5f14bc3359307181613bc8e385e90cc6196415382a90ac207d42b5874b0322189c77a8404981714bc2d881cf2522302c6728c0b0a5e44949488f610b3618b46408cf9177e32bc6958d9f05ee10a49514c8198162cac605862d19022bc460592911d6e056c7b093070a5e16c40e7917d077a0d1498483cb06ea44aa640d12519fe320466b8b871a020bdc3fa4c0b8a5e111494882970b62073c6058ce9192e338c68b92f3084e4372674d125039e13dc6748b0715d60ef421387b51db245548614ce999d633449198ce898174a4475b815b1ec214bc2d8859b0c5a302c8928eab1b55302e948852f0b3616c47b08eb702b6302c6868c8905ee2e52686d2910a5e166c2d88f611d6e056c3168c0b1a1a05bc0b89307253e0d142138e0526064c249898667054d343667d8b8518fe0bdc7554c0ba24a1154686930b1d6a1e243c587090eea1a943fe846f23ba302a686cd0d1d693ade175874b054e0b547904d0da24a1e2c38486f90d4a1ff475b925d1a1a336a75bcb8d190a35746884d0d8e121ff43c586f9077a49743da8d0c8a5f4a3c277836f0bd23adc297835b1cbf17a472f82e905de06d40b89313054e37fc16a801f25194c4e0fa931323014c4628092ada38a1312947d291251e12ca8bec62d079e4ad422a917d068a24fc71483bd19760bdc5e5517d99fe32046788b870a020bdc8be528fa60e4a44956816f02e24a7c94793092622007c989d24725194c461ba91810ae54c262319308a51b4a7c017928d018a0c5c174530b89ee4c02984c66b0c8e4a3c3135307824e4c160fe82ac9c0b38148da5303994a0bdc5d95301868a109c8e9d1d303494bf63c487750349430e8438d629817430c605842d0bfd302e66a8c0b25f713dc96d50c39a66430c6a352f39ac60a345d252ef868a38a2956d2ad212a1d2c00b802d06ea15ca297c36f09de17a429792af0add4bae103913d85720ba26d5d13b0d821b0c3e187f70e1244f475a8daf1b5632cc67d8bc50b4a3572790c1af1c653aae89286c30e123c8475592ee9e434bac7908b91077a2e92719c2ef1c660baa978c63919e54bbe26b8eb515013aae26b86b70dae1b0c3848eab1d6a2c7a975c6b70dae1b043e18eab1aea32746aec28d0c0134661b48572984334646108d5c99cb111414b8ba71a3235a467292e308524372974ca8325c70a3456552e183b6165272ac7c30f8248648b086870d1a183c72a52dd8f861f0490c91610b9a394439b52db8c7a1a1a96ac6c1261539ae14692049c9747f47358e4a9e0b151c78252d38506083a95ec5470ae53aae75585431ca93d867b092bca59f0a3419251b7a36e473a966d2ad0e9642542ba80170d024b1a965c45522d14b1e0cd80e101514b1622a916aa587005c0168374a57b4af426c84cf1a2d4af668c84d31ab94aee956874b0ae14ae62a38e58a48349042ec85db17293ad622a8eb4a56b4ad42ec85db172d4ad669c85e717954abe2a5854924f1125624a85d50bb62eba1b7c4ef0bd2006404f836f1b391a9e3538470a51f05c40b7808b0a9615248d2928f24f14ab62a59094a5470a343024eb78112023c05980c11d6d4a862298e28927f134449f4e5f9cbe4a369469278a53f022c01290949c03133c700452f816a031c297844d07f94a46948837106ba13b4335812b0fda0ab42b681f50d060dfc93c4e01a5be13d470052958a86172a949c6291dbd4a46276812b09061fb4156845f08c2495c8c0528f8a264a42843c3bd210d4a36062822aa50f3b9c0d782eaa4ff022c04682eca4f300bc93bc17121291fb604587eca4eb152c0f352718d6e471496f84c9136a) (ReplayFast.packedGroup 6 0x11469f85210f061e6425184f7131218ac5a482f717b624fc5d74989899e18ac85d82f7173d1e6631589890f32265c17b898e932f13dc26786c1210e1fdc4da86bd2552480c4cb479989ee133c5a482f7173a2ee422b8705237a147c3cc8b52973b13dc1de8bbb1727133c74c9146969313dc53dc4cf2175262627b84cf14f626ac4c4863b08ae0bdc9388ff724c529ee27b84cf19022e4c22b8705237a147c5a48799982e1e624cfc12b05511e0e11f8b228eff044c964471785ee1e0c8ae4521847e011429087170946332c648893f19411c5e290836f09ee1c5c65589a50c76115c38291bd09263014098864905aa0b4415382a900aa040a382c63b09ee1dfc38287230ffa4b7c7fb868a8e2f1484022823f06de150456183bd127e1c5c603864923360b5418682a70552015409087898292040c168471789ee0dbc0228d3f1fb60ac431e871709da04ac943815b0db61e2c38486f90ffa173c728868a8e2f267c64e815b0c8a392a290ccb5047f18ac1b780451a7e08fc3e484a31ec21c5c3c48a7d14f62e74215834b1c6a148253dc7b5077a29ea3e4c36f008a34fc69084cf09ee494c7108b9d177210ac3e44e2189ee133c3da83bd245e2e4a690cd21172a136491c4d21a4a6136494792911a413816215848c847f423471084a3159213dc562823f191e38141a591d29c6b47440d24e21a11a4884919823f195638143e4d2410a3a056c3cc8e3505d508fe3da83bd158501161b7832b008a08fc3e48cc31b4e2f4427b84cf05ee128c6b7862d21751f2611f836f09de0cac02284a323722b3423387c90c05307e27b8c808f9313dc710455d89ee18b4360855d0fee3922301cba9051a1f24301842d0952339a233d1b91782357c17b862d08cd08fe277836f0656011411f8b2309ee133c2518c1f1c422eba60fc36f065608fc59184f7099e18ac60f8c811995307e1b784ef06560114251823f1646133c3158f1f1ba21c0c3848c1f16113d2e08992b09e3f08fc56948058f861fdc300831b0d1908fe11f836f09de0cac02284a30e2e133c27b880514fa388692c879b1b8b1dcc3918c1fa5623ad4450c11302b64a1a402c4cf0f1318ac9294717950218ac17b8aff09ae119a2aec4f7099e1b0435b87f7238a1b5c3468eb50b960bf47a5423f94ee2b441b7832b008a128c56484f7158a133c315855d0d821adc3fb91c519fe1a3211bc5410c0208dc11f880523fd15761b784ef065601142518ac909ee2b142678647095215740ad92cb225a1e222aed28705de3a6c089821708a238848ff424987760a3417b862b0cea1c5c12480910d621b64366833f21ba2282233c6c10e6a4b3a195cdc50baa176c2eb8bd0808b119c0ad836f008a3b5c1958cc31b4e364431d92df0e121ff435e868b240630f2195c04506de119c0ad8ed706561574267928d24a6181c305923d22d1157676b8bc1252235fa195ced7195249046584321867e1572022c46702b6307c0bd8f1f008a2eec9208bc6808b05ec946867309ae133c5d98bc50c76150419086870fee1ff43d392190e2a1724291842d0bfa45042ac804506554a360bd923924824a343fb87fd0e461c5475a8521174610b42578b82a51b1af43469203169948e60bd922f17653c7e0bd8b7124822dca60fc62b08ce05c40ad836f1e3e4a342678b23099e0bdc146928f25420c8431e8c1f23360bf491c868ca5434a3c948c63b2521305e71a919a8643133c34387fb0ffe1a9438d8603085a0c8417e83032336305c2578c0ca5230bdc34387ff0e364b3a947c28d0a36180c3e4c7c90e360e8a946c2f724a642ec27b84f91b09494e146901785ee461278fcf1f099e2b2278fd2210c563c7c36086b70fee471480b91690c221a1a80bcca50c761a1a78fd22109de19ac91992411956150480b864905aa3c7c154812b1929405e9108bfb25b61fdc3d3872324323ad48b491ff133e114411d812b202d490631d92df247b1c243fe8686a4674884652922f8c7638ec3434c1789ae305a0bdc4f702f5488627b923ca1bf0a3486f481d903a47fa233c4671d3648463a5865f054d119e2779287212a00b4014812b08cd47fe2a085ca9d3719ac74d9094a3df468c8a04f219e420baa8eec4d7099e358a8dcc4d7099e357a3c4c7890f161cc43528ed5047e18028b2c6e30f45359e6b3831ca27704ec813512d8b562b02895c5ab15b1437621283fe9d831ac42a08ec0933f267c64b50c399620bdc5e0509d98da47e42e44f1f88aa45a43c586f90b920eec22a91690e461e6c3c4877508d213bc78f846f0a3a0cfc089842507fe0ab404f81ff234200b42334f6588e618248a04f1fa5fa4b2a78ecf1f0d393b660898474927f0ef41a581a5127e1ddc0ad86f91e760bba740c34b254134fe78e8d3e933f2fe44cf8c951cbf115c72f4e4b8cd6425417780291c95397e27a912d25bd064e3358121032642541778e4b805a119c74f4e458c563bea342c66b0d09385e8ff84749c0b332c2158c8e9bf706bc18b4dd18bb63d926ddd165239d36ae38187dd1bed359e352873899d718b426b8fb699cb18d46e84c3389a2115415685750226385a5e5c4632301218e316909c8f5f484428e452f81de0724065844a892b0a34562436f8f5e17a42978e45092a0dbc595922110c525361dd91ee90c718c463a87b70ff2497459447af892a)))) (q (q (ReplayFast.packedGroup 6 0x2ed433984d71936206c60d4bb586de08ec6618bb50bb634865d48ce917812ed61b7823b198618a467f8d210c6e473c76f8e710fa6430c5da8ba89a43306c6748c2a99ff326c6748cb099d718a475e4cc5a186339465482f7176d330e11d804506de2cda65bc4f70c7a1af418187f724c61c8c3059168994f192c313821b8a9a086a2aec5d70fee1fe43d3873d1daa15743664c2188ae1b0c777870905fa37f4262423b847630845954c8da15e00ba610cc21191a04ac2eb85410c620ab40f491750b5208ec5964c8d84762cac610823b191a2c0454184d116922cb2646c23b16353206268845518731404603435986b2120a614c02d03fd3086022823b165d307e31d813b0d7a306695b849284cb192c1324c1788ae304e60391ce98231154603c7d50fa61c8c8b08ffd09892f4610b921923fd2e9e0ad8ce4962b135c57f49ad9cb642bc93c455d8722124211dcb150aba26b4674823b16412c565d3812b055a1d2c0ad82a9008a0dbc3358c1109ee13b409581e905ae2f446728a7f19ca133c58a85e5180e2b1a608cba702560ab415484ed008a0dbc33582d717a218c48e787d322c23cd45864bd188ba2f42605c2a9008a0b5a5d3cba7008a04ac1568b41008a1d2c0ad81e909da13dc2678b9915aa2a34603c62b05ee374434e87090e621314366845120ed2f46241864f179f01643c94bc9995a0bdc5de4bbf996e0bdc5e4423b99d218c42eb8bbf19d6265c32987d524322a042eb823a977f16a459149ad8aba2efc4d68631158a302c84f8ba4977f133c57f4b53862e0a1414085928abb0dbc0228b531b6e33146b88dc717a6176c26b82f70aba36a25a9c04516a62cba5dac4f709ae45848e28cff23a92e9e0228b24973b118c2a69008970f0d2c784851096a72d4c26b8045170e2f745e484f7127e147c5d0879b09de37125c3c4d7008a2e643158b87199a307c6d84b8789ae01143158b9d1ba21c0c3848b251d6a056c5c34b9f88c6396a5cec04515a92e662f285d717b92e1e3a58f4b05592d4e0228b0a969316a411b49bb869626ec3bf8474846f179431582370d821adc77d87c30dae18044dec23523fd08de11b87c30f4e486476a823b847647fa1c0cec923fd074e0e9826784ce0e024ddc62b1e3926b62f285d71759265e32991731da9262632987d50f4e1dcc76a877f08dd1f2616b82a88f830b5c15346098c1214423ccd0750f81053e16a899e808b053c022870586de2c9a0a7c14f008a2caa0a7c705029e175c315804509461e645df8b971d6e2cb23cccf610bae18ac75586b70d621a748b091c50dae1b643ba87c905aa0a9c15481e902261b3425487991d9630823e4ceab0f922cb42eb862b0fea2bc23e4cf610bae18ac657871718511e262eb862b0f111c160a7804509463aac3828bbf179a2e9c26884550f0612a45c34705965a2c6c25184ef0e0a0b5415381e90f92134458047058e0a134464c8c1911430a348df47058bae18ac565870506062a723e4c62b0bae2b2c3c4c2491ded1e0e2eb866d8b563f5a301c63b08ae1404732868a8a4300a493b41938c5639ba0a7c5d70c5601140a7860309da14844c4866d0c920b540c982a88c07053c02287890c0604ac0ad82a9055a0b540f48acb0f062efc5cb8b4f176a0ef428084cb0f0e1af23c1cb1b0f060bdc2eb862b1ba21ac438486d90d9a0cfc241845122d61f242624789829e01141b789890f1222824c4cbbf172e24fc5d348a1808a053c29085d70c5619b23e4c5011a4519b67b082f70d6e1b5c8b08dd10e1226247378c11137914863368c98829f01140a78603025605c40b782a902920b54290414f89de01143e489971142053c0ad8bbf174e2d3c5da8e1308aa13442808e64932f0dbc3c4c64923360b541868e4b054e0aa40b880550f11053e02284ef0f92053c450816f132e0ba410b89ad137626f42688f16937b0c0c61449bb937a35f461489bb1b3e04ec1468297204526f62688d510a0208fa4d6c2f71347175c3158ec0932f143417e8317050a09dc4cb89a309a235446b4850121bd268e6be8c291376367c74b813b2051265e17b85d70c561adc8b08e6f131330d46cf8d8b0a021af2450d2111c951f266578ca71932134422a863b0a021a1c3fb87730e4638fc45084c48f3334ac1a38cf88f072bc42698b1a8a4304ac15681e9055212bc14b8a830a422cb417b85d70e261cc476a85ab15bd1c167378b2c8a432ffc6538cbd134644b4971813b0a4119b6657893f1915180e276812b250d08fe2eb823e8a43199c81344679c761a2a0a7c14f029600a484a423fa3fe486c346404586de011411f85210cda34fc3c1846709462d2431686031add119e69f84a308ce369a336d0c30cda0bdc5cc8bcf24be2f42336ccc10cda3232290c36f008a34fc11f8d2d0a4214343c187991dae1f244c4862d0c16265c4e38d8f1ada1c1409591bd05520b5461d49978c1619ac1de8fdb231e3b3c38483cb06720cec3fe86271fc61af43228c3893130dbc0228d3f047e34b42908b490f311f2669289ad08ae1c148de90bb182618b416a899f1a351e666bf8ed7137a42ec28f862d0c161e746af873d025646f415482d518551e0e6608c8d196219b61de87b5198514861b7823f218619b4022852119860bdc5cc8b9d179d148611f804506de1f246608c8d24be32c211fc23f06de) (ReplayFast.packedGroup 6 0x373421d8d0e8abb04ac3e4455582560aa402284ad05ad0a8e28082a28a13114c58644e389a62baa22dc64d0b21003e195800f08b6138c2688b2309a22c842d48b9b0fae0bf43ea8bd105d1138e27185091516138c3158f6e8a1316a4315850889c72b4c02285a909c632cc3eb84550faa301c70f8501069232ac2528c8489c72d245b9863108aa16a44c444bd88aa114c652445b960e150422d84e3174a2ebc2d488ed0fae12f479844e389c62c242d48e6a89c7325c65084e30b5218c43eb89970c0208d490f445b8c56116c5d78b6f0b5214267db8b9b0636481222dc62b1ede2d2465042a388ae116a124c34b12a9003e0078d3f054609242848bdd1b6211544ac89388a13003c1518959049234fc284893f15f514263158bbf1a6a1a743ba89ba8493003c1518d3f176235e468f8ca305ee359431587f51af5003e007826504910d0e3d38dc284932e640228b0b04922f746668db105ee13447ba8349094a344a124cb0b151a2e64315804509d20d0c3278ad5164a134422a8dd10e061c2423789510226056c1568c6d03d209245a14343973218ac02284e915aa0bdc1a184d108aa374471487030e120d242378113055a07a43a5815b18da09242528d1486870bdc85e8c2f1b6618f42844265894e0112007c00f1a7e0a8c13289590aaa110c3158343127e24e45ee4343974234a464982f7068515565df870484cb18ac6ad8bb119460bdc4ac82651ac90a8e02284e90cd617bc713400f801e0a8a290d2ad0d6d0d3631d8c190d0d0a8e5cc862b054635e45ee8d97199a0bdc6d8834389a20992151cb990c5601142748b0b164a134422182a3199e2f7c1a68d98854713441a1863b05450d0e5de8cad17920d0a284c28d22ed0d0e3c48e290aaa08da0ecc63b0c7a309a007c00f065607642688b0709a20114584854109a218ac1a185ab09c618042ff85090a422e8c31d85010d0e1fdc3fc87a70f9a1cf48a0838f24f5142621d828d1929138e72a84bd25b910ee2d5863b0a02115c3438e550fee1574300921913790d0e26884b118f633845c08501051a3954895860083b3003c1958b21008a07641a18b2287034b24089847086870114258834306921bf42d583810f4a1e9c10b91610f860ba430082fd0d1218ec9288bb2868719cc63f8cef170a18ec14691bf233a30321a0c67306061d7c70941d9879e14640be84e31a9e325c6b1871d25e612c467185ab0c021f0c72a92dd0f4e14248a083410785003e007832b03b218ac022843b068618bc258866d17b62dec5c68bb90b560d2428082651c3e2012336c4550c561e0c449834902b611b4175877105fa41d21a1c62b08761154725815b0cda224c5c683431771224e22a862b0f060d247ba846d05ee1dc49888caa8f0732141a68cf48cdb12c4022443b993e2eb41a68d56868714041a4892f09890766022832b001e07641a1866d0c5e1914258843b05462eea21dc4550c5610ec1a48f751faa0bdc2d08cc88cdb0114195800f06860764725815b096219b45dd8b7d0c060bf4181919b16a919b6315843b06923dd417b8ad28877321c67b834d85ee09921a1c1d908aa011433683430c5e1914151834d09622e0a1a6c43b096233ca1a1c1d908aa19b42a0804509d2392c0ad84b1213a064c63e8b8305ee092411b85551ee9076631581d922aa09946ac41d983b218bc32282a3174610ec6aa42a38a02064c343815b0fee2f4417741d9808a392c0ad8193174608dc2d584b119c1064e31d850108ae3994343400f808a0cac16c8aff0f060ac48cd82fd1592003c6c18bc508a60bdc7148349096233ea007c62b0a82064c4498895176618ec22986890fee1dcc90c87cd08da11bc8ff834d068603e40ec82a3001d064e17b81931b0a114c7148349096233f24d6c3031d491e0e195862b15921e0c5e28c2d1b5e0c0c737478395fe2a6c564862b0f061844229930306061fca3c1c045135a2f1c3c184b1170926b617b8e29069201142588adc92b3256426884d31a3d25666b284dd1a6925561a48cde927335e46668d4b05ee3dfa382cd871d0234d2290c4551fbd110e22a84571ab510ee2ce823686df110c21d80ce84cb1404610423ba3f245aa022c23b0e0a08ec1b78939008a133c6d2404584760dbc49c89ad1b4a13b40228dc712b22554335812b0a420ab43a5815b19ca363c22e84830942016468282651b7e478c3ee871509ee147a4d6c36f008a08ec49c8dc71ada33a46d249518e963a6c156845112a124e6661823b06de19ac94f8b51175219cc33784cf176e11746968cb1127237cc318881b239e30ac3ea87d32432458492e89ad1b452ea65a88ba908ba13b41b7866b02560ab42418059176a46b40ef81fe976b2ea40958c0a9753330c11d836f176a34842ed903e96a3330c11d836f16a22ea433784cf1afe18c48e787d50fa648648b0925d2552368c17e864d23112ede11d836f23712ea6661823b06de2ea42ed8bb7178205ec3188c1697532ea42768cc30c5208ec1b7812b250e056c6628ed29753330c11d836f1862176c5d48bb71782114c318817b182530c63148ed3176b33fc86182f719d22ea25a8ccc304760dbc5a886731862133c40d8cb096a32ed4661823b06de04ac156874b02b6331465b8f3f0bb62d445db8bc119d70c0c3014cb799d635fc6548cb718452ed6661823b06de)) (q (ReplayFast.packedGroup 6 0x2fc05e80b301120234045867d0d1e17dc1758513053a097c05980bf053a214c4258843128621d2769c0bf017a3b4a77bc45709893b7e2fb85929daf136c2464e47811202343864943860202341468e471286432276ad0910af64362769cc0d06293b3e24083789d9b19f412f4dff8bd237fa190c4510c2a0c847104e2f8bd215ba004c4eb06d6002406a4caf880e100c19f83bb1c5d289e51384db09aa32ba765c26101c6029a764c54b03e60352760c5d5252539fe2ee8e7e87d30fa4072841708913ade2eb91ee999b18dc6664eb58c9a0b4a757c68924c24a12734ce69078d3aae84b9033056a43aa752c2f105fe452418e82171e253a6617f8e8585e2460a695c2891a552e1616682d103722e148d681489d0307a41534e719c3e1eaa732c22905dd02b602780ac9cab0bdc18e4e4b805a083a724c5eb03f24a0a71dc5eb0ae106f62cb802e836f06dc0de4e3983320fec2f58eae80bf017402f80631e21306631d8c190d1538d65dd8333003538c622b8ecc9c4717a42bb4e2189da120a707d0e50af6424a6fec61f05993156042808320cd300e62a8305180509fe13f82308b3f384c91a915c827318b426f86c08133026459b8b430b3a2cf204cc099166a168c59840998b3e16a459d403d807a090409c80989be7085410882c123d137ae01383769bcf03ec0b343a98d2e0ea21c4c33108220e225c4c5e10bba2e226e9c0b701961122363c0150d8d373e15082e2837706ec0a64dcd810a020c7ca46c780560dda35fc6c70d7d2f662a385b10ae109ee0f0827b041d1d460d68ee68217042c5ec468787561d4227dc4fb0d0d371e082814a9b8b06e40a64dc389be4a4a6dfc4f51c4536ee2d485dd1b6718ac32a860f1df136a617c8f149b4749cc96d8c369b4313ac203420185fa08041664d9f9d1e49843624d9785ea1b02695c5410db21be469585589b2b37ac2e44d8f80b22f026c5c3e91c6134866908df69b07019c175810b005d35fe2ef8af69afb17542ec8af88e4318f439091d49af3089c02240ef8356022c07792449adf017490a4d6d811a022412d8842870f104419883869ad3036403a4d5f8c761c849544d55a46a2e8a22cc4d90d8103d607a8459092535460ae92de9a9f0e4c8974d4b89ae374a696c61d05a134ae67f81e9042e0972692c62708f20ab2691c4dd236934863ea87732369344e32692228feb151c03487f49a1f0d943734d0d85f243ea09fc639027d1e9605187a48cdb175c3364cff8bae47fa0fdc5ed03f533f62eb914081ab17a4707409981aa0262642c5eb19091b4608286d0880300b474243ff88021a041ff4cfb8c563f6267bc51d1c721a2a67ac4d30d3933ce02b91b3025d3396024807c99c318d43294cdf80ae0dd2666cde70ca51e0e2d18782999333246e785df1a9533262ea85d91a99331627b91d499870c048bb4cb78112023c2024cad8a920d742b7490389a213744814823817e208a651c61d059d16362c6862699271154239499186022642643c64d0b2932162a581f30ae131f605c88f2986306ac1894989a14e26246d04c2f805e05c41754c2d82e20442615c64f1a19301e27b8c069843062c7904c1786d6101a609c35d08be120a508c64b14213036045808d05dd109e2f3842709b21232386c70d21663e9c120907a981702cc05e81c89783023c5e041bd837a0baa602c1710242066a5fcc30306022d125f1d29900352f7655684dd155d0a5605980bf05292f6e07681c8809b013403d4bd9836605225e8c2f722ed2f2e0ee822e979306d41894bc5a38a1b6a5e0c333005d2efe1e58549066615d213ec27d04612eee3b5801a97730ce41e34bb785a20b340dc8148976b467c5d9c59717952ec61528072975b0a04108416d82da06b40884ba98c523eda5d1c2f106020c7a3a6c74d05952e6679e90d1072643524cbcb992301225644a8996973304841544b5186022f8a547cb51151e2a425c2c2d1021a189a5c1c39507423d1a5c0c5710a92152c1568b73824200ba24dc49b092e189a5b0c03702392d566728b1e96a30c0c1828aa8937b000442a49bb8c6236ea136c63104d9265e62d83051811262627c8d8692b304ac15745978c9e284214cc5970a2614340dd829892ab07e4131495181463ee249fc30125fd24e627c84f7161924be02b87ea8333066434148ed98960c145fc489586060c045f9489389d2389a402c1090c4d076631881d88feb16c432285948f4b13bc5b043f987f22b9a3cfc3011d1d1e2621485df0c091e0e2ef86548e3b18a480746438c6239f2261c64308ae0ef426985010546448c2614713980a269409d8caa8b9f085c1dd85ce8e0b02e405b83168cdb15042e4443b8b42373215ec4d30c05003e007812b055210ec15e832b055a07a4022849f09d212ac3cf85550fae1fbc3ea92c10a7a150429f87a70abe0cfc241861f23120ae42ca8cc71b962f5417b87128aab16b42d48ae68877155400742bd857a14e402242bd8cd6011427486830bde003c2aa814f1682003c2aa812b055a1d2c0b7926d031a0aa402284ab0f3e053c24f832b09d22c9415e8df306da187c31283ff23120eec17e82b90b2a10ea15ec045001e127c2aa814f02560ab43a58b2502de49b40c682a909561e7c19584e90cd6040c0ff81dd03be0ba417e82bd0c4e165423b83ff077610ee7f48bd91b2a) (q (ReplayFast.packedGroup 6 0xb8e392872305c6185c8b450dfa3921b6a86ec5dd20f5195e17f86569bd7004c6f550d98b664a0a86ac301240128362168a0ca1a30844759827504b543260a181109fff0c0c7ff4f7189b61d8a620c2ff0ec5298e26c84e114c50a7614e825a987b30f42eb8c40938f271c4e485d71395271e2ee85d5138d124622b8501092135762f08d5c9e6b178c7b848bf89a222fa21dc5a508750ad613882b491bb18ec79a4395872a2372718c5d50b95362e2698e30801f154c007435989d60d6220bc4171b15430e20f934a9faf06547eb4fd983163f626e6c0811b9906ce0d9920aa17b186c3108595039d100601384008f0718cc3c14ebd8c5a3af240ec5d710390a6621082989ecb175c7b247378baa1cda151c63b05452e1e26e8b8699f3135c98043e189b20f82677ccef09f233e20e2c0e103890fb602a91d880a7014c19983ed06ed42d693390f8a167139c2f4843f213f0d841fe4e7189b20d2c738444f889e479a145c28b0c01425e27c8cf6a1270114848c5ed1eed42360ee827e9f67177c7d950898a8e487494b858e83cf082c0f3508785420ada6fcc62d1bf139b673686529ee313747b84f3d8c5a3cf2840c5ed237541f617d85e10d3941ee17c869ca0eb140413648fd91fa457a2d0c53f0b42160235ec6bd246a36a2833c5d52409339e315862d19cd0d0e2ee834319f93b3e02b8ece898f134c263476d859e0b44140876ca0ab09ec17482ef050206d418b46bf862243021a7c2d5054d08ee1de823b0b91025e3308682807f00fc1a786bf012d41066fb88fd91fa1f7a814c3012551126626e9262837712640dd502386c2388a4f7d02313de0bc44f6502385ee0bcc5054f6385f60be45ba4f5f85f60bd45b4441d883a3d8a1bec62d06f93d767af83d51eb93ab67c5904086330c647568af2a033005c014812e8fa302e43e8500f805200b49618dff06f13ab67568319068a2b82805c1270242086a731c0570f7d0c6618c8eac8827104c7314ef99df21034926500580aa01440cd4ffd843230e27fdc34b1ec939e60848e789d8f172c76382e0991b396c6464fed9be207e44cc4fdf820e05d2787c04f1e1d3f6608381ab02e93f5e07080a7809e029a6e0cbbb0c4d2fee49f8bfa88ff11fc2ce85a515c111fe57185ab166110ee2d08b3485370a6c23f843b0b5a169c6e0443b88fe37242a9847f08753f56016822e9f7700a400a81fe9f6f012c03d4fb3885617fa7cfc33b07953e0e59085411639333617f8ccc9f030d2c07f436d86da067268cc5470b6634627bfc1f71ef3049c1564f7589c219d27b7c61109be37e216fd0eb216e0b7c8374d679ace18027b1c3330ed53d2e2ef92ee9e7b137c79e4e55851a395279fc4df146d3cf608b8df8972713d45c9423984723eec7cf82351f653cc621f81ca9b03360427c8d9a9e3f187c1674f1da0aa3de40a8900a9e2f03241084f158bda1122263c3bd0df6131a743c0691e2934560908e189873175494a49998bd615d24c8c2330089254622b8c388e5b0cfc1dd87a48ddb114c1a584dd08d91ba617b8cfa8dcb07c480c46bb83ee04b415644c18bda01121e1c0e501490ace2f68950850b18741664241881e06a4396423d850a3a1a0b3c3ed224d057e4c88303060a2662002c40f01ae0f5426081670dda1ba40af86bb0786001404b4239847242d411e90808473090411c907c85370a6c37282b31a293c560ed8e5c9daf48c4986476da3d20842006c269081a0e542bd8ed70eda4954940800c9e2303c478842b5856a08122c6c58b0b193c4e84490ae9e2309e49144efb89ca120a6b7c0db1add3be61cb807484df021413792369cbb1d6c72e407581b601d276bc0dd0bfa10da766c5b30bd604ca73ac1db054d39be15382a91c8f01540974c6786022aba601cc9b0602319a5f7cc0306060c045f74bf997f22d1c1828b5897ff2ffc1828c509c0b39d47fd4bed97da40141eb8f8297db0f6c1e88f8096a301641bd4a0d85f23b5a4c9c2ef036a0ba24c8c991132527c6180830317d925260758ce492870c0c5a8493d85f20bc4506491fa5ae2aaa48bc63b25e1244e17b82f913e123761cb838f1ec52356074807e910f1174804482b9056221a468c6350e39232626c8e04862b17a418a46c38d861bd40c148bf88aa045c23748bba2b2470c8a4482b9056239446e88d111761fb610c808f0112023404580931f5a3e541de815d11990c56275836b196d0bb605e80b30392070c27487ed022604ac1768315117e16a44a492b3123d22fe49e92b3122d0c5605e80b30386072427487ed0256303418a88c91d72227c08988bf05da18a448988dd11aa221c22a82f31bf10c5606080bf017a023c04480270bd2465418a8bbb0a65244e05e80b30392070c27487ed022604ac45f8eb905da227c1788629120719d447ec71b174522fe60688bf05d92326481891309a623f245fc8bf25662322484c5ed22fd21962f08e6e908705447f6432f8b360e6419742ed85da21ea187c649017e02cc044808d05aa0a74766866885db3b4c17686490b360b54421866885db0bb41878849817a02cc0e1430f9092214c05f80bd0166218460682a5061e212c17f829d1c8e35b2430c0bd0166072427487ec85db02f405f808d0116166c18b88430cd2191c17680bd0182145c05f831710a62124425886510c20bfc48448438182) (ReplayFast.packedGroup 6 0x14314800100b6114c0108151023221b403481d7056a1bfc03388030d2a0e1401a82d9018a019400f82dd04623cca033c2b50dfe1a6402d82b500ce1bfa034c381000e26f492b84a510da213c000862f000a00443e987d50ee61f7437087df0e3600cc09d80210232114c09a86350c52016c18f832305e209a40eb82050dfe1a64033c7cd0a8a200c34a40358a8a1f32010c63500420562019c9bd24ae129442f40218c521b7471f845304e219cc0eb8471040a0c9401c922d0d5635a2008d1cf22be18cc495400b89ae218a002c0c3016a0724061926d000e002c14f8001000a004401a81510a32031c03480210a5642b47f281951f4600cc06f83cf07aa0f1c854403580d201942958f2a8023001c4de84a52555001628c817d018e01a4032802121463c9c0a8852b1fc242940c58195034e41647d080fb0066001406f90a1079e0f1a005c06900e2002c206840f0a564292005c0692146105429590ac800f18bc427800b0c66473c3ef871b0fba1b843ed86a500d2019c03280071e16406c14f817d0002030c05a805b0022054c0e4926d0a5600d428c901d203e01d406d840d0d561ab435980df24ca1b241e784370b460e8c2ef809505163e142e481c52019002e1c0886c800f0e04436862f109e18cc8e787df0e361f7437087db0d4a0a7c0be8001018602d4033805b0022054c0ab8035000e0724936852b0a32411482380db081e01d406f86ab0d5a1acc1e792650d9210dc2d183a30bbe02541458f8d0b92071480840078c5e213c31991cf0fba1b840a98157006a1f7c38d829f02fa26f4000883f018602d40338065004200442bd88fb039249b41bf8519000e41441dc80db081a01d406f86ad0d660f3c93286c906f610dc71c83a3012a3e4a003c0c3016a18bc31991cf0fba1b840ab8153006a15f40e4852b24da1f4c3ea8629053e26f4000806700b60eac003904f2086414c20a8329001640941348d6901b21aac3a485c90f8e4054243818d03ae1f347c880f901021a4a003c0c3016a18bc4278633239e1f74370815702a600d42bd857d11f6072428c852b24da1f4c3be87db0d4a0004033801101b6103403a80df0d561ab435983cf0e921b3c36484370bbe0a2c3768e6d038a03d46b78115070e0cc400380ae822b019c02d904d0b92404a07ac0870106404a057c0350c5e213c8e787d50ee61f4c314829f02fa019c02d80af17fa1a4c17e81d5240219cc08f861908d646d2003c035000e03d408a8d6f0a062442376c0c700420f1a317c877137a12c492b43818002215443983810dda1fd443543818c5e213c1c087f70dda0b5470988448ddb22a443b43819156000445488a700ca1e9c3b9928910ce12c425589331246114c376890d087e0ee419f83810d9922ae45484a910ed22a631786511ed626ea453c8770b6a2152447d121213615ec88c488b8916415a412c0a30bda098a40cc5eb11252056181888e901f178c738462f937a18bc40788f51029203e31788a7104a18bc4de884f00d2019c944881905fa0b2c181880e9033219c25288190dba21f608982a88dbb457c3ea87df0ee61c6c8ed8e3e8c5f26f445380c3016a072431786dd094a24ca36ec8a711f618bc49180c3016a070c15481950226213c03480670dba04ec45b82cb1a260bf44ae887d0e0638fc339875e90fb1ff474746dd818602d40e48519137a0e340338065205e3c340a98f8924da1b7401990310ee6103471f84dd01bd18be43e862f0562030c05a81c30552062c42780c5062e0bac707813b2082230243ec0c3016a072425289bc8c5f030c05a81c9137a129406180b503860aa40ca8113039223ec4de884f00d2019c43e82cb2446344c15382fd0c5e473c3ea87df0ee61c6c18f8e7b0ce219cc44591e51c7e2492445c1e91232222c79781f9122921f66a788ad1156473c22987d50fbe1dcc38d8e3f08e2137419f88a9147a21f41d188b29c1f019c181902a91f726f447ac0c3016a23c625581c8914f491c4de8845109e229c2da80c501860c5c06385f9060643b2453c0c3016a229c25881c8914f03140618317109e000447d8069114e23c418187f511ea3aaa47dd137000223ea47ace0f11e944de91f8001114e23d42ce8eab80d2019c7554f738baa17fa6cbc4d51b2d3dae17e806900ce3ad416b4d4f8c6a18dc456447d85e60bd45024395872a3dcc6a79136872b11f41ca8f6a803b17a41b584eb003945561b08e2ea267043c96343d987b217fa408c5df226515562a581db0ae10efe0458810874b0e942aa83bf16690e965a183a515d10dd61bc83750bd24a0a7ccc081010e3e628a4c62b0c5a35c2825c0850102021c7d64f8b851a273275ed14f090506f661581bc992f115c64b4ead8672396a736cf8b1d5a3e3c1ed904a947b17b47984a3b9476291c51e84891d7936d618182f90ec536465a18a8d051a2b5211ac6530faa486473682350b9534de26c8d369a7736d427c8d9094c7149c222484390863d0a3abca63148a136c69d45c981061d5a1ecc3d907a217228a0d15922c6384a897c4e109ba28d27d5ce330621382604280811f55343668684db1c113c2626e834b1e123e02361c2f90d851d7e3af8e8ea25b44b46a185e717a544b62f285e3174144ae20f920ca247177c35b4cf989ee33e231cc63909ee1a2a87dc62b0bba365a75bc62b1d6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8445d680cd074e15942008e350b2e12d2225d12508950b065c28eb319020fe413682ed0b36408c15382c105720e9c19f836906ae0ba42d385eb190a434429582110172318a2d3c59b07f2408c1769125207e2434156852b00ce19e48f48451170236ac2364555842209d412e43a7970a166c1fc83a70771112e486903e874f2e1475983f904da1944176859b08960afc15c83a71d2603242d383610bd238bc31286210a920e0415282e90d2204448bf8176874f2e141fc826d0b360e9c5da444b970a0fe4136844b06c2169c73a821088972e141fc826d0ca2166c5da81db042202e4066844b0bd238bc2aa8c8d028612d2646c26d0a920bb41c04c819902168c59484d7160932068ee8b2c985f45345454bd79b96176c5eb4bb5a04615cc2a582110b4f02e4066844a87f3169c32883f88b4f16bc2d38b3a970b09b42cd8547176a30bc1b2857302d609b45c28bb5185e166c1b283b898eb0bcc53b4c2f84da2e145da8bc117fb194425a4bc18a8e1934176859b243a082c49184012112243a491c9230ae524461e58910976b19445da84b886e3151c32682ed0b3615c495e867906e247844924bb584da151c328859b0976221c33c856f195a0dac1e58be29767151c3268571257a19e42f4892f05592e2e2a3837112492e2610685f6970b166c1368b890ca22e148eb844b118a10d25c4c41b08692e162a3859b088a38bc1b584ba97032abc1798a7c96e722b470c4b6b820e0baa5b1c8ad090522ce2cd8cad05da15bc31286210c3a22ca5acc2ed0b3610042be856e8edf11dc31341b5836a1dba51ccfb7009a15da2aac61d0aa928de1c0854908b528d62a588ac8aab0b441678555175928ce0a482ce9427470440249fd85ee0be44fe49ef85f2454a4ded1c10b2d11662f18458921b27bc48682f505f62d624cbc02d003207fa4aec4e11a35250e22e849c8da31b44165493d89a21374577493389a62922495c2f9142524961bf8e58924705ac1dc430d86160c34067491985ee2d8a1c3c019070d245608582ea92270aec97a81489223006c15c8072915b04b4456429f853e0baa486c2f913dd23ee31884cf09ee46da459c3ed090509b6459865104da12941d2426d8ca222cc13685a9074a2cb42508b090c6209b42d48d4b11eb13dc59148c18bae2cfa459c26d0b5219441d288b3118212ac58448c184da16a45698b1722be410455e8c81164522de280926e916709b42d48b1704da16a4596915f0fba1c54454cdbf164509b632883a504da129445448ad824a00ba455c4531e7922a65888651074a09b4566915f115212ac58148a9a0822adc6408b1c914f229c175426d84da2c9a453c10b05a521de1058c8684db2c7427b826c90e7177c464486d820a0b42435c2f90271202e1d2880a90cf1aac804469988c61a62431c7d322c21f5490c885f9e5233fa3d8c107025d16263d88589146d070e0e1912f19a1202e4058ae110b71f5c3e991610faa4864318885b05d20bf4344485b842e33fc57242e385ea0c1466284f702ba0b8c3fb485599de13dc2808cf0909f04ec6af413789ee04da390c13b0a021c82405c80b15d1211610c8cfe90170e94549880b155520fe348917e90170c1431b8b8a81f303e44058a34901f0c441d285c305ae43aa08ac1151712341a405c4df09aa338a403c94317ea250c1828c46900738f416947f58c563b123f1c4db0ca91f363c284c88f8f117434c47b189aa138466a47ab9d02202a2c4c4d314650db6088836d005d16162c284e109b6335a2c2ca3909b228ca1ebc483055a118422f81f703e200ba0ebc93d03ae311a1eac6c70c5d07562c48585170906b60d6814c818b03140ea8cd887a30f5c3d583d507a23efa3d5d0f107b63f02019c0331eda0f441ed8eec87af3f0c88083d721e51d46618819a8e3f120c22e84b885ff0bfc38f90868e9306bc773472784ba1f8413046ff82161d42376c1470ea11b7614b90c48d9f406415646c982ea3f7c7dd82ac8003000475e43bf80020efa0dec00103790fb600083ec8d6700047f646ad8002403a355c0011cf1086e000821a8d33000465346958002402a349c001191918be0008e5c8c3300046c745c980023c4211ec001047915f60008df081df00040774545800230ba295c0011701140e0008bc0890f00045d9446b8002265a22dc00117690dbe000836e886f00046ff4401800245e21c3c00108010e1600087b0870300048c040cf8002033a017c001005d0dfe000914e85bb00048ad42b585f20c9203bc07715c90a7e08582ce8517175c2ee8d1084e318d463a42499226287417d8b6a840b420400741d785e20bd450e41d58bc6175c66e41c389be137451941a783d24a120abc2bb1b8904d600080cb1bc9047e26e834b101e183c3088fcb01fd046679a87aa822b17942eb8b8c81f3134479f40f582ba22fc3938dce81b717b4051826081b31a942ee8d2b0c01031e79a8f9c818b177c2f18d068187013c02882ac816b33b41248d08815f2b9c03ac28d14f101c68ef852480d306ac0c581c280cf00040938b7280cb03b43f1405b8416116a01ac105029100ce7ae8ee88043114c6fc401f8bc633d2008c63d060a119a003c5e9213d001608b8f088003201c4de92570956216c0038033026a04ec31786350702213c4de9257094a00443ef871b0fba1b843ea87730fa6) (ReplayFast.packedGroup 6 0x4a4c5e0caf909ba2c224ddc9bb058128d664092929377309431b875707f20074176859b0ca20dc494984dd15f20d8471790230a923342405c10f07020b7601682dc8eaf34444dd83f906ca28d40fa81fd05da0dfc2558757003a12845eb837125251d5e26687570bd2202a4ddcd1106e20fe431889bb0b4e475c5e09292937718c468883711376370c16049bb9a220dc41fc91d7178240fa1b8c3f90b36344c1b889bb03f2408a689d1d71c924492688c9e71a22344c68cc4ab07f1344e612863707f22cb426d915925261f744608715094234ec8f34d118c62279c58484df2526230459a4d09892a29f2683c6290d3a4b048af92930c6e2a62678c1fd1a31318e1d18ac49267122449984e109aa345a51dc4d515dd24ce3398489126628ea5e0cc63178133be4f084e115e533b62ea8d7e984b00745524c238c6a18dc6114bd78c6a18dc6124bc19a3a13845274b7985d2264c18b4a4b82e200ba067c2eb05d205bc6bc80ce94830b5c915495d94822572494cd8109ee24a24aec95d149527f64fe8bc11451202e405848294572f5c4e982f7139927fe5bc89ff05ee28aa5bcc2f905f62de2671c9cf05f629ca628c2f318a1337603382ac97c3019c1544b47968e0bdc1788b44968f2f841798b4695e334dc57884db13ad290626f84dd1481336615382a91f76391a66bd2e105b9317e89a8a60809312240244af58c964872213caf709c227921fcc42707f1278e7278c5e9167278c2708af490cf2a1c57a8aa1159e179c739480b824a22ca2c4cb3915422a1c55c88bb159d0df61a2837c884f0074328859b084e1624724880a8b13109c433801d0ca20bb4405858909da04ac6f08c1319a132460fa837e8b13166c4338427003a194440587d10b12109c1248c910c6e2e349494c91884e3242217c5ed0f9d109e21385af10ce00742cd842f093e1f445528b3f15f2260c58b84c31645291661a8a4509a6296a61ac4e109aa34ca5e5c4e1207d1f462a387d0884f166c2178e49179601142cd842f10ce151c3e885af0c522cb457c8a8b0e8e109a5e5c5af0b3610bc43385470fa2449400e8aa5165a2be45458abd09b241fa217c5af0b5a2cd2197c32f085e3d6c1cd8f6697072e0c7a4839921f12f0617d8b7690cf166c5e58e4910ce2b6443385af1611219e5e58547186a2f044338ac1171a007466b8a7915262b5c26e8e7299af194400e82ed0b362e14668c2d708d5219e5e086511796151c176859b257a4a0c33c85e925860ab47bc8867096d2f0600e8c35171a29e454989d50c6e2f0261acbcb003a166c2d78c3515a62a2c5528e73197b13445914ca79ef21faa62ccc5905e20bdc5b34c5996fa0bcc62c4c7989be134452d4c358ba6452c9414b8f808a36e465e8c35179a22ec63c4b8d971a34442ed8b8e992300745494b8d8baa17845c64c6389be13745224bd785f60be453b4bd585e6086471486151d412f2e32883a49177086445d4bc185f6370a2c8c21b0b212ed60fc8576976715943b74b8586b638ba5aac26104ba038c05345559d66155251cc805025d26ee21e85a3185d2556017857d1855244617b82f114e910f621e8bd686e30dc42d18d7d167d0dc61b88dcb0bb2351a3e8c36b1c5d15be64885e716f910f62ea85e117a90f364e585db131d0dc62ea85df1a89007600e83cd06e212ac1fc437184da0f34176843d0cf24ae422f846107020dc221ec26d0a8e1934176859b1a1e32b42b78a390b2a0dac105891117150f361e6843d0fa2168c58f907516251f4658b90751645169e4f385a313c510f61e683f9094a00721e6c3cd04da007432886790fa2169c95c864d0b3603a44aa856d041a151c21a8923087a17da4aac59b257a0ab43ad91968fa3166c2a382ed17661b4622d84b6879b09b400e83cd0b4e1b4457e907515fd1b46136801d079a166c2d391d70a8e15bc19f8dab034a2c346918aee879b09b42cd928305da151c2b7833f1c9228e41e6845b0fa216bc56c8add0da22b6a3e8cb2316122c5c368c4d11a410f363358bcb079a1b442d78a7915ca086455546d1a4922a2a2d3c64d0b362f0421a921d087a4cb2160cb050b462c22074c64d2439012657584e113b100765c283f904da01241b2801d14690126024801d82d60072024cb85003a0fe4136804906d208948c880e90b360fe48118c8113760b04225c5eb12a90b0617e8c630b4d0126136859b170a0fe48118c81003a0bb42b985770c4a18742a4854b0bd60ab40338049025e041c74d844a803b2e141fc826d0c520bb42cd82c106ca28d40fc81f503fa0dfc25086310da20a948e7801d000238843ea91250d021334360856f08961d1c30e8e9b0b46056c5948b5516251b4615482c1170a0fe425087d1176a1b42646cc8d15a51f4613682c1170a0fe41b28a3503ea267c3e88210946b0bb42cd8573055a0e9e2a48a3485830e9c1608b850ca212d41fc826d176a07f40fa82ed0c9e0b4c0a18a370cf22d62646c5a3159d0e9e1d38bb585fa26ea1d3c26d170a0fe41d383690582166c8118c81176a318c2d389ba98c70ab417580450f612ed62cd85eb190a38ec70c8b590c3a041416945a7a24a1a6c81f82f705e62aa21d3c26d170a0fe4160859b2046320417685730aee0ab4312861d0a92152c2f5806708963a6c4dd82fd10050b065c283f904da194417682c103b6)) (q (ReplayFast.packedGroup 6 0xab231bc2ef13263f7a2c4cb85070210da247c5e90266388a20acc5116e91006200899886b707e41b28c8481bf037c55180df1302037c20a848f1402206c1ad448f81be105424781550c6e194c3ef871b1b522792247c41501be194416b848f18ae16249158cc08b13055431b86530faa28b43148ccb0bba365c659448f81be055431b86530faa10545168773091e327c45f8cb2891f037c0aa86370ca61f5420a865105ae0a9c0fc8cc103ee07a4154866b0f4e332c3628cc714521c4c6e38b65206612ac2e144158ca20b5c4cf863701be0aa40898b0723ca2c821b8cb330bba2cfa1adcad101bf0d6c06f815506e2037c5484371954a29cc146906686b7194416b922b02aa0dc41ad80df0ca20b5c20a8b7b1752273c26a8a9a882b19c417c87ab140d0dc606f865105ae05543eb87d50f4e0a9c0f481f9250a30021adc65105ae48ac0aa80df0fae1f5490c87a70ca20b5c54f85d70a821fbc67e81e9067e0ab44ac85cf02262a5c7848a9481bf45041ad80df02aa0dc431b8653258218a44e98a7720fa1354564435b95a60dc40aa86370ca61f7c38d915d151504a62a3888681bf45044b7914102aa04a4666835b06e218dc3298ad316ce14643ed86a50dd6194416b885308d600ac00c80df094a01ec0398699158217045678f4d0a8647d47b940df958a18dc32987d30efa1f6c35287d52432194416b814b158e04ec22984b7091e40cc249838d075616cc1d883b7082a40b456790311e1a150c01c83d901bd0dc63288a4102510d6e6668c75025233b402283710c6e194416b89111d823d84605846b06b62ff425d85490ca2341c2c48945077616e21b8c371117531d6666812902aa18dc676804516ce31d2683c5b30b4e07d43e04c7595962b1453b8aa905e631d2676c65114813346412806501b53336328855c995b04644b94129a28204a2650c6510f8132761308e9504c504a60aa86370ca61f543d38651159a4a140f487c0824704a4091857c835f05c40d78faa9137226c13d82e8971f1b4c28182b296fb136c5d44a6f822e29ba509ca13025d2d9e2ed85d516f922ee022863702aa2e3c45d8c750bb633345b34b6f96de328464e8ffd18952d6e17882f716b532ae5b682f3189125264a483931e9914ae75c85eb0a55325e0f4833f0b9d14ae983852a826b032409a40d581aa0c5464b489f913e449406a8c97874e0022642d1990d761aca5b9ceb90bd632b46428b72890f188c24342ff85e20bfa102c4ef0409124631d84908d5b00943564437970a10da370cee10dc12bd62d98af480b7153c02d4b858a922e1264ac0831f313246314914886b3117c1ac40798cf2098c03c8260991b178c7fd4c818c0e3dba63ac4d70ca9317e2ea8d94890f1894243423b8bb208ea61ec3971df11ab600b86ac987749fc6c146b39d721aca235c46b054d2dee61e85dd0baa30ea2e7c0db0b9e1e925b8d0f521fa0e3c882492b9b8e0aa229dc53b12562dea511cb7105f6288a5bdc53b18992d960aa844f997628b465584f9089d287e50f8b7b05e6315a50fc2f705e22d924f9c9f3143e0bec5b649f385ee0be44f94a0194022dec17d8a2c94030bdc17c8a00941f283c62482f5143d285e50b8c5705ea28b250bc2f905e2285a507c2f905e2283a629c3531e61309688b8f570726444260ec27f0b250dee02b837a97af1f5c06c87da946b189c3ad847b19bd22ee6508c1d1aee2ebc45d8c6a9453303415481250f8d28560f482a520ee157a4ddc8630fad107600d841d0939234614692d690cf0c045cd480b992e32523a5c4d509c234c238ed13518be138469c43f9a28a29fa136c9d905f629f20aac26d003a194416b922b02aa28ac00e865105ae09b41fc82ed0b36202c62c87c105521d2c983846b024215f438e8c8d05ee2a2a38ecb8506ae1c72405c651003a0fe40aa8a2b05ae09b433982ed0b36168c46887c105521d2c983846b024215f41ab8b8510ce1c76405871d067923464888c751551232634086790c4e201489948c1949e0be465047579dae0ba233fc4a516210b061608a1505f2314a261cf1b0c4d0dc60228c5885830bc417a8a2882ab007416081550b462a8400e83f902aa0b0426185a306e219fc25591d7152e2a5426e84a51a0d1c762a38d01124519fe26183f902aa168c1b882c1003a18a454e8aa123ae232454a44c3858205542d4801d153d0b0616081550b52450456642c18cfe0fe426184a106ca475c0aa85a306e20b0417686e115e20074683467f87f2130c8eb82c11ec20fe40aa85a306e23b422d3caf525a63c12261c1550b460fe41b882c1165218dc1768a3525260d9426d86e10b4d0dc62ea8b3923ae33b2160c37107f212ac0aa83f91da20b048eb84a5127a2bf44ba8b0715d6130c57f42c18b460b042688b1e82ab0fe400e815509422f5c38e875702aa13b41fc82ed025619fc285832b06be0f5a33fc67f165a4a4c2678b228e3b0bb43ab815507f20d94370c12b1bc238840fe8c908cff34640aa45f192be37644ad41558eae26ec5848c250c6e055459684d722b217c494985d306562304051867f08aa369a0aac3f902aa129458b45f1984a18dc285871d15f105564c18c2507f245643ee86e10faa1dcc328801d0b36114c09d88d1087e0b5c154811308e217c40aa48d18a16234457c49bb8c620fe44dd91d706e2) (q (ReplayFast.packedGroup 6 0x16002860f023133c6678867914720ab2578c4ab15e10b8e52b8c6f05c6309a4c6c12103e2019c3178ead0f490f361e685d51319346e7dd8b5586ce1d4402880b6942729dc2ed8ad08aa31d6c2a843719a360dc20f1c1e30afa02fc108480b811a0bb40448d34814f17ac80c80a716aa10ce13e82730865029e80c844b1426029c13e880a9adb17a42a388bd0ae9284e12e825b0bd6013c509429d811a022405980bf053934d611c8d6c8ae317a469a85709adf08940b1825e86f71d6c1bd4d6b930610ac4b94d4f85f23dc269ac8210b811b2636490948b8b425411585c48d9308ac3644d2184da48045624551a34215421b3d005258d0d56770812b07ae0d9c1aa8d1d8d8a00ba5c8cb911a3a179c5d74b918bc2177c5c8478394fa2bac3c18b0896a32d445664c9b9bc22ecc370465785e2195a5a8cac31596047c562437b86f62d441564c7986b617045b94c6b885a01c2523cc6b14ba134c5234c6b89c2135469a4c5b8b663922625c5e10bba2a120aec15d08ae08ea284c4550a112ffe2f18d1c97330a9c0f88b668f070bcc3c1495992b2135426f8afe96e335ac1a58d3c8f8f04b43e345578b56155a50cca1914620bd462d48018436349232cc5e10cb10e565cc8d2107290dbe1b791948ecb1d942eb8800880b3c8c2024a6b94d6136c6db4949a1fa43d44a48b7097570a247834ba5816601f2528c62d1935245e76e891725a902d652880b48ecf18ac3b34b6f9a9e3532536d0191af1286e75c857c94330be41788a1a8787367402783c3014a0ff405d8de893f30d74456421d8eb608724e1c04f025d08064e182ea827f367c100813e93db00745d4494d8fa6458450c87db0d4a219c4f645b99ee625342dc49ed93da35744fc4a1996ba137c50c879f14d92d768208c6a94172dbc64f49f59aba27d45ae49f99896137c50549f58f3e2eaa4f6c9ed09be2d7236acc790da9263e4c784df09aa2e924c7c9f509a227e24c5c98b131d27c64f88bfe9ad335bc6b48b7e83cb18dc0f28d79a12a08ac7ef4d699ade35e24c9c35f1b4108ae064822b1325352e09c87349a8f0bc436086750e6a1c647524147828e38cc0dc82ea8cb30bdc32c4c4989ba3ef260ec79518392fb605183531479091e6ed8b7881271384049824680672fb401981511cd9309624089ce97ef3d5c888839d22392f4e6a58bdf0bba2f4a5b4cd6916d10e4661283911ea20e648864391873e0e447a9498b9a8e17744c54be597ca0c141818c4897cb2f941808bf6940717742f28a029afb0e7c1d0910e816f1d4405480b7062535a617982f718b532ae0668ee296d32da41788b7e989b448488c83991eb124a67478928867b153419e858e97f735a46b88dc896b72d6c655493f97f60c1449f8c4c9af30be45024d718bba178c6a64d439d960972528cd791a8635c2527ca4f1aca135452848ed91da0c041818be69a870d141a48d429af30d1c1a48d1e935f18ac31689ae9adf0bec17b8a309ad3177c2ee8d429abf024c7794d4f869635ea4c7cd47131d352e2f085e51b91351e2f085e51391351615381f117c1210e421902a996719ec33c801b1c6a32ca665c5c3199511f623e8f5f143534ee2b585be970744fc5c18f7a9a73192c10d85989a6f11749354d2b890233ca599cb331681348e02c8c2899970e94196417782ee0442551caa319960e4c1ce91149547443c7a88397221928465518b428d33284434c802e9a430e741cb90ce97db2fb47028ff8940f0e745034d1b8bae175459a4d1980560de248ac9151301344e2b98d11855a152c2a480669a1f13e456f4d0789da13bc1b94b6596ca2612676c15515d1335e4f386291646365c55e4cd388be22b41564721860a0a843904ccb9ea60e3c7aa4cc78a6e0cba660c449065d270e08582ca937326e428089c2922b25ec4b9898324be25e219ec61f067923e688290f507b63f12477ccd50a02334a0abc157122923ae4ea811715b122f602b8a389113015c1bc482d849e0bba3f6c8f911d622f4444882d0fda23ba4c6c9cb0bc226324dfc9b50a0226fa614cc2906f132ce20383c8992f00ac00c812e8987044c2614c81888a44c42c44c758c320ccc0fa8378872b3cdc1c78f38865f0cbc1ca4c5780ae01641574c518c4a187c66b4c1389020ab25c1c3972285106625f8419071e108a3a0c74117060e841cd8f4497073d341ce90f496f72e0c5bd4a29a16a28a493e8f489803122c87f4b7b9e9a44141cb90fc96eb15342a78b67915a0aa25b2caa702762c62599cafb077a2c92551c5a516791b8e3bd86e302a5293e26f84d114b928a6927838f1e8922ee15382a900aa4632340c3650b6633c468792bd0d020a9445d40f585ea03d22bdd0ff213215ec8854a07872641e24e7c0571d9e00ac0974741a20a3d241cf90f28db345940ac45578c5a1ac436c83490aae185471446d59ac6135452740e58daa194a000c009062a0dac27585e91826367402880011d92029405d80e50ed61d024acc9dd09a22762499c9df09aa2c6a2a2c82522f61b4c15981dd011a016419986190a8a3a4248ccc810ca922ee0fa8000910f02340448ebe90ff023404482608e27137c38948538a8239f464b92848b4f16cc2d34415882a0bc448c481b8cde24ca0d7c545035e00ba405c0b908651eae023887f04c51c4e2688a24897b12f440546c583e2) (ReplayFast.packedGroup 6 0x1e646ae45578bba155a31fc63f09f24b523e3c96509aa25e23e2cac525622b223c1c46521911db646285908d6703ac20346a784520ba2343c023017a3b4c51946438c9a39bc45d81091e5a0b3c2c3923b0c4d0d8e0508363147918768f982d0850b3b4c2c382848b9304845c7456784162eda220c4ef013e207a04dc441013514ee76d8312889f4c3c2e4935b056510f61dd8f3a884f4ac459143c19266136c84542c186920692002c03d000a2bcc0c4c3c1007a00140c48673058218c40aa8653084e0be4529895114b1109e0aa86310ca632a44a88cb0878300f40028cef084e001401e8cef007a00140c483c118464a4a213c01d07822ea20c4c4270312113c01e8005087a0554156919917520b0417c866b181a29a43eb87c70faa1f4c3e28a66889f001401e895d031205542138ba905f227820c4c155084e001401e86710ba619bc2ec8d3f14d21f5c15687d50fbe044c378871b056a2eac0c4443d893e297a213c03d159a0016002842701be0074507843d05f21f5c318861c887b18c434387d6800b037c213801d0fae001421e82f90c62218c4f2400581be00742b38005089e1aa421e40058c8612ac002443d884e037c2b38671003a14ec67086350faa1f6c90c86a5142e150473e83d9145d001621380df055a044c338801d0fae00143ea87db0a8210f43d392190d4a33f41ec88c08acf159c308c49f038d159e213861105f2037c00e85670d4e1aa631889ba8d4f031c52646118c861284308842701be00743eb87d50fb63cd43528c991f662302308c4a50c8510f61a5843d0c2239f2002cc9f145a00144d24567818e159a321c0df003a2b4432183471581176e1a58472884f0f0406f8427003a176c5d4468790c6323a30ec8631485176e51d89d6884f037c30e85e3003a1f5c3ea87db24321a9421385db0a820f64522461d8bc627b22edc643084d16862708db28ae30e4c2d0448f8372123a2aac5b11d99079e2a781e68a5707e4295451b83f2321227fc62d17a908d62ed823489e31344608436d86b20db20eac64d03a9130e17c8d0c892b13543e6448f92263712238c63b212d10f626e8c8c886f25446ab443382420ab21e0c03d0a150cde1a5855e8287050c3b641e38bc2177c5b641cd8bce34ca0c0c0cd23d505ce10582d2824718940918e20814f08bc0c08f1280f72efc00d40798a3617fa027c93f100e0e0c5f7403d807a037c1538049260e3ae468889991a2a14ac6f08cd1009e16cc32692c30fd6140c00d82fd0572459a027c03d00920a9c75c8d1113321a1c295404980f200f402489990a9617ac2a385550ca21874312922b02aa290402787d70fa6458403d82fd05761aa449484f3093901ee40182ea809f00f4024815500f6194415680790bd615dc0998a3d009e1acc5e18b6a80f700f40248651190a2664520862100f61a44278924a80f700f4024922b02aa19444cc854700f2152c2f585550aee04cc30e8bc305a612940ab40798ca200f40248c85133218742a3854b0c4217ac2aa82ad148201ec053807905a60414097804f089610cc130407b97d24b640b940498ca200f40aa82ad00ae01243358ca100f61ec45e182ea80f73ae463c89f908f642ba024c651007a0ab402b85eb0092188430e85471436152c63c8105020e037c2aa80a705a601e6913827d0f96088a024c651007a0ab471d80490b6601e406a847b01be449c5f192b880f30ab452086cf19e619346b680791c56006c13e80b10445012601e8e3b0ca20eac2e0403d807a01240aa82ad17360bf40c582ea807b01246f0815503c6151c06f864d055a00f42ba85d30cf217a43eb87d50ee601ec21b84c280f72c245628e6b14f900f619f804901be0ab4090811303c60a5c9838de102aa154c03d8451257219e486c926917c60f4c1e08bbf02ce140c1e783af039a00f203dc6a7170201ea0f1c65103c601246f08155055a044c19b84ef0bd215c465b8d10866f0cdc21b91250fae1f6c35287d524321dcc23a846f1752185450f8b5b07b2316221bcbdd09ba219c56143378fae1f4c8b087db0d4a1f5490c8a0b13ea2d720f1c33706c20cfc02482ad022637840aa87d70faa1dcc3e9916103c6129421e4337852e012415681210ca2170421b80491bc219442e080df055a0554934832d19be0cdc61584b6887b18c421e847508e213742298aec887b2b14633868883c73d8423a8b050f062aba03dc6a7158a29f46338b09092a13fa024c43d0a8e037c326807b009233c486c404981be10f403d80490cd64ae436785c4809301ec0aa865103c6123c02441e3867e01ec0aa81e30fae1f543b982ad0226256423a47ed9d6644f221ec07b087a29b4156469b930225a44bf89831ffa25b2024c90d00921a6c5d4443d80f6055421e4437901610da21ec90d0c521f5c3ea87d322c210f4360894d158a04e44e9443d985e284c21e879f0baa2aea0f1cac518ce348203dc0df182601ec32685470aea19e4692407b81aa055444f807b0fae1f543e9921922c2078c5d489ff24ba28020f1c8b324ba109a03dcc130ca2037c03d889f01aa05544868af1175101ee156812d024a035403d8d350a92152c2be81e3234a02cc6068ed310561fb4425849f088e0c04551469b921a284c900869b0bce2ab41808ac283c718742be81e3017a3b4c8f84d358b8215ca08cca350559)))) (q (q (ReplayFast.packedGroup 6 0x15042eb89e30b95153616a80008a97207c15444d782aa1fba259c5d502aa481224cc0010cd111fe4f08acc82e7187c0b940af815e0c92009c01317490e4656a8301157d0a0e141858d1be50b761348ff084af16c471d41b9837200d2124c66b181a1a4a116c045045908ae00e8db28443175c3158eb71c8a1ac419f81e90df2173a0efc62d0931075e229894c838713e426b922e82db0d9437040f98bd2208207ac311003502b6028879703fd013e3a9822111e617e2000c2d700021914027866b0c420c4400d86671a82165420f82831c961daa027c2d70002013c05685470b6203d415640ad809e0b5c0558001015a378433388610c8a03e402c857703fe040c0ef859481f3388431280f4815b013c16b80ab10c2000405687a901f2191444d85950a9e153431281af1efe08ac5a986850b2503e6259831105ae000432280ad1cee1ea47db804f015603d4312853702da070c54780f882db052c0b6814c8387189427486450386145c3c9900502b62a4c56086571555070e40383110491045612b829681f32fdc6be8f5507363d42055c2d70cce000405680f50a8e04d405540f58c8a314431340ab815a0b5c00086451cee000416b86450cce19940568c5109663edc07a889b0b264c3c5a982e90d0a094428b91bb0a66142c266832f19ce02aa07ac0f51f6e0e4207ac4b303ae339c07c880701ea14c46ee876281c729fc563828d162d031664e825d01c61f2a056c2ad009f0b5c00082a5009e199c32280ad0256031431382dd232d03163128695017e4822056c5950a961a52027c2a505ae15bc15282d7000219143338665015a013c8cc812d1001013e61292690d9e12cc02780c5022a14cc0e185170d920e420e1c6cf1ba63c3c2f7825b183a3f7c7194115a4d20cba062c32f018a14ca056c2a5015a4af2062c2970fca03c423f404f8966044c02785170229013e0e18ce7018a02aa000c0010eb219ac1888351009e108a000c2d70002161443082a50add161642480008adf199c2a5cebb10150e461888a8f072103d65fa899d188e31ec50e80f518fd09264b88a9315b60c6409d9036815727545498db51581000600082d7015609242a580590aee15bc614457783e2199432f890907a9152e055800104920b5c2a582ac835706ac0cd454b8256197c7314249815600042de82491f6e152c19781758a6e05d22a5c0ab000209240f4854a8ae74be45ed454b95c22b9c5498ac115c60c0c6cf447f819a3c52124c47f0eb23784124447f855a11fc6f0818b096633440df81cf1c66201c1888319222511fe1568971052e371c53c85bd15ce2a4c5608adb08fe0a3489d443b95821d7c57140ab80020b5c055854b00b210ec32f87be8877152c055805900020b5c2b981f106fe10ea2b9c2d700b215be0ff81df0cbe1dba2a5c0010156309415645178d1e45ba00ac0151a3110ee32f855084ef3c8c1e3411985d209dc5bc40ab8eb2000408c82d70cca02ac124c5bd198e12ca055cce7096609248b781c3015509264b888eb022908e64b284df12e90716315862d16050456124811513aa2b642b78ada82bb10ec23f8b3a823304d416b40ab8a1627545498ac115c60be44d6400180020b5c0ae86650cbe02ac64d92c3236618bc688811882eb1d4c716415d80020b5c33280ad0cbe04d425982ad03fa283c3f54135895a071a056c4811a56283c259400d845605d484a400185ae02b470c80010dc2199c332865f09661d6468980ab112613a40fe81f5035a0d9c2b188c9026a073c3138b551dea091c05c80cd0892145c197800d038a23bc78e400d932a26742cf8986800302b416b86670cca197c3ac800d065e000429b84b2800312b40008444801b38641248b8d02ba12cc29b8519039e386414b82ad042608e418888072242447c84d90cd001a446211cce19055a283c79281c303ea051c84a824702b6033411c8549078e282c4d38193135108e62e2862682bb073c25680010b0a143442a8916815b0b5c15280ad0cce344a056c2a524d20b5c33385770ae6388c2f5853d0a9602b40e782971426298c49281e5045e0c440ae839117f22fbc2d282389427073c056832f14f227545738d5f15ad283e2f4916c82bb2aac56b8adb15ca27540ae8adc838b07140194a0b80662b5a031cf8b13cd017602e80631e8d280600e8b9a82870aa402a81f50286116a4ffc4a90b7a19a24fac5b10cd12786542828d1669248e94d892293af260c4b4828d12dd26ee32482cd055204940a482a692bb08a40f3494d89ba3d2a032c26100ca098a499ceb3175a0ba20a1c6250c4215243278143005d24a64948e24835706ac5ed4929a3a24ac22b7c4df0041078e0f1856e924b2c5c59d8ae717e22c8a489c6490d1e19a20e5c43f0bd20d848b881ca8b73194c3ed86a50b7122ce2a18ea0913f30bc2f085d51511100e281840290db02642dd8d91052e212a433cad505f227a2425c1cf21c1116631584588d0f128c3248686859b212c15482cd03e20a9a396c72d1602134458d472d899e2c521a1c3430e5a317a425c82b103e0aac7dd8149976e47cc74982cf01920522415c2a70552049c0908103176d207e80c82cd859a2eb4401c86d176d0b3616782cd1e2e00d23d9c973069625d224bc4970f65165e01480150b2e249425947cd9e460f2a3ccc3010f31182630485da8f33) (ReplayFast.packedGroup 6 0x44a2084c0d105ae010432682a5181a189408483a502364784669410982121894606866b257a162451a411b8226055c08480d105ae010432682a524d200fc606866b1cc6047408d895d03d60c643e69129096e2ccc5cf8067000907ae2f688251386098a08dc11b1b2104767a0811d21a5055e56e8ae925662b6208ec39321ad046e23f8df70faa1dcc3e2811b051a1ba459184d11611046e54092b114f901d657380751581010606882d705620a9493487ed007e055c1d285c10236010459c86a91661010601f85c102ae0e9408d8371039e18cc32987d50fa648648b0908f0082497457240418c66194c3ed86eb21c23dec8588269006e04742b880408237073c436884b0466423c7bd90b105ba046c0f541578b82154c01e8b3d15d22d0c0e785a521c2423c7bd90b104d22d82078c0df16c9034615380d103ba03c412582171af2037c0fc8b2513d22cdc5a0886709aa268a078c24b054e03440ee8c0d01e222ec082820116cd03c615380d103ba015412a80f10902095479685c1054e015406881dd0cd6303469681bd049635e40fc83a51292055a12ac24b054e03440ee8055181a19ac499864d070e22b43218a390a8e162c1d2910a84970a9c06881dd181a04ac0908be11842080412540f1981a19ac0784201854e0774606866b04aa08045cf8a370c9e17041d2862f1292073c2bd8ae28403123c10042558cd624cc16282c9173e0a7a125c2a703ba0154606866b01e224cc5cf84b681e334b4076c1bd096d03467ec82ee807f303446a829725f21abc07682a9054e044c02a8255049607e40f882e905de04642e183a5061a041c03f8fc501a200bc882832701e23f7c0be899f06e643d447c8741016a00fc9598cd481e30aa41778107054e07c402a8b8f0c6d03b635792f9181a0b5c07680f087ab303433583d481e30c343ab407f8d5e4be407887e51dae401a023c04700fe013435942cd85f60b321fac5b11c910f6e16a8649009a01cc62b87be879b0c446e043c78b46481217ac5410ecd07463fb88dc80f301e4257898483130f3c0c44079894201e44db863503a2055432987dd0e2a0bd489c896685eb0bd42508079136e074425584ed02564a1c5d389c085eb128403c89b70c6a0bd44e483c71be90bd60b682f4878f1e9c17a807901be00744e58de325090bd603c899b03a2259c17a83c701be00744e38b7c878f01e44cd896705ea074426d84a1136e18d40aa865505b700f40fc83cc84cf0d7c27584ab0942378409581031f76067437f804317921d220e8c0790956271203cc4ab12f618c41e381550ca61f4c8b0807911ba0d9425089ab136a13ac2f491d70b7226ca03cc15509420f6c1fa8817136a18c432987d322c213ec3ed86a50faa48643d3928501fa33fc93990670d1201e45a48ec10862074416d84fd04cd101e85788ac87eb05548d743db8c62055432987d322c2128446e89b0878f10ac26c84a102aa3f7407e84f913690f162a48574859b13842f3869c84df13bc2f682cc849b13e491742198c5a3c020d1c219049a258207ec5d501f9068610c81a281cb18cc072858281cf139c713408f851a0bdc11982a7052e07a4744824480bb017457a83c501ce01cc0a1805d15ea21c42bd80c1017e017457a85fa80bb0f140738485071a076c1e385790b4e0ac402e83db01160234044808f05da3f147a690b7220643f483780d3071210443a79255234e481c81982c521d6068413743db878e151c1e281db0b4e039c039845a878f0f1407382131d2602fc0398142878b12a4811803d16822bec5a18b2524be129459743b59cb24822073c16b01ce1d5415643a99b5e13dc6dc43858af2073a13ec2e704f90d861f8844709ca0dca1a1c019078d0cc60978055054d0ca628c81c6807f0f6c01f403980720ca461e42e18c56177435b42cd8a82028c657842506850986320830322ed0936337867305c23b1c38c860f0ffe1a2203cc66f00f249ca0fdc66b107d07ce2f6883e834715043378673103a184c763416782ce09e42274167904a42348bd40b185aa464c039409d8512088a037c64905aa27fc16640618c4201840fc8e3a80c319ec33585eb03f601840f9856b049e09fc20383b500dd018633581fb0f521a5c35086210c36188c2f585f906c21eac1d4806104c602c49aa806e80c319ac3ca83c500c202341e78167013a0fd4126801b087212fc1e9840b01ba09a40378385084614b4198841303463b0a0fdc62103f61ea42f581f904c2395c11181670161090612087688f5307e4668476f8cd6394c8f642458bc22194728824487af13b409583d68d9305c4602882d0865148e7468e84826f18f4182813689eb13d453d4271964e2c4429188dd166e2c4413887f88a472c9c58884f90d922b8459a842d11ba1ff438a85228d9313e425788dd106e2c0a342c63b2355195e8848c01206917e62ba86790c4d17be8eb8e688b3f0c0c549417989f23bac46e40b7816e05e22c6c47706f103ae85e806e80fb19ac023807d017603ac8fb8cb28b0b128c0a78001133d160622b85010e7d15de32289f48adf3554814454383f200f20abc1cf15d216fc14d910b15b618ec3298a0104121f543ed92190dd615bc0ab83011581055e56d85431a0a318429f8157111616022a1cadb0a02150c2c0848b20ae055c62e456f85fa320c6818d0b0602)) (q (ReplayFast.packedGroup 6 0x25ec06380fd0016475c162897e81fb16bc21680fd13010b1640984f712f103b616a89ba80cb19f403240c795a600340638aa4801b03b45a18ad3058a2c5c25180ed16860b5400682a88287050c2a3845a859b05d4514400d82262c240068b2d12522c8a162c2c513ce2c8c0068b2d05f236fc3cd87a30e461c6c96f8d51063e056c7068abc858b003459680ed16860b540a782a916121cb40898e3f0ee61e6c45440ed95a6003459680c7154a055c3ee87151c4a2c8a006c00d01d90a7e0b590d885170cd42c6415d871a0572134c4dd0bb5098e2768354819f0bdc067426189a21f9a12bc54f10ed092e2a38256827f13446494131833e379a08ec5d507b1033e2f08dde815f016463a4049981a033a006c98300920034024864905aa0aa425384ad1226190c40f404995a6012408e8b09130602bc552813f1686129c58b863b08a6092c3b891610efa2c8c280868b09260bf418081311e3e328c7f18abc8497012408e8b0910fa109a09fc049023a2c2443e92b3164504764cf8049809203b65528ad3018f02bc4c14049818e012458482d5168632f400e8ad315160bdc44f8ba8818f0b545a1854305aa2d0c00e804916122cd407680c715f103b659a82d5168600743188df70faa1e9c90c8b3f06e2214a024c2d5093e2d0c58b915f0fa645845a1849f162e483c591400d9686279c0068b09022e37dc3ea811d06e221ac569400d9686279c006813f01be00740ab87dd0e2a012458b9139165a2b4c17c90d5157a12ac01f40499686003431889e706e2127c56989ef165900365a18df70a862a2c02481f503fa18a44f388750faa4b041668af901da00ac8a5800d19ad04fe59a80df003a055c3ea87a7055a07a49428b3e823b279c26f854302aa1d1c44f8918815f02bc08e8b2c815f02bc58b813f093e2c2209fcb23015e2c5c15884a716860b5c43e92b2823b23d4181863d1ffe19cc23340d9909e185c60f40af9646115c2808c1e811f19a403bc2d50962129c000400b81b201dc0058001094e036403b800b0002128c549863d1582167c047400b815e002c4cf8ad8801701dc549863d1582167c234800b011f2b7c396846709ee2b72005c0d900ea07a40058ae715c22b0403b859f1b3e2b8c3228a930c7a1a3c334859b1d5e2b9203bcae700ea07a40058ae1015e036442b8649029e0b548e68fb715b204fc0898127024201cc571869308a201dc415898d15ae13743048ae480ef036405791cd0226053c56c84a715be24a456e407595ce03641a7807515ae002c5708a9315822b9470987f7243201dc336407580ea29e400580af01b20d3c549863d1582167c57080db042e2074572407581b20d3c5498ac105ee2282005cac101b2023c1a78a9300162b8c08e8a7900ea060e17b8260823b0364057808f069e060c00086471526215c5738d110b0a2b64560811d0f5217ac4cc8ad709ba177c6a38aab0cd6329a0c1c2a7011f03640578585158204740fc8a790306023c2cd856915ce01d414b8e8b11261cb432c408f90ae07d4057818317c22b040fc8a7905ee03642c28ad9023a2e1456b84dd0bce19d438d8ae700ea023c48f418383f229e406c80af0b0a0b5400084a70e5a2b9c560811d0b3e219208ec0af01b218b42c28ad8815f047454980af069e036208ec0d903062b6408e84a315b504764ea811d1582343c35e41839582275408e8adf09b618b46da8ac106060ac44ea82f901b22b9c21d85dd00162b8208ec97101b204742568ad8823b275408b84df15820be406c84a715b645143bd871b0dee2e8c18f81831fee2aaa057c0af023a0a2c570411d83f22e32057c0d9015e2b6408e82d50946000208ecac113aa0be406c84a3095a2b6c56f91a90a1e18ec68784db1d464b52057cac113aa21ac39a82f901b236a40578a9303f204740e340d995d2036456b8ac115ca176412589d505f22f2a125c0d915ae2b942ec8ae902aa037c12581e902ae1f543d3928515c2150c03a920515cd092e06c8ae515d2055401e8ae10c6239f46f0831881b32ba406c8ced14f22b9c03a826881b32b0406c89d505f2098c56f8ae90a86092c57040d995d20a7c2f687a915c2037c00e81570fb62b9c06c8ae4853f29e4574807502aa2b9c134c5e12409098e28c8ae915be37dc3ee87151c4a2b7212ac5d710a5092e5748553074a2b9c2ee8ba904962b642688adc84972b04574849f15b6092c47e8aaa84972ba42a983a510b5002e2a385b104962f6471d8b8d0bd22b9c53c8ad704aa129c2518adf15b210ac0058ac084ab16c4322824b17b219f424c424b952618f40fc8ac100ea29e41818bd084833034525909484031be433141e581ba103c1204157803a1f5a08ec68f05aa12b448982a90c8601ba08dc6fb1b15042618281a281db0dac275837f16c503468138f4102a23faa020c03f055a170c0fa9305181a0aa416b866b0b824ae41bf856101d900fe08980d105ae0a94020864d007e166c2e1803d0212046c0ab8b4315aa2c9458592b10c5a13443bb87030d4a2d046e88811151a1ea457d411b8a8e19ac45e855514d90426068803f0b86010433582d708f24ae201fc0d105ae010432682a524d2044c01f8c0d0cd6042478190af2572189c456806711120e940f281570c6e089c08d81eb023a0ae45b5411d8b264a6c197411b8cd60c643e680051666) (q (ReplayFast.packedGroup 6 0x178c00e817b00060bec2d0400382f60fb44ef818903d2178c06f801d09b208ac48682f70c62055c0018615180e28920bdc18903d20fb406f801d0bc6102c4fd863102ae136408f80030caa1f74136853d121a1c54877817b0a3d102e06f801d0bc606240f484e1045624347b182f90c62055c08f80030fba09b429e871521de44e451143ed879e27f452f83ed16ee11fc1e78629064a1cd469f86c087db179c1e78a5f13fa40fa07ac66b01e90e9e30882998026128c2ae427f9cca00ba0eecc0d03ba00ba009c4a10026108c1d384a30c9e1174209855101ef0a6c2df8fb70659004e21181f701ee004c13f842e8027117407b8e5b0c9e108c8d083a70946127c1bb8299090604941f691a50166111c1f68013054a170c1f9429989da184213fc4a3093e1a4207bc423074e128c22e867b1f6e01cc13f80f7054a120a13fc42308ba19ec7db807304fe0a9415c8e35090509fe211845d0cf6128c1d3841d00563edc039802d0c4219e4335864f0b324bb413f82a504be127c24180530532102c4a1441d88ba10e407b849f086103de310864f017603dc039843b05720afc20e443b8b86165221cc67b08ba127c2418431017633945d844318c9e2eec3b5857f121e250c7db840a8847108c1564427865e002a211c4810827127c208c235038d102e039921700350e9e70c840b235a17ac0fc887f074d102e5f180610bd607e45df43f38e82002a1ecc4a5038d0b7e56a89e91a9e2cba046d2c102ad022e1768089011a022c16f915111050f5e24d8e14870f0da42d9854704ae1a621c1c76519921ea48ab41dd83ba3bf48d8425d84f6171c12e42699f021854134436b8ad639da1aac3f308890cd66b084d5149903f649d80fd1b4d0c367449182820f041c0c58330860b128c257854c85830bc462042398c56294211bc8dd0ffa1c5489c42359dc20f5a110c62b0ef108662db852a84130f4c0308296840713743c441e580f212e20d0c1f9069d03f62ea81550fae18c4259903f0fb61f8c5cd820904d6138435281e50bfd011e0eb8203130a08dc1a7896b046a086406381a10472011c4be85dd01fa18ac4b789810a82088433a8969008a1c644a5896c846f08d410c804712fa03f40f48e451301080e11a8203018d08d60d0897b099e25e210cc1a1018e011c4be85ab0b52002c4c28219095e1cb210cc0c7008e25f42d4898512de16ac00581a112f617740eb80fd0c561b043fb84a912ee43a410c896b029e25d20d0c0c7008e25f411a82c1018e08d44b78239008e25f40eb868f040a25b44c0826f060225a40d08236846b011c4be89810a8208e406385dd03ae26142d4863104de135c11a89688473031c4b9830d13020cd44bd8239095a03f4023897d0bba18ac34e873112ea1bf4182433581fa011c4be80c712e61364186833512ee128c4ba84a905b50cd607e804712fa25cc22c81d0847308e4186c04712fa031c2ee80fd0c5626142d487d7258233d44bc423989ba12b44ba41d7838e011c4be80c703ae08e44ba80fd0406261425882db8aae002a160c5ab0609080e023897d0bba03f42d48ba883af2594023897d0c5601e4005896f03ae16b43eb92c1018e17743e3907a83af261403c896f12ca011c4be80c70bba002c3158a0d095a25ea07ec0fd03ae01e44ba41d792de0b041018155130a03f40eb83548583080c0aa898501fa12c448a4203808e25f416089850c6232b410182c1130a17b4023897d018e2f5c4c042c181fa0d544b7846901fa19cc338804712fa075c3d98e1f0f360b04258897a858319cc46b41d7890a0bc44b6866b05ee25a417c8965008e202428b897b102a25ac324834f01da0b544c682a881fb03f4005804712fa16ac06340fd808e25f4005896f05f2259407e858512ea0d2433986711c3e1fdc0eb81e90abe1eb438182c1239a384c4b542c1808e25f41a48ed883af011c4be800b12de0be44b280fd0b0a25d41a48673055a044c4c08f6508aa25e207ec96f05e225b417c8965001619cc338804712fa26142d687d712f21f544a887a70ee625dc160897509da37844cf845d1429011e0eb804701fa25bc17c82f705e225944b4896d09d217ac295866b1c4e01020ebc04703ae26142a1820392d20bdc4b741d7896203f2023c047130a031c2a189d709662602023c1d712e617a407e84e70962011c005820312ee18ec34782db0b3616c44bf8383084603f427385e9018e45bc8dd896912de1e644b642db81fa12c434782db00ee15da16dc9770016031c4bf83830b4a073c89f41d781fa031c101897705b625d40eb83058962002a16dc4ad01f9080e07e849f12ea0b6c4b984dd018e080c4c2862d0a860c144eb800b02aa1e22182c4a501f90b6e4c08203130a055416d80c7175212cc11c87a913ad0b6e16d89848407129c07ec981066a0dac3d48969018e0c342f4830512ea18b439680fd008a25b417986b10df21a6c101833f09fd0dae063836b0baa26021b5c965018e0c144ba862d0e5a03f44bd896f141a0be40058f0106ab12a44bb433592f635ac182872d066a05e44bb433592e60c144ba80fd0952002c4bd8cf912f10c9e983857c861b177c2f089730f5225a2182c0fd060a128c4bb430592f60c144b284db018e03f4257800b12f610b40bc430581fa0b16257858481fb26144bd80fd1ad623ec4bc40fd930a) (ReplayFast.packedGroup 6 0x1244198083010e31b4265882f094620c2032c0490106021c032882910661b6c03a878b104e1be443c8049034220d46ec883880cb020c043806505f2236c36d878b0df2238c43c8087010a37642e888e101df0fd4437406589b6020c043808100ca236c3c286da80cb136c43c8083010e02146f686ef0dea471439d86db00ca068449d879112810196032831e81c3020c04288cf1c36239a034c08301020be42708184809321e4034804880eb0c0c04180870db61e1c6624065860622ba024c049008a01d416a807500ca020c04380811f820644836407580ca01240438081010a0c4403a80e11102228c18190b91f8e233c14690c704e64b92070c04900ca01d41888083010e02041809071031a3f1a03ac083010e221445c88df114a0bcc94e872b0e121b6c46d40658092020c0428065110a220470d87250e6a2e8a032c065010e020404280751172233c067870f22c21b5c39b88ca80eb0194041808505e60b9439287350e521be403a40a9810202144af80cf11c501d60438085063e239c2e688e280cb01d403280ef015203840c8c191239902a607780a901c103be18192f681c3229418088a28153020404282d51f4901d6189806580920194116822f019a3932032c065010a020c8344065810602146e6841f00ca105c832928b0bee417413c824b20b619842fe8c5480cb012420f8dcd0d4203840cc83ef068602a2024c08701de020403a8fd3009201d40778c95036601940d88647093a119461841b180ea020404380ef009232540da8fc703663e3c0328fd10456122c7e740ef809206c420f80ef038106c6032804900ea06c40e08dcd03da020404281b51f4e07bc8c3917a83df02140408dcd03663e1c7d88e0303de3824245822a83db032429d41c180ea09420d8c04926aa03be1898075010602047cd4065836201d40f685130102021c2108fd2809301d40e082050106020404280491f2a430c7cd40498382424c03a8081010a012417386651f490126353806501720334024406582e201d40e09093098203bc5c7844100c903be07782058982021c04080851f723eb4113929b1fa507060e0820484a302040428fb4840b1d4c03a8081010e02147d6934b1fa507063358f9f07960ce45108fe3040a09440e0424b91ce0c04467422b91b20c044614075831a092c0518083010e021403a8935129e0a1c2e6850104a61eea03ac087045601d2125c083010e254c4a382af0db61e2c38486f90ffa0bac17782fd049e17c431c824b10dd0abe0418087010a239c467894721be386a115c083010e02041f0822b0ec22f144a04287810624144a78953098e24d2129c709124e31b42518b0084a31364129825111cd094e043808107c208ac3b091c50ced09460418947116a33ac49841ef8366191c24e8277019607ba102c087010a237c4a789530b9a1be43fd8e13116219243e641c1810e242c03ac9070f6a2402034c083010e021434784e9040a0a1c44980690f2e094c03a9063032212c4253854d055d01d6143889304a61a3c484881901060214893818d20c20214041905f0962020c04283e920ca0e3c03a40698d1e0a1c484881900d2412c7048081010a449c6808fa91f5e0e3c25880758be623a2034c2870d1e242440c8087010201a425884ad06e60c647e64069850e224c1288069095a13a40e0819b0d1e0a1c4848819010602042588ce50a6e0dcc7728075140e3e5a034c28711260944347890907921f3405d865f00d20aba189ce531d220c4a143c0870102021433586a10662380c1438e0a86634a9435042058102021410286a1254e4a94701420589620814253854d05510816258837d0256049c449868f010e0204042838b06e60de41f583fb06623eb41028fd4871715b4253854d054d0df609581131126174c258838b0016210442c885d10a20bdc26e837c87270e4c005438b89621d644498083010e129c2a6818b07160fbc836438b810602047cb8ee50a6e281c0054331810e0204042889911c2256c4ab80cf1c221732143ce910edd099e34b86a08457021c040808507c2381c2e641898d2616ea011c02300562e647dd417b87ae125c30e406f82f62cf41a791cd00aa192416a8c0d0cd6062411581f112660b44082802f0c5e3c8c133806f0cfa0a1c34787a501da0e2c1778d6f0322097c03f833087171e94127852f02d60cc651483d10952336a143c17b167a062411582670c920d3c0f891cd05aa24cc16881050661099e00980ec845706240bd8b3d069e473402a81ff050e46c477f8fdf0c920b54132882a831305ec59e834f239a192416a8c0d0cd607d40a18933100505ee0c48a87159e055c3ef871b05ee05ec17e822b063905ee567817b007a07a40ab87d50e220ba410b8743001908ae146800c8313150c0bdcb311672055c3188862813f0bc4557406383121794119865100c605ec115801d02ae1f543d3838b09da154c09582ad03d23eec3a8855f013e0cfc133871e871706240bd84ed00c608cc2a982fb8256346c156422b82f633340c4417b80c605ec4e9817b20822742031c17b1322037c0ab87df0e36274c11980630715062606f817b03120bdc4e9865101be062417b869105e600742a98b5121262aa20c4c01d0e5a17945d4417b81be179417d801d1752136c56581570fbe1c6c1d180c6800706240f483ed01be))))) (q (q (q (ReplayFast.packedGroup 6 0x35c0908de100ae19342cd82d501821d6c73192b9007a010443d8b6900ce05cc17e8d91018e2b548ab8d668183188c94c80c11d69035e02b864d05aa013406b89cf19e604bc01e8547100a364410440d780ae1934092847b01820b4c76992990d250306326820b0b0e140c5f18626817f00ec02680bf0c9a0304196875b055a015c240837481931d6c72482ad1cc6412445685ed10fd030605f803b01720bb40608e49055a309415680571c92095c3268de108661a543df8503190e3aa400d40c1803a02fc326803b01720b5402680af074a0a5c6c892830a8e0f4c2f48a34817f00ec609803b01720b5402686ad096e193c0c8832d01920b4c10880bf018103263568ed301830ab416a84b70c9e12ec02b86ab093a14a47318a0f125d02be01d82ac80a7208c108403b81720b5401d864d00a60a6c69d804d02ea073c5c1405380a600ec32681ce80a715b405c82d50076193469d864f0c36013425c853303222e0a01dc0b905aa013401d8d3b00a6159406482b9015e014c0648ed3009a02e401d82d51a76030424384b68193013405c803b05aa34ec02980c10aca0b4c74980bf019a38d436840c183ea159402c835d01820b4c74980bf019a0dfc6e040c183ea3b4c15c837f015f03ac3134053807602e416a80f700b2014c02fc28b0f25014e07b8e7700b21d6c06483768077016405c82d5009a02bc01d8ccb0f7d00ee05780b9054a0b54026805f004a05dc119801303e202a4060861900a60ccc3638111079e17b41f3869f0972050c75a821f07662eec1a883af097e4b9c204841f02d24c9406b803a828717b413e81432426097a0bbc05905aa07fc2e18256818302e4057802500b20a9402681f101820f54363862f0436006c15c9227030208f42cc40c181520db406082b9028619ac31081b50b31050e16a80c98026063425c40c185aa004c25c85ed1d6a006c10683b5050614cc2c383a51705009602c80251bd607fc2f68886815f02e42b2856b190e163c15c80af0fa244ac00d8bb2815f15942b58c87041a163c05780c10bed02be05c85650ad6321c15c858f03ea032431780af0035032605c85650ad6321c15c802b0192006c20f8bba8193159405c82d50da102e602680730172193479682cf04163b4c1538e870286032400a836b0aca244c2cb41438416193402680731d0e032400a8143096d03265c58022817301340e082cf1e3e385416586491d660ba415380591a763a4c0ed8b7b017e02e406480cd0366040c0d8802b17c207b40bb41c1838207bc2e041c1838207be32482d123e60d3a0e0c2a7038200fc15441c1a3e60b44327804d16f63b4c9138181036607040fa81b100562f843c041ed890212da0e0cd23133e1e020d9c04d16f601cc9158f1506c21a0c29a84b8836316242244191803a28420c6c5ed043d061634c854703fd04a6109825c823f17d4153407b8bd6018403d40ef8c5618b460d40e195de0d2c57f40cf9d2e2a02054c6bb06fd02360238aa116262ca409d884f09f2185c60c408788ee12da041c1710f0502060b680758956071a034c62d0f71019629c81c6809301a40418065120e01243ea872f010201d448d404981de0122040c72f011a01a40418065120e178c0438081095623dc1a383df0852257a046c0690106019448385e3009221440aa80870102018c4a7889d023e136448d87d70faa1bc43978ded07c620e4042c33f04690196034804900ca037a041c0690092037c032895f0092214406f86510106020404281570faa1bc43888725019e386c44e88cb0bda02344a786911bda3ddc41c408d8092037c04181570faa1c8c0c640698092037c034895702ae1f5438880a90a862272034c04901be01a404687b680d3012406f80690092037c0c2886f0106021c4ad81570faa1c9439180e10cd6251c63684cb123a04a44984185810e02142e841018baa1b02077d1cf0c62012203ac0870102178c70e40698092021c04287a102ad01960ab8dd71bb10126428807500ca01a440682f910f2020c0408049112e12b4253888d1122137c08b845308de1bcc0c2404980920ca2034c07505f221e4041808100d237b40c2886909be03ba034c6f50e7601a44238da900e901a603a82f900ca21e402480830102021432480c7051a033c14b83070e720c7417e82d51c8241aa032c06510f2020c043807500d224d40808b0103221bbc8e284cb0946249a0c8c06500d201d449a84d51baa237a080c93511be0be404180870102115424a40ef895a2172034c8790d1e01d40418087010a03bc3de87bb0e321c240c880690362135463684cb03660be408087910baa256a0d9c87911a6128c46c41b18106021c04288db12760be470d8791118e13342709081120101a603a88790d1e03bc3de86f70092099c0d888db00d2283c48041b180ea21e407787bb0e12064436b8083010e135463684c90c1612b4469891d05f2175435b40ef90f2020c043808501de06442e68947095a31b448e419181060636043894118da132c48d849f125903be0438085238a03bc0c685cd0be10636471894112ae0be426a82e112bd03be3c78719238a21e4347804904ce020c04285eb01de238c4a0895f05f2386c26a88cb2376283c2728907123618b489140ef90f2021c04285d101dd01d60248087010a01d43c586f91072173441d407590f2) (ReplayFast.packedGroup 6 0x175445987c3042e0274300406180d203ac03085eb0216039c39680230016035c5648a9b16360c0c635410b80462902075c069021a03ac0058023024a042c0888afe824b166c2d28e49163d044631680d70d821fdc034810f07ea04446978c0f1fde3222088c62d08520d1410183e505120244225410f81ca2c92075c0e501d612a459240eb821603ac57f410b8baa177c69840eb80d2316c08680e501ae18b4360869d0fee1dd407585b714ba2cf46c38d89115626e2075c5eb1c322ed4089833f0a1211ca034c0e5164a042c06b85b7095e12a403491d70396496c39680eb0c5a2bfa075cb0d0d821fdc07588dd1b3503ae31f8b1a80d3042c25484af01ae01a452d80eb1ac6361445589c080d3042c25784a901ae01a40f18a25158a329445589a080d3033c08584af01ae01a45ca8a3f1a2e17846a5832480d3033c08580d70bbe12bc57f816100d104362448d1709c22922085c0d701ef008c0638a9b1592033c8df40e581ee039406b80c71502178481f40f787822564079c4ab015d03ae0e68bc681cb037c07980f70bba055c3ef871b01ca31dc5d180ea81e7037c06b89ed01e6256407ec4ab004503de2a180e518e2037c0ab87df0e3603da079c0df0a8603940ab87df0e3603cc63880f7974632c2079c0f301ca055c3ef871b17462aca079c0d701d6289c4f640eb8bba32d2074c5d724b9039607280df02ae18c44318b2081cb035c057838d01ca24dc52c80fd1b490396057854301ca05543eb87d322c21f5490c80d724b6296c6d7903f24ba30d48eb8dac81cb00f40fa85430b8a496c06f85430cd64ae406783c700dd037639880a681af277417c8ac8819306f425a4003800627ca060c081004502fe05185ed087e0acc62781810d5e151205ec2f1120502e63ac835081670a3466140af8046037a054c5df1ee9029e3db87f910bd022e5628713097a11b2043c4d50d8101ee3ad840480db0d7c1ff406780461f0202ec05d0045013640981a90bc20f1c8fe826b051e103c02683088093167429f85dd0562055c0728813078e3cbc50087db05ba1bac35292810eba47f420680dd0091019634784a70a9a15da029c35d0789010e021802300821a0405980bd11e1010e5fe804305fa2802021c01d004616cc0218679053e0cb2021c543007a014c011804123ae19340218651103627b402f890c80a7008c8eb912480874ae40118041054a475c2a3864d09d20d9c087810b043a014c021405fa5d6229a02ec3870dcd01360bf804c80af17a460b404980921c1a026c049257d0106020804d00a708342d98547124610d2026c5b301d101062d9804106d219342a38257054e05ac039856d009a2d62020c2a70b660104029841b0a8e0092029c5b302d643f402083b90b6605ac7a6856d00a6440c20f85ee80a716cc02e838d0af20e243a791a706ca16cc75385470c9a4ae410e8ea7056203cc086810f100a40cc8378ff3033e054409e404d900a0aa2020c5b3086900ee0908148802712e400984ba8047008c00540258c9a321c5c4858e804700ec29b802500820a943ac82d500460cbc2e18133007a17ac6c8829707290106020803b043e013401282ad0eb20b5401180530b86008c01d8759198d014e2a38569190e0cbc21a820d25350136011802505aa00ec02682ad0eb2010402f805703fa07d42e0832f0a4e14cc4878563146e30ac24d8ed300a60b4a02fc025055a1d6401d82d5004612dc272848308be118402b81fd03ea0e048d285c101660c546604057804a0b5401d80230eb216fc663404d8c3e193c77d84b680831d6401d80230a6e106201dc02505aa008c25c84bb1a6e071a012c023059a3edc15340238076013402f864d0046151c01282d505760afc90e807b0ad64ae43ad803d0082015c51a847b117a1ea443d8067014e079a02bc02300be193401d804d004a0afc036921c804b151c326807325720aa43ad922b08f622f4153846b0ad6303476982950115008e02f864d009a00ec0328023004a01cc1558057020a398c23d8627050a1a4a012c02500c901ee3108e351e32006a011c023004b0b542e1402380b2193402680730eb60dac0ea80231e260094017406580be00ec0268257010e1934665875b01520afc2c98c8705763b3c03d80c900b239dc01283771876059c032842e80f7189403d40a99d9e0aa2043c64d009a0b541ed80730d0e11dc5ba862680bf021c02f82d507b6128c4dd405f815e0ab404385bd009a0574196803b01720b0c73b802500be07c4054855080bf01642de804d02ba0cb402f40b9855202be04385bd009a0574196803b01720b2405740b9807e021c2de804d02ba0cb401d80b90576489c0c082c703722dec226849f1cc502e601d810501721d340a281ec817300ec04385bd009a057419682c3015f1d6c7674087809a00ec05780b9017e0aec043803f054a0302043c04d015e00ec05c80bf057e03ac16180d70c4e126c04340d78aca0ab2060c03d039e0e4462640bf855248ac14b804d015e01cc01d80b9032243146c8803d03da1594327817a81730b544898b7b190204148e640af8b8215ac1a7407b979e0ab201dc0b905aa02fc2e080bf007602e416a864d015e0ab40608eb50416161c02b85c3053a27e403d880512aa0872060c2d50c9a0ae402085c30302151c9458598815f02bc05c803b017e)) (q (ReplayFast.packedGroup 6 0x2bc0ab87d322c21f543b9833f07b206940458d57116e31a206ec651000602bc06f80bb017e02bc003872d02ae1f7438a80dd0fa9035600180af000e194406f81570faa02ec05f80510fba1c542f68c9d01aa3cc439680dd942e08846dc83a90a3d03560f481570fbe1c6c3ea87730f4e007419f855b0abe1854337846d18d22e8c64f40bf8bda13bc0518d451efe035405f80db8dca1b2401740d58bda07ec06a80db104a07cc5f18e5317b5035605184ef054a06ac63e922522f502ee00181570faa1e9c00e85ed181a21fc0f49285119a410447240b78faa1dcc02992b1066a10dc043cc69149a43ec6bb4063800e00a625a843f0772089451e4003800600a40aa80df02ae1f6c3528d5d018d00a600180df02ae1f5490c802915a221145544003800629da02fd2e91799000e001805f02aa435202fc02914e9012e27682fa8053037c00e8553000600a41958ba8805300a4022872d00be037c0ab87d50f4e007400281a70e3900a60078029093e014c06f81570faa1dcc00185530c52012c26a8087044233ec4c588bf175d012e02980df0006280c4f68017131e012c36a405f800e02ba014c0f30052037c0ab87d50ee6075c4e683f914f900a606f800d01be00a4025c1570fbe1c6c63140298006154c06f8cd90bca055c3ea813901be055c3188863009201bc32681570fbe1c6c516805f05fa395200bc4d113d9000e00180171702037c0ab87d5003a18c43d38029055a044c8f28052805307a49428a1e802f003c51540038ce619c42a98651015e001c07980df00c600740ab87d50f4e1c8c0018de10942267c09584ed03d2079450a86ff064211dc02980171f7607fc1b38b550186012c0ad816f0ea649b42628bb9006613dc5cb4017802e00a49638045016d02e62f18336815b150c54340ab988a310c92f8c14814b001c01f408f8fb20ada01fc023007e1f22044c023015501b6257802280b3401c39340578c564372028c1f10d9d009e15481071e4100561b98059002a139c2f68402801348643d38541023a33f2003c4af000e037c255805700a2014c003835f09d6128453280470102262403682e30112174c2f6847d004e18ac004408988ae2e4c1dd83fd084a14743d7879b188a30fc50490fb17e5015e255816d09d60d7c095848308c2114403c80070942014402980570ea2028c06f8bd300da02246138c3f17e62d5c31582f309e902265e980891b2631bc5de862b05e604da044c13b069901b655a8c370e42363202bc0df1311014603a84ab02560d7c26084eb06b236740518044804f1a74360873d0f361fdc6d191e714120a8c52b40099b6e364c535824c800f001c21f81c702da0024003843f06be13ac095814f1bc2120c3488fbb0c46424c3e783f70ea10026003843f06be1042003c00706be1b4c07e81c6800f009c275806d00ae001c3b580bb001201440b680a4801317a418a835f09d603e40048123078501b601384ab00da1d4c3b5406d804e023c1af84eb07fa01b433c867d017203542758f13011202b466940d586be0224203819c81730d7c05c84af0b760ee2013c35923f6117c00c802b004e02e4257835f09d6264c02b867903120ee205cc0b906be08941ff876b25a20d6205cc0bb23221e34149408f89564c3c46281c880d317745ff405380a62b22032ca290015014e05c805316390186322868f011d014e02980d500c20fd454082f701ed014e02980d5058a0374181863d00c201942a385b107ea12a48aa8a8100d22bfc577912505ee077a06ec0e115350196258806480c3038454d80dd163e031c7f787fb0d4a039403081831501039606a80530f5214ac10c8aef0b36204400540e181aa008c254805301aa473409082d500460d3c32481490082037658e80b99642014c06a80dd0c9202e41a781f70162053c01182d501c247340898aff15de07a45c340b981722a6c02980d50aa619240a7834f239a0b54093882b0162039414b80610f26040c2538dfd0e5a0bf418682f71501038627785ed014612c403d8c0b1a89037654d80b98172014c007862b15022acc59082a1021102e606380b90bba037402983030c7a0ac43158aef16421fcc40e82f1042e2acc08c917a8173014c06a82c5099a037406a830305621cb43478aef210212c418880b92315037606a805301ba13741628afe81bb0f3c06a83030c7a031c07380e101ba16ac00584b1163601a42158cf681c3014c19f823501c103762f1855301ba2acc1788f830fe9037631e85531f062c8406e80fe81cf178c1e7805305322bfc07080e71c3e1fdc70940e781aa031c2d584a9001503962f285dd178d035e2d2800a81ab2c9406a8543163a035c5908b2501be055c3ea87a702aa4a140f48cfd00a6378407040d7964a18c406a80df02ae1f5490c87a702aa014c12a8b2081ab2c94063815500c2419c590408384361a54041400180460002067c1f91a2234542f582a700ce316c200822924ea1fb4094409d85aa12bc66c4053821e014c25881c680a7039459281350046002c02989dd163a2b2457f89591536011c1a481171c2e36a2034c939163501860678b2280a701a40fc85eb1d7201845b9835b1c32146c06a8053004604b44fc847b17320f2c6a182d701ea197474f4061818e01a40fc80e501ae03ac0308c5b2046166c2db8a4f1aca2cf46d8862d0202) (q (ReplayFast.packedGroup 6 0x2ea06dcc0d0cd617b427780a321223dfc06d807b0cb61a42017c0a309de17b43648f7f0dca00bc629803e801f003c0934157809a045c021415580de451c06a40d989f20c0c06c414f9542031c2ce8a9e81af035c0634145899e134c056400b871e002a0a1c397001504f61ce800a82730e8400541378732002a099c39b001504be1cf800a825b10b4005411b8c76160204ec09d0045033e60680ce822f0ef4280811a816702cc18086070c26068a086c02301d503fe7948e3081cb045c02340a581821f0200fc01f021901a61818735063d007e0528069000e008c00f804700a2010c01582ff0051007e034849f003d029605280698142137c00e401f81ca1cb4003802301fe0d0403484db003d04a65638303153102ae58981791651004627b80108007000c055412780062cda092c00305bd048e0018382823b000c59e411980060e42088c00310cd043e0018b70821b000c523410b80062862084c0031ad104160018b6e816b000c05a4103800635c2080c00317f503fe0018cbe81fb000c5e940f980062da207bc0031b2103ce001912c81d7000c44a40e98006110a073c003214d0396001900281c3000c3b240df8006258a06ec0031ab503560018d988193000c61340c58006363205fc003199d02ee0018d1e8173000c5d040b7800634a2057c0031a9902b60018d3c8143000c4f4409f800629c204dc0031409022e0018c08810b000c597407f80062f7a03ac00316fd01be0018dbc80d3000c61b40638006311202bc003146101460018abe809b000c57d404980062ef2021c003163100f60018a8c8057000c56a402980062a9a00fc003141100760018b0a8037000c6bd40198006248200bc003001e471c59b400980062d02002c2e71d05000e0018df70fba1c5471280528007000c0028b270a86031c97484b31655001606f80af000a031c2a1862902ae1f5490c8009002e29dc55484ab0bc20bcc56286c109ba2b0c85991d715a20eec3658ace802f055c3ef871b015e031c2a18017003212940214019815a234455c401782ae1f4c8b087db0d4a00743cf8d5d14e9002600280c7007a07d40fe854305b219ac6068009002e01bc33881570fb61a941588e43078e0c6c426804d14ed005e0c28042801302bc00284ab018e150c0048a77158a178400b8052801302bc25581570fa645843ed86a50faa486400e80af018e150c44f903f0012475c0378d5d24ba2a22004c053127a138a002cdf7000618c456687d322c2001455b83010d11001600180af000a19cc02989510cfd001696087d5000618a4002850b15e633d40294005800602bc314800716060dc400d86c08007037c00e81570faa1e9c00c8049000a07a494292c1001200ac029846108be00a400186290d76077450b801e809301440f4804880a300a406f81570012000c3ea87a7003a178c042855e80933784004402b81be002401485e3003a055c3ea87a7015e01d42768de1142a267a014c019001200ac2d480df02ae1f543d38029003200ac6478049000a290c0f482f90e9636ea024c0190012000c1d38d270c6a00ac6f180090006021473f402b803235240aa87d70faa1e9c00480190053000c67e9285067e07a411a80048013002406f401b89a2014a004c019003a154c28581570faa1e9c00480290ab207a43b982ad0226006a014c0290032150457b402982ae1f543b987a7003a09a43bf80b880374ac402940098012006457540098032055c3e991610faa48643d3801d0006006c014866b181a00246bb928501d207a46ba895d00a62f044a880511ab10026029801b005200ac0f484d30006303433581570fb61a943ea801d009200244a88d731aae2574028cb9d19b900ae0ab87d50f4e00749428b06805300a404f8ac48053055c9608629003e014a00dc01d003201a40ab87d50f4e00140f49285258218a40298cf5149a0be464f401981be006c05780070ca2000c00e80bb00a200640ab87d50f4e48641a980292582014c02b89e480330d4c01580070bda13bc0518bed0f4a026c3c68019054a20fc335875080330cec00c802d00e60322028c019005600b400385ed055a07ac64b85c9014601fc64e40298bae150494281e9055a173c64b401b81be02ec05780070006055c3ea92190f4e00742f685530ca201442eb854119fa4a1419f81e90b9e1b3c0458c9d014200bc031801b042e33fa00dc2ad020a17b464e8007044603143f0827500363ad42dd89bd0051018e15681050bda175c2a085cf000e1b3c64e8553077631cc10b8223018a1f84357827517763ad42dd89bd00c5022e06f801d02ae1f543d3928503d2000c2eb8629015e001c90c8cfd067e021c39686c1055a044c3b980532562037c00e81570faa1e9c94281e92432175c001854119fa0cfc2e780af000e17b45eb88c0810f17b4273843f07fa10f402c405181be02ec05780070006055c9608651017e0144043808b06c600bc0298057149a1344278895109e6243c52a405789aa18c402b88ff160d015e4d280571395022e06f8157258202bc003872d00a602dc0458057197633a456240b794c233a4526408b9b7233a46bb4087815e037421f84e70006001c32880df02ae1f5405d80bf00a20354050802f0e4617b4029808b07fa0eec34f890f016e285c04384d104c2088453789be810f0cd4043408b80a6) (ReplayFast.packedGroup 6 0x3f48d180fd024e157c0f48066805f031c00d802901fa042400f81270c5603dc302401b803600a600280070749006e00d8005000e170a00ec02306a21aec03e401b800600140038083004603ac1888019800243aa00bc0050102001c02e826300950016063801d000a02840158005003e039400b8003003218b4432803c80330bf4175815b000a007c00d862d0d85005e00d886b0e6a046417c831e800b005c02c802b0032001400d801d0c5a02f40284019805600a4045800905ee031c0598050802f006400b80c70052002402b802f0f52049c04c826e80af0024011801723ae049c02b85ed014609bc443859b02ce046402d870b193a20fc0f4843f147a0acc19f83bb0e89015e004802f81f200ac059803c8033014400bc017003100a601480ad00a100a60158029005e015c02cc04d09ba007202bc2f105b20c44075801b05ae3a743b1402f85b20c44075801b005e015c07b82970a45015e178801b0f52324431e87f2805f0b6418880eb0e5a00bc2f687a9110e0b5c6a28bed0b860e94875402f81ee0bc48df401b818e17540044003805e020c00d8059024e00240708003022215043158003003e1ac435b86f922c203fc31d8042805f006c02c80e1001200bc02b8059024e18ac001801f0d621be42a08e31042e0ba417e812480af000c088402f805e006c02c81270006007c0888220805f01640048063158a000c02b8127008e00bc563863b228a01be3ba80a680c7000c03182f90141018e02c81270c560384001801f0d621be43fb801b0012150407f863b005e010a00dc05901c2049c3158003003e027c05f82f90d621b0434e86750df21dd437b80630012008c00d8083095603540e8806e8037008c001809f05f218ac00f801b01ca021403780a5067e041451e80870122093c8418186814b11d400d406380b20384001801f024e18ac05f809f05f2018c181876280b348ac16b81f9001217ac001802300b2316c10b811d014a0bf40578fe7187102be04f80bf05f21d7a052c1f90bd601641138e19014a000c17587b10186461c22540a583f20292056c05d007d022e02e8022810b353c7fb84c28107128c04182d7055204ac30840838942008a02ec05300060114252805d0032002400b81570019017600793070006006400b8045037e03dc14b87c10ada158c12381f5019a09041e48945029a0b5c07890208033014c041801d09a218b4001812300321ac435286b70dae4584004805d001e021405680bf011618f434482fd24ba04742a3864b05d2081c2ca859b01ee1802056c05301060074268805d0246006431686b722c2384c0144085815a1a1404240ad8d0a2b1a00cc0190009017600280190246020c00e862d00a6134405682eb05fa0014335800f0006303402e80f72305017605f85e10d6e3bbc8b08ac71d1e017408e40ad80a6020c00e84d10c5a000c00780050cd6056c05780ad1856008c1ab857501ee07a405a82f7048a003205ac193158d02be0b88c0d064e003a056c17100a6020c00e8c0d001e00240918023070230cc86c87770ee2080408e4083981a003c98386e11bc203041ae81f5035d01ee0ad8e0100a500be252803e801f000c007401985ee00aa00bc67d0006005a002c03d000700240418003015a001417e805302de056c0678127005e32ac18b8e6125160a048bd83c900f6006424f81d9009a0ef4344921b0cd900662a085d704660b6402683bd098e427486d90bf2156141c2828ac500320a440e9407b810602b4002816f005e39848bd8317050232ac94580cf024e175c17e817100a6056c60680af016a0ef47f4811d1efe34e2017c083015a000c002816f0cd63034185802f0c9e02dc27485ed014645ec03d836f0d5e1daa05bc0cf024e15042eb80ad05fa020c0b8805302b601341de823b1fd2114408e8f7f049100be06781270a82020c0b8805302b6000c606802f02d203a411d804c816b035415e80ae815b020c0b880ad02d21574056c08300a6056c0018c0d019e049c174800901c2085c2a080ad005e172c3dd870922d60132056c4550039020e04182ea810b384c06440838006020c255803e8107000c606802f00a6000c0678127010602d408280ad010a0022056c0cf024e0d2c02640858176045c25280dc8107033c08082fd00a6049c1778217001215042e587b70f7a1eec39887750e361c0467e86cd0efe04fc05d8ac50036134c1de83dd0bfa0c8a001c00300a5004e3a985128007033c093800901b6040c0a28085000619ac06f806f015e13dc1de8fdb023a004c03182ef042e08a463987bb0e123dfc0aa80830d31004e05783bd09ee033c09385410c5618f40098617231e0bac38482fd0ffa3312042c0db0006033c0938009010a02b41de81170cda03143db82990e621dd40878b010a221dfc09f40858012033c09384f705de085c706823e8007000c0424013815e0ef439f811b08aa035414c801a8007004c0ad80db099e13dc004800325f61fdc39192cb25be05840ae401389ee05c40ad8013016e1c8c3cd81690012131c92c801a816f004c267815b02c20022009c4cf09ee056c0b68299002602dc46e87871ded004e003801282db056c067812702da1a44849416d89ee02ec965878b0e121be43fe800919fe3944346416984c6008a0b0c3bd0db63bc496280c505322c020aec0b70532)))) (q (q (ReplayFast.packedGroup 6 0xc0e3875318fa00dc00c8031004600bc02a805700b20dec02685f7067a00ca026c259033100ce0058003038e00c43a98f7f18fa15cc2fb8033054a04846058cdd04b607842c840338016000c3a98c7d0ae6071c0188023005e006402a80571efe464c01b837b00b21cb436282311efa014c0cd86ed02b60134028800500650166018827680af0f2407a40558da638d44844033808e180c0198aec80a30c44026805100aa04cc09e8f5680ab3d54097911c80a3443c7a88139222101361ff815f00662f9201bc00318fa1d4c2fb8036802729f454b8013038a1c5a021cac5008629f2025c00b0052109a024c1470621010e14680c680832b1454b8aaf1a123a6201fc32325d2031a001c061000500f61828002807301dc00140379bde000a01acd41000500c632280028053199c00140198cca000a004c0290032011c001803d097e002c1528113006a146439685250f3a1b7c0a98159001200e47588471210a199401b81c7107a05f40cb819520e61a0c7e4819f01f6174c069848d0486025435c86b5248600c40a08165002204c2004c00905d500f608985190e5a01ac02386d90a4900660148019007705ac1564019803200d40118a8f1fea3d540238151207206ec006911a8073008c5474019806a008c00c82eb0a321d4c28a805300f613dc094911a8033006400140358a32008c017c7050fe100ae01190548053000c0238029004612a42588b0f16022a745658453183e140402940298006008c005800700361d6401489f11eaa199c88e8137222900a600184a70001009e0018083095e0006000800a804b1cb400b8afc8047000c16a800a803f1ccc8b08e12803b04b40384017894e000a009ca7d0bca2c0a006c4f700a5002e0018017004612a40018017001a0d3c1548055016204840118649001605242b380410b6a472c0b5830f131a18bc29783b8801b000c00e8017001a007c011801300160094154922b0226071425482710bba009c563823713a5009e6a789d91c6e276a012c003003e005c0118649004a12a42a540258006005c01180410139007e001806d002d0076001801700160074036872c803b000c00b800d0016007459385dd1596008c03682a91602044c2548b0f0c76008471f82f10eea2ad40538b2a803b000c0058017159600340118013034212bc14b8a8325d21cb47448864802f007400b8dfa803b000c00f84a90016009400e8013011900961548003003e004c2da80170c8a047c87582ed0016071c34a8594803f006c009801f21c6000c00987591e8601cc0058025088a0d5487283f1026e025c875402580261d647a190e70286439200fc01b00261d647a1839321c9007600e801b002e004c87680130eb23d0c2bc90e502862fac873401d800612a400e800b070a24ac2868656803b0e1400b8579042a15ec1db83ab07623d3c87f90f70072441a00dc007062100662548006802f002c63e401380060bf400580130c92008c16780170b6a12bc25491cd069e22ec02a80350242302c10d80cb0049005e001801305fa19241678003002e008c25480ec802f000c0118649008212a425782a7239a00ec45d4013951e000c17e82eb0552001c25781068017000c258800b0026001c547400b8006004c00583110962001a005c003054e004c00581630d1e01cc29881150d05005625880028027000c25880228017000c153868f001612c43ac80730a6e14c434185690ada0fca005c2a90006004c15381f10d1e12b4258875900e614dc8b78fd7002a002a009c003054e129c7dd814b0026005c4eb90c0802f05ac421401380060a9c4cb84b11d9e000c25887590a6e0192005c31921c5001e001800b0a9a001a005c003094e071c0018023028e002c2538647002e118c24e81b70025005e0058023028e303400b8f7f003234742328c2c80333dfc6068121031609fa00bc00304ca002a007c52b0089002e00180230b0a153401340098316071a003c0030046009c2c28134800b12a4001c0050106000c0038081000248aa003c0050006020406080f7052e00fc16b810d0d7d000e0058017001e03e40708053000e000c00481270c56001404184ab028a039c35b90bb0efa124406240178016038402981270c56007c084801705fa00a422b85010a42056c1758118802f002c084801f01c2006a005c003005e001c00284ab000a020c02980e70a1a13b40038009025608d403c83ad20021bfc7b48151208d001e01f80230622170c1d2810d000a020c00c4003801600ac0018017000a001c041810d003a0e942e1808921d5002e0158003000a001c005402b800a001c041800101ee0e942e186dc802f0014003808302560004154400b80460c42004c00b000a020c0048017133d002601e80050016049c11a833f0086001c6f084ab005607a41788053001204040a282f48087002c007810d0016003c011880e807b002c0078050805300140418042802f00040028de11f76005a005c029001600be015800300a2042c08081270c56007c4814029801600a4017802b01e6042409380f701420bf4315830100a201341748217012500be0058109024e18ac05c807f013602a438d807501ee0ad2014c00b01e6042400f801b824e18ac00d80c7003e18ac432802a8037001404180490c761fca005c005000e00bc00580290036042400f81270c56) (ReplayFast.packedGroup 5 0x71c0078012801b009c3968043052e2b1401188ed06222e0474691830032174c5c8917f038d000600d80070002001400a800d0a56071a006c02304e20034018c027158a2c0454b80d915f90036013872d001a2c3c595863b00de38fa006c1c3004e1cb454c81290c7a003200dc003018e008c00d800b00620c4454781cf22410076013872d003900c6013872d01ae2a3c00ecab9159e2ca4178801c8037002c013801b158a2b2c0118a8f1c6e008200dc01b156a0014011802705e22c043968a9d161e38fc3b980688037006c0028027004600c45f380d918c900c6013856f15f9006e00286a3004624fc55882f10ebe000c5894001818e006c00a801b0002009c5628acb0d4600860028ac68003009c3968001004218b401885dd24a6009c0008023004200c4396803300be29cc31e8303001b00342334033804e1774316872d0046461405e82f9003e27ac0228b44803f0c0c00f8322806318b423f8a85004e1cb42f090168043009c39680230002004a00dc0270002008c003800b151e0714625872d0082006c4328acd15520bcc16d401b804e1cb40188a768003009c0638023052e008400080070036005c3968a8f0066244401a801d150500d61468e8d10c900ce0138ac515222aa453b8acb20762b42010c02100462a440138005158e2b1409d80370dc638fa010c023018e00cc01a80211142001454c4021804e031c01a85e10066008c01c803700422a5a01bc027006d00e6013828d0606023c3068865006f00543964035800a008c01a80e314e6036400a805e806b00cc0028023006a46fc5a64035804600d4181802716961a8c00a8b4e806b00cc31d91768067008c1788033006a00540078ab4806b0bdc17c801513f500ce17882f7000a14640198045168e03645af4033804e0bdc17c826d19c620544fb403192221d8a005c039001500b6733800a805300a400540198032002a015c0230035000e00580290046000c29b875318fa3b7c10785f70a9e00d2001c0370006071c019802b099a13b42778053031e008c01782eb007a00b400287591a0e00c201ec41518b22d6c2158008805b34fc025802d0d8200f422a873513e200fc6458c491971012e315862d0c1a08e407789af08fe300c0478d52807b34fc27b90ba8057008c01540318772012a016cac500864612015c00b0066000c3a98c7d038e00dc00c8031007a00bc026827b0056083c2fa802d0a9e2eec1e682ad0d06044c0ca85d308a21cb40178c7d0fd2031c0e28a8f00821c346fc891114ed01360018c7d0ea63b7a019c0030ea631f40e380310066008c60690551efe3c841df81710ed900ce005803d0016)) (q (ReplayFast.packedGroup 3 0xac00a802e800b009c00480010226004c001853702ea1cb40278005111e02aa00cc0230032002c0e3802f00362a3c181831b21262a744398a9480373d5c0a8903c802f000408980130006031c01181ad028e012400b8005151e013c447801c801f008c0008113001e006c0b5801f01a2051c0248a8f2195007e00780010226004c00f80d7000600540278ed4803f000c011801f1541006e8be80008027000c01182130559003e0058572801b009c0008113001a386401180c7038a2c0c0078007002a0014018400f804e17745628a97155e0bfc01282c0801b002c00081130076009c021829707a62b143968023001a) (q (ReplayFast.packedGroup 2 0x11c011800100060bf401583110e0a3c84016815b00a62b1c01b86028007000c175800100a6002c0118a9102b6001c5658e5f0041000e0008aa90002008c548800b004e1cb4565801100a5000600081130076005c063800f051a000c006862d0046000408980190bfa0024002830314e638640a740098046) (ReplayFast.packedGroup 0 0x52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34286 : (runProg 6 (evenMask 217) (s34286,get4 s34286 0) p34286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h76 h80 h84 h89 h90 h94 h96 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34286 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3895 u76 76),(R Z7155 u99 99),(R u1 Z5 1)⟩,⟨Z917,(R Z4933 u117 117),Z917,Z917⟩,⟨Z1973,(R Z5437 u96 96),Z1973,Z1973⟩,⟨(R (R Z2900 u55 55) u64 64),Z6052,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4199,Z7520,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2177 108),(R Z5591 u96 96),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3207 126),Z6476,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4523 u109 109),(R Z7754 u28 28),(R u1 Z404 1)⟩,⟨(R u63 Z1557 63),(R (R Z5150 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2413 63),(R Z5690 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3501,Z6742,Z3501,Z3501⟩⟩,⟨⟨Z661,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z661,Z661⟩,⟨Z1771,Z5248,Z1771,Z1771⟩,⟨(R Z2634 u55 55),(R Z5791 u109 109),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3719,Z6895,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4030 u76 76),(R Z7238 u28 28),(R u65 Z27 65)⟩,⟨Z1046,(R Z4981 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5474,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6149,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z292,(R Z4244 u120 120),(R Z7612 u99 99),Z292⟩,⟨(R u57 Z1248 57),(R (R Z5097 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2270 108),(R (R Z5614 u96 96) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3328,(R Z6548 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z472 90),Z4581,(R Z7796 u55 55),(R u90 Z472 90)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5717 u109 109),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3575,Z6807,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4830 u76 76) u96 96) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1837,Z5266,Z1837,Z1837⟩,⟨Z2669,(R Z5821 u109 109),Z2669,Z2669⟩,⟨Z3763,(R Z6964 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4123 u20 20) u84 84),Z7266,(R u1 Z43 1)⟩,⟨Z1088,Z5006,Z1088,Z1088⟩,⟨Z2069,(R (R Z5503 u117 117) u120 120),Z2069,Z2069⟩,⟨(R u57 Z3033 57),Z6248,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4386,(R Z7688 u28 28),(R u71 Z326 71)⟩,⟨Z1376,(R (R (R Z5115 u20 20) u84 84) u96 96),Z1376,Z1376⟩,⟨Z2310,(R (R Z5639 u96 96) u117 117),Z2310,Z2310⟩,⟨Z3382,Z6620,Z3382,Z3382⟩⟩,⟨⟨Z519,(R (R Z4635 u109 109) u117 117),Z7834,Z519⟩,⟨Z1715,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1715,Z1715⟩,⟨(R u57 Z2512 57),(R Z5740 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z6837,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1888,(R Z5286 u109 109),Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5854 u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3826,(R Z6995 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4156 u20 20) u84 84),(R Z7336 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5038 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5528 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3114 108),Z6392,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4447 u96 96),(R Z7732 u55 55),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1469 u61 61),(R (R Z5132 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2368 62),Z5663,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3437,(R Z6712 u55 55),Z3437,Z3437⟩⟩,⟨⟨Z615,(R (R Z4712 u117 117) u120 120),Z615,Z615⟩,⟨Z1750,(R Z5227 u109 109),Z1750,Z1750⟩,⟨Z2590,(R (R Z5764 u109 109) u117 117),Z2590,Z2590⟩,⟨Z3671,Z6860,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4915 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1948,(R Z5418 u96 96),Z1948,Z1948⟩,⟨(R u62 Z2787 62),Z5976,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3866,(R Z7100 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7165,(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z4964,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,(R Z5441 u96 96),Z1977,Z1977⟩,⟨(R u57 Z2935 57),(R Z6076 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4208,Z7541,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2202,(R (R Z5600 u96 96) u109 109),Z2202,Z2202⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z6493 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4542 u120 120),(R (R Z7767 u28 28) u55 55),(R u65 Z422 65)⟩,⟨Z1574,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1574,Z1574⟩,⟨(R u63 Z2418 63),Z5696,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3519,(R Z6747 u55 55),Z3519,Z3519⟩⟩,⟨⟨(R Z678 u16 16),(R Z4773 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1788,Z5252,Z1788,Z1788⟩,⟨Z2646,Z5797,Z2646,Z2646⟩,⟨Z3737,(R Z6907 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4071 u96 96),(R Z7247 u55 55),(R u65 Z31 65)⟩,⟨Z1054,(R Z4985 u96 96),Z1054,Z1054⟩,⟨Z2042,(R Z5481 u109 109),Z2042,Z2042⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6172,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,Z4326,Z7620,Z296⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5102 u20 20) u84 84) u96 96),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u108 Z2276 108),(R Z5619 u96 96),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3341,(R (R Z6568 u28 28) u55 55),Z3341,Z3341⟩⟩,⟨⟨Z484,Z4598,Z7806,Z484⟩,⟨(R u1 Z1663 1),(R (R Z5173 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2486 108),Z5723,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3594,Z6813,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4841 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1856,Z5271,Z1856,Z1856⟩,⟨Z2677,(R Z5826 u109 109),Z2677,Z2677⟩,⟨Z3778,Z6974,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4132 u20 20) u84 84),(R Z7276 u99 99),(R u65 Z63 65)⟩,⟨Z1102,(R Z5013 u109 109),Z1102,Z1102⟩,⟨(R Z2079 u120 120),(R Z5510 u96 96),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z6264,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4392 u109 109),Z7702,(R u71 Z330 71)⟩,⟨Z1387,(R (R (R (R Z5119 u20 20) u84 84) u96 96) u109 109),Z1387,Z1387⟩,⟨(R Z2320 u61 61),(R (R Z5644 u96 96) u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3388,(R Z6644 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4640 u109 109) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1726,Z5211,Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R (R Z5747 u117 117) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z6843 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R Z4891 u76 76) u120 120),(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5290 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2740 u55 55) u61 61),(R Z5860 u120 120),(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,⟨Z3832,Z7004,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4163 u20 20) u84 84),(R Z7342 u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5043 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5547 u117 117),Z2136,Z2136⟩,⟨(R Z3119 u122 122),Z6416,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4471,(R Z7738 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z5136 u20 20) u84 84),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u126 Z2390 126),Z5667,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z6723,Z3446,Z3446⟩⟩,⟨⟨Z623,(R (R (R Z4751 u20 20) u76 76) u84 84),Z623,Z623⟩,⟨Z1754,Z5233,Z1754,Z1754⟩,⟨Z2599,(R Z5771 u120 120),Z2599,Z2599⟩,⟨Z3689,(R Z6866 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z864,(R (R Z4919 u20 20) u84 84),Z864,Z864⟩,⟨Z1954,Z5422,Z1954,Z1954⟩,⟨(R u126 Z2815 126),(R Z5992 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,Z7123,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u76 76),(R Z7181 u99 99),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4969,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z5457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R Z6100 u55 55),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,Z4219,(R Z7587 u55 55),Z247⟩,⟨Z1202,(R (R (R Z5089 u20 20) u84 84) u96 96),Z1202,Z1202⟩,⟨(R Z2210 u44 44),(R (R Z5605 u96 96) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z6504,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4558 u109 109),Z7774,(R Z436 u89 89)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5159 u20 20) u84 84),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5702 u117 117) u120 120),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3528,(R Z6757 u99 99),Z3528,Z3528⟩⟩,⟨⟨Z683,(R Z4799 u76 76),Z683,Z683⟩,⟨Z1821,Z5258,Z1821,Z1821⟩,⟨Z2661,(R Z5804 u120 120),Z2661,Z2661⟩,⟨Z3742,Z6912,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z35,Z4087,(R Z7252 u28 28),Z35⟩,⟨(R Z1075 u117 117),(R Z4989 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2050,Z5488,Z2050,Z2050⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6200,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4343,(R Z7632 u55 55),(R u7 Z317 7)⟩,⟨Z1341,(R (R Z5106 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u108 Z2285 108),(R (R Z5626 u96 96) u109 109),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3357,Z6581,Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z4611 u120 120),(R Z7818 u99 99),Z493⟩,⟨(R u1 Z1672 1),(R (R Z5178 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R (R Z5728 u109 109) u117 117),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3613,Z6821,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4870 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u108 Z1861 108),Z5275,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2694,(R (R Z5833 u109 109) u117 117),Z2694,Z2694⟩,⟨Z3789,Z6979,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7285,(R u65 Z67 65)⟩,⟨Z1109,Z5019,Z1109,Z1109⟩,⟨Z2083,(R Z5514 u96 96),Z2083,Z2083⟩,⟨Z3071,Z6284,Z3071,Z3071⟩⟩,⟨⟨Z334,(R Z4428 u96 96),Z7707,Z334⟩,⟨(R Z1391 u89 89),(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u62 Z2354 62),Z5653,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,Z6664,Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4660 u117 117),Z548,Z548⟩,⟨Z1735,Z5216,Z1735,Z1735⟩,⟨(R Z2556 u117 117),Z5754,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,Z6848,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4907 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z5300 u120 120),Z1925,Z1925⟩,⟨(R (R Z2745 u55 55) u61 61),Z5890,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3854,Z7024,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4172 u20 20) u84 84),Z7364,(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5054 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u44 44),(R Z5560 u109 109),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3192 62),Z6432,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4490,(R Z7742 u28 28),(R u71 Z370 71)⟩,⟨(R u62 Z1504 62),(R (R Z5141 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2396 u109 109),Z5673,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3452,Z6729,Z3452,Z3452⟩⟩,⟨⟨Z631,(R (R (R Z4756 u20 20) u76 76) u84 84),Z631,Z631⟩,⟨Z1758,(R Z5238 u96 96),Z1758,Z1758⟩,⟨(R Z2608 u122 122),Z5777,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3707,Z6875,Z3707,Z3707⟩⟩,⟨⟨(R u90 Z895 90),Z4925,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1961,(R Z5427 u117 117),Z1961,Z1961⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6004 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3879,(R Z7132 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u76 76),Z7210,(R u65 Z23 65)⟩,⟨Z1032,(R Z4976 u120 120),Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z5466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6128,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z270,Z4231,(R (R Z7596 u28 28) u55 55),Z270⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5093 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2222 108),(R Z5610 u96 96),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3321,Z6524,Z3321,Z3321⟩⟩,⟨⟨Z455,Z4570,(R (R Z7781 u55 55) u99 99),Z455⟩,⟨(R Z1605 u127 127),(R (R Z5163 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,Z5710,Z2454,Z2454⟩,⟨Z3545,Z6794,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4813 u76 76) u96 96),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1828,Z5262,Z1828,Z1828⟩,⟨(R Z2665 u99 99),(R Z5814 u120 120),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3758,Z6926,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4107 u117 117),Z7260,(R u1 Z39 1)⟩,⟨Z1079,Z4995,Z1079,Z1079⟩,⟨Z2056,Z5494,Z2056,Z2056⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6224,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4371 u96 96),Z7654,(R u71 Z321 71)⟩,⟨Z1372,(R (R Z5110 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5632 u96 96),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3375,(R Z6600 u55 55),Z3375,Z3375⟩⟩,⟨⟨Z500,(R Z4626 u109 109),(R (R Z7826 u55 55) u99 99),Z500⟩,⟨(R u65 Z1703 65),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5734 u117 117),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3617,(R Z6832 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z748 71),(R Z4874 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1867 u99 99),(R Z5281 u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2713 u120 120),(R (R Z5847 u117 117) u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3806,Z6987,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4147 u20 20) u84 84),(R Z7325 u99 99),(R u65 Z71 65)⟩,⟨Z1121,(R Z5030 u109 109),Z1121,Z1121⟩,⟨(R u57 Z2099 57),(R (R Z5518 u96 96) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3102,Z6360,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z340 7),(R Z4435 u96 96),(R (R Z7717 u55 55) u99 99),(R u7 Z340 7)⟩,⟨Z1447,(R (R Z5128 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u62 Z2362 62),Z5657,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z6685 u55 55),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z4680 u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1743,(R Z5222 u96 96),Z1743,Z1743⟩,⟨Z2582,(R Z5758 u120 120),Z2582,Z2582⟩,⟨Z3661,(R Z6855 u55 55),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4911 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1936,Z5305,Z1936,Z1936⟩,⟨(R u62 Z2780 62),Z5956,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3861,(R Z7046 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4183 u20 20) u84 84),(R Z7378 u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2166 108),(R Z5569 u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3197 126),Z6460,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4500 u117 117),(R (R Z7749 u28 28) u99 99),(R u1 Z395 1)⟩,⟨(R u62 Z1516 62),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2407 63),(R Z5680 u109 109),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3489,Z6737,Z3489,Z3489⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1762,(R Z5242 u96 96),Z1762,Z1762⟩,⟨Z2613,(R Z5784 u117 117),Z2613,Z2613⟩,⟨Z3713,(R Z6882 u55 55),Z3713,Z3713⟩⟩,⟨⟨(R u90 Z908 90),(R Z4929 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1968,(R Z5433 u96 96),Z1968,Z1968⟩,⟨(R (R Z2876 u120 120) u127 127),Z6024,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3883,Z7146,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3903 u20 20) u84 84),(R Z7156 u99 99),(R u1 Z6 1)⟩,⟨Z932,(R Z4934 u120 120),Z932,Z932⟩,⟨Z1974,(R Z5438 u96 96),Z1974,Z1974⟩,⟨(R (R Z2902 u55 55) u64 64),Z6056,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4200,(R (R Z7524 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R Z5593 u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6484,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4524 u109 109),(R Z7757 u28 28),(R u1 Z405 1)⟩,⟨(R u63 Z1560 63),(R (R Z5151 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2414,Z5693,Z2414,Z2414⟩,⟨Z3503,Z6743,Z3503,Z3503⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1773,Z5249,Z1773,Z1773⟩,⟨(R Z2635 u55 55),(R (R Z5792 u109 109) u117 117),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3722,Z6896,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4038 u76 76) u120 120),Z7239,(R u65 Z28 65)⟩,⟨Z1047,(R Z4982 u96 96),Z1047,Z1047⟩,⟨(R Z2024 u99 99),Z5475,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2959 121),Z6152,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z293,Z4315,(R Z7613 u99 99),Z293⟩,⟨(R Z1256 u26 26),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2271 108),(R Z5615 u96 96),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3333,(R Z6557 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z473,Z4582,(R Z7798 u99 99),Z473⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5718,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3589,(R Z6808 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4831 u76 76) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1842 u44 44),Z5268,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2671,(R Z5823 u109 109),Z2671,Z2671⟩,⟨Z3764,Z6968,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4124 u20 20) u84 84),Z7267,(R u1 Z44 1)⟩,⟨Z1093,(R Z5008 u117 117),Z1093,Z1093⟩,⟨Z2071,(R Z5504 u117 117),Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6252,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4387,(R (R Z7690 u28 28) u99 99),(R u71 Z327 71)⟩,⟨Z1377,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1377,Z1377⟩,⟨(R Z2316 u61 61),(R (R Z5640 u96 96) u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3384,(R Z6628 u55 55),Z3384,Z3384⟩⟩,⟨⟨Z535,(R (R Z4636 u109 109) u117 117),(R Z7848 u55 55),Z535⟩,⟨Z1720,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1720,Z1720⟩,⟨(R u57 Z2518 57),Z5741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z6839 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R Z4881 u76 76) u109 109),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1893,(R Z5287 u109 109),Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),Z5855,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3827,(R Z6996 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4158 u20 20) u84 84) u109 109),Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5039 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z5534 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3115,(R Z6400 u55 55),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4455 u96 96) u117 117),(R Z7733 u28 28),(R u71 Z363 71)⟩,⟨(R Z1470 u61 61),(R (R Z5133 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2370,(R Z5664 u109 109),Z2370,Z2370⟩,⟨Z3439,Z6713,Z3439,Z3439⟩⟩,⟨⟨Z618,(R Z4724 u120 120),Z618,Z618⟩,⟨Z1751,Z5228,Z1751,Z1751⟩,⟨Z2593,(R (R Z5765 u109 109) u120 120),Z2593,Z2593⟩,⟨Z3672,Z6861,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4916 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1949,Z5419,Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z5980,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3868,Z7102,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3982 u76 76),(R Z7171 u55 55),(R u1 Z16 1)⟩,⟨Z958,(R Z4966 u96 96),Z958,Z958⟩,⟨(R u7 Z1981 7),Z5443,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),Z6080,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4214,(R Z7547 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1191,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1191,Z1191⟩,⟨Z2207,(R Z5601 u96 96),Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6496 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4543 u120 120),(R (R Z7768 u28 28) u55 55),(R u65 Z424 65)⟩,⟨Z1590,(R (R Z5155 u20 20) u84 84),Z1590,Z1590⟩,⟨Z2423,(R Z5698 u117 117),Z2423,Z2423⟩,⟨Z3521,Z6751,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z679 80),(R Z4778 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1791,Z5253,Z1791,Z1791⟩,⟨Z2652,(R Z5799 u120 120),Z2652,Z2652⟩,⟨Z3738,Z6909,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4072 u96 96),(R Z7248 u28 28),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z4986 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,(R Z5482 u109 109),Z2044,Z2044⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6184,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,Z4330,(R Z7622 u55 55),Z297⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5103 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u108 Z2279 108),(R (R Z5621 u96 96) u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3351,Z6572,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z485 90),Z4602,(R Z7807 u55 55),(R u90 Z485 90)⟩,⟨(R u1 Z1666 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R Z5725 u109 109),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3595,Z6815,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4850 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u108 Z1858 108),Z5272,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2678,(R (R Z5828 u109 109) u117 117),Z2678,Z2678⟩,⟨Z3780,(R Z6975 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4136 u20 20) u84 84),Z7278,(R u65 Z64 65)⟩,⟨Z1103,Z5015,Z1103,Z1103⟩,⟨(R Z2080 u120 120),(R Z5511 u96 96),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3058 121),(R Z6268 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4407 u117 117),Z7703,(R u71 Z331 71)⟩,⟨(R Z1388 u89 89),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2321 u61 61),(R (R (R Z5647 u96 96) u117 117) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R (R Z6652 u55 55) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z543 u76 76),(R Z4642 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1729,Z5212,Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z5748 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z6845 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5294 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2741 u55 55) u61 61),(R (R Z5863 u117 117) u120 120),(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,⟨Z3833,(R Z7009 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u20 20) u84 84),(R Z7343 u28 28),Z141⟩,⟨(R u7 Z1137 7),Z5045,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z5548 u120 120),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6420,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4472,(R Z7739 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z5138 u20 20) u84 84),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u126 Z2391 126),(R Z5668 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z6724 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z625,(R (R (R Z4753 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1755,(R Z5235 u96 96),Z1755,Z1755⟩,⟨Z2602,Z5772,Z2602,Z2602⟩,⟨Z3690,(R Z6867 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4922,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1956,(R Z5423 u109 109),Z1956,Z1956⟩,⟨(R u126 Z2816 126),Z5996,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3876,Z7126,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4006 u76 76),Z7182,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4970,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z5458,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6104,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,(R Z4221 u109 109),(R Z7588 u28 28),Z267⟩,⟨(R Z1203 u20 20),(R (R Z5090 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5606 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z6508 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z440,(R Z4560 u109 109),(R Z7775 u55 55),Z440⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5160 u20 20) u84 84),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5703 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3530,Z6759,Z3530,Z3530⟩⟩,⟨⟨Z685,(R (R Z4800 u76 76) u96 96),Z685,Z685⟩,⟨Z1822,Z5259,Z1822,Z1822⟩,⟨(R Z2662 u99 99),Z5805,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3755,Z6915,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4091 u109 109),(R Z7255 u28 28),(R u1 Z36 1)⟩,⟨Z1076,Z4991,Z1076,Z1076⟩,⟨Z2052,(R Z5490 u117 117),Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R Z6208 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4358 u120 120),Z7634,(R u71 Z318 71)⟩,⟨Z1355,(R (R (R Z5107 u20 20) u84 84) u109 109),Z1355,Z1355⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3359,Z6584,Z3359,Z3359⟩⟩,⟨⟨Z496,Z4614,(R Z7820 u99 99),Z496⟩,⟨(R u65 Z1692 65),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2495 80),(R (R Z5729 u109 109) u120 120),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3614,(R Z6822 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R Z4871 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u108 Z1862 108),(R Z5277 u109 109),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2695,(R (R Z5835 u109 109) u120 120),Z2695,Z2695⟩,⟨Z3801,Z6980,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4140 u20 20) u84 84) u96 96),(R Z7286 u55 55),(R u65 Z68 65)⟩,⟨Z1112,Z5023,Z1112,Z1112⟩,⟨(R u57 Z2086 57),(R Z5515 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6292 u55 55),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4431 u96 96),Z7710,(R u7 Z335 7)⟩,⟨(R Z1393 u89 89),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2356 62),Z5654,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,(R Z6672 u55 55),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4663 u120 120),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1739,(R Z5218 u117 117),Z1739,Z1739⟩,⟨Z2560,Z5755,Z2560,Z2560⟩,⟨Z3651,(R Z6849 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1926,Z5301,Z1926,Z1926⟩,⟨Z2772,Z5918,Z2772,Z2772⟩,⟨Z3858,(R Z7026 u55 55),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4174 u20 20) u84 84) u117 117),Z7365,Z163⟩,⟨(R u71 Z1158 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2161,(R Z5561 u109 109),Z2161,Z2161⟩,⟨(R u62 Z3193 62),Z6440,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z387,Z4491,(R Z7743 u28 28),Z387⟩,⟨(R u62 Z1509 62),(R (R Z5142 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z5675,Z2401,Z2401⟩,⟨Z3454,Z6731,Z3454,Z3454⟩⟩,⟨⟨Z646,(R (R (R Z4757 u20 20) u76 76) u84 84),Z646,Z646⟩,⟨Z1759,(R (R Z5239 u96 96) u109 109),Z1759,Z1759⟩,⟨(R Z2610 u122 122),(R Z5779 u117 117),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3708,Z6876,Z3708,Z3708⟩⟩,⟨⟨Z897,Z4926,Z897,Z897⟩,⟨Z1962,Z5429,Z1962,Z1962⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6008,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3880,(R Z7135 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4018 u76 76) u109 109),(R Z7220 u99 99),(R u65 Z24 65)⟩,⟨Z1038,Z4977,Z1038,Z1038⟩,⟨(R u71 Z2013 71),Z5467,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),Z6136,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z288,Z4236,(R Z7604 u55 55),Z288⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u108 Z2225 108),(R Z5611 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3322,(R Z6532 u55 55),Z3322,Z3322⟩⟩,⟨⟨Z462,(R Z4575 u117 117),Z7788,Z462⟩,⟨Z1608,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1608,Z1608⟩,⟨Z2456,Z5711,Z2456,Z2456⟩,⟨Z3555,(R Z6796 u28 28),Z3555,Z3555⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4823 u76 76) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1830,Z5263,Z1830,Z1830⟩,⟨Z2666,(R Z5818 u109 109),Z2666,Z2666⟩,⟨Z3759,(R Z6931 u55 55),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4111 u120 120),Z7262,(R u1 Z40 1)⟩,⟨Z1081,Z5002,Z1081,Z1081⟩,⟨Z2058,(R Z5495 u117 117),Z2058,Z2058⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6232 u55 55),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4372 u96 96),(R Z7659 u55 55),(R u71 Z322 71)⟩,⟨Z1373,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1373,Z1373⟩,⟨(R u108 (R Z2294 u76 76) 108),(R (R Z5634 u96 96) u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3376,(R Z6604 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z503,(R Z4627 u109 109),(R Z7830 u99 99),Z503⟩,⟨(R u65 Z1704 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2500 80),(R Z5735 u120 120),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3618,Z6833,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4876 u76 76) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,(R Z5282 u120 120),Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5848 u117 117),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3808,Z6990,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4150 u20 20) u84 84),Z7332,Z88⟩,⟨(R Z1123 u94 94),(R (R Z5033 u109 109) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),(R Z5519 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u108 Z3103 108),Z6368,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4439 u96 96) u109 109),(R Z7722 u55 55),(R u7 Z341 7)⟩,⟨Z1449,(R (R Z5129 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u62 Z2364 62),Z5658,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,(R Z6688 u55 55),Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z4683 u120 120),Z599,Z599⟩,⟨Z1744,Z5224,Z1744,Z1744⟩,⟨Z2584,Z5759,Z2584,Z2584⟩,⟨Z3663,(R Z6856 u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4912 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R (R Z5307 u117 117) u120 120),Z1937,Z1937⟩,⟨(R u62 Z2781 62),Z5960,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3862,Z7048,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4184 u20 20) u84 84),Z7503,(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2171,(R Z5588 u96 96),Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z6464,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4502 u120 120),(R (R Z7751 u28 28) u99 99),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),(R (R Z5146 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2409 63),(R (R Z5683 u109 109) u117 117),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3491,(R Z6738 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1763,(R (R Z5243 u96 96) u117 117),Z1763,Z1763⟩,⟨Z2623,(R Z5786 u120 120),Z2623,Z2623⟩,⟨Z3715,(R Z6883 u55 55),Z3715,Z3715⟩⟩,⟨⟨Z909,Z4930,Z909,Z909⟩,⟨Z1969,(R Z5434 u96 96),Z1969,Z1969⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6028 u55 55),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3884,Z7147,Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3939,Z7158,(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z4935,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1975,(R (R Z5439 u96 96) u117 117),Z1975,Z1975⟩,⟨(R Z2904 u64 64),Z6060,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4203 u96 96),Z7534,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,(R (R Z5594 u96 96) u117 117),Z2189,Z2189⟩,⟨(R u63 Z3230 63),Z6488,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4527,(R Z7761 u28 28),(R u65 Z415 65)⟩,⟨(R u63 Z1566 63),(R (R Z5152 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2415 63),(R Z5694 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,Z6745,Z3505,Z3505⟩⟩,⟨⟨(R Z676 u16 16),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1779,(R Z5250 u109 109),Z1779,Z1779⟩,⟨Z2640,(R (R Z5793 u109 109) u120 120),Z2640,Z2640⟩,⟨Z3733,Z6904,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u76 76),Z7243,(R u65 Z29 65)⟩,⟨Z1049,(R (R Z4983 u96 96) u109 109),Z1049,Z1049⟩,⟨Z2030,(R Z5478 u120 120),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6160,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z294,(R Z4319 u96 96),(R Z7615 u99 99),Z294⟩,⟨(R u90 Z1328 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2273 108),(R (R Z5617 u96 96) u109 109),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3335,(R Z6560 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u90 Z476 90),(R Z4590 u109 109),(R Z7800 u99 99),(R u90 Z476 90)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z5170 u20 20) u84 84) u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z5719,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3591,Z6810,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4834 u76 76) u96 96) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1844 u44 44),(R Z5269 u109 109),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2672,(R (R Z5824 u109 109) u117 117),Z2672,Z2672⟩,⟨Z3775,(R Z6972 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4130 u20 20) u84 84),(R Z7273 u99 99),(R u1 Z45 1)⟩,⟨Z1098,(R Z5009 u120 120),Z1098,Z1098⟩,⟨(R Z2077 u120 120),(R Z5506 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6256 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4390 u109 109),(R Z7695 u28 28),(R u71 Z328 71)⟩,⟨Z1384,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1384,Z1384⟩,⟨(R Z2318 u61 61),(R Z5641 u96 96),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3385,(R Z6632 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z538,(R (R Z4638 u109 109) u120 120),Z538,Z538⟩,⟨Z1723,Z5208,Z1723,Z1723⟩,⟨(R u57 Z2521 57),(R Z5743 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3635,(R Z6840 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4886 u76 76) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1919 u109 109),(R (R Z5288 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2729,(R (R Z5857 u117 117) u120 120),Z2729,Z2729⟩,⟨Z3829,(R Z6999 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7338,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5542,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u108 Z3116 108),Z6404,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4456 u96 96) u117 117),(R (R Z7734 u28 28) u99 99),(R u71 Z364 71)⟩,⟨(R Z1471 u61 61),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2386 126),Z5665,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z6715,Z3441,Z3441⟩⟩,⟨⟨Z620,(R (R (R Z4733 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨Z1752,(R Z5231 u117 117),Z1752,Z1752⟩,⟨Z2596,(R Z5766 u109 109),Z2596,Z2596⟩,⟨Z3675,(R Z6862 u55 55),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1950,Z5420,Z1950,Z1950⟩,⟨(R u62 Z2790 62),Z5984,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,Z7104,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3983 u76 76),Z7175,(R u1 Z17 1)⟩,⟨Z961,Z4967,Z961,Z961⟩,⟨(R u7 Z1984 7),(R Z5446 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2937 57),Z6084,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4215,(R Z7550 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,(R (R Z5071 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2208,(R Z5602 u96 96),Z2208,Z2208⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6497,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4546,(R Z7769 u99 99),(R u65 Z428 65)⟩,⟨Z1591,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1591,Z1591⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5699 u120 120),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3524,(R Z6754 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4780 u76 76) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1818,(R Z5254 u117 117),Z1818,Z1818⟩,⟨Z2657,Z5800,Z2657,Z2657⟩,⟨Z3739,(R Z6910 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R Z7249 u28 28),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),(R (R Z4987 u96 96) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2047,(R (R Z5484 u109 109) u117 117),Z2047,Z2047⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6188,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z298,Z4334,Z7624,Z298⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5104 u20 20) u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u108 Z2280 108),(R Z5623 u96 96),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3352,(R Z6576 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z486 90),(R Z4607 u117 117),Z7809,(R u90 Z486 90)⟩,⟨(R u1 Z1668 1),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2489 80),(R Z5726 u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3596,Z6816,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4853 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u108 Z1859 108),(R Z5273 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2680,(R (R Z5829 u109 109) u120 120),Z2680,Z2680⟩,⟨Z3782,Z6976,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4137 u20 20) u84 84) u96 96),Z7280,(R u65 Z65 65)⟩,⟨Z1105,(R Z5017 u117 117),Z1105,Z1105⟩,⟨(R Z2081 u120 120),(R Z5512 u96 96),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),Z6272,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4408 u117 117),(R Z7704 u55 55),(R u71 Z332 71)⟩,⟨(R Z1389 u89 89),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2348,(R (R Z5648 u96 96) u117 117),Z2348,Z2348⟩,⟨Z3412,Z6656,Z3412,Z3412⟩⟩,⟨⟨(R Z544 u76 76),(R Z4658 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1732,Z5213,Z1732,Z1732⟩,⟨(R u121 Z2547 121),(R Z5750 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z6846 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R Z4904 u20 20) u84 84),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5295 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z5866 u120 120),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,⟨Z3835,Z7010,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4170 u20 20) u84 84),(R Z7356 u28 28),Z156⟩,⟨(R u7 Z1141 7),(R Z5048 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u44 44),(R Z5551 u109 109),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3190 62),(R Z6424 u99 99),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4475,(R (R Z7740 u28 28) u55 55),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1497 u94 94),(R (R Z5139 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2393 126),Z5670,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,Z6725,Z3449,Z3449⟩⟩,⟨⟨Z626,(R (R (R Z4754 u20 20) u76 76) u84 84),Z626,Z626⟩,⟨Z1756,(R Z5236 u96 96),Z1756,Z1756⟩,⟨Z2605,(R Z5775 u117 117),Z2605,Z2605⟩,⟨Z3691,Z6869,Z3691,Z3691⟩⟩,⟨⟨(R Z887 u20 20),Z4923,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,Z5424,Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6000,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,(R Z7128 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u76 76),Z7183,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),Z4973,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),Z5462,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z6120,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,(R Z4223 u109 109),(R (R Z7590 u28 28) u99 99),Z268⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5091 u20 20) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2213 u44 44),(R Z5608 u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,Z6512,Z3318,Z3318⟩⟩,⟨⟨Z444,Z4566,(R Z7777 u99 99),Z444⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R Z5161 u20 20) u84 84) u117 117),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2452 u127 127),(R Z5705 u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3531,Z6762,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z689 80),(R Z4801 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1824,(R Z5260 u109 109),Z1824,Z1824⟩,⟨(R Z2663 u99 99),Z5809,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3756,Z6920,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4099,(R (R Z7256 u28 28) u55 55),(R u1 Z37 1)⟩,⟨Z1077,Z4992,Z1077,Z1077⟩,⟨Z2054,(R Z5491 u120 120),Z2054,Z2054⟩,⟨(R u57 Z3021 57),Z6212,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4359 u120 120),Z7641,(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5108 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R (R Z5629 u96 96) u109 109) u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3372,Z6592,Z3372,Z3372⟩⟩,⟨⟨Z497,(R Z4623 u109 109),(R Z7824 u99 99),Z497⟩,⟨(R u65 Z1694 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2497 108),(R Z5730 u109 109),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3615,Z6827,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4872 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1863,Z5278,Z1863,Z1863⟩,⟨Z2700,(R Z5840 u120 120),Z2700,Z2700⟩,⟨Z3803,(R Z6981 u55 55),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4142 u20 20) u84 84),(R Z7291 u55 55),(R u65 Z69 65)⟩,⟨Z1114,(R Z5025 u117 117),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z5516 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6352,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4432 u96 96),(R Z7713 u99 99),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),(R Z5655 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6680,Z3425,Z3425⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4678 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1740,(R Z5219 u120 120),Z1740,Z1740⟩,⟨Z2576,Z5756,Z2576,Z2576⟩,⟨Z3656,Z6851,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4909 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,(R Z5303 u117 117),Z1928,Z1928⟩,⟨(R u62 Z2774 62),(R Z5926 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3859,(R Z7030 u55 55),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4180 u20 20) u84 84) u120 120),Z7367,(R Z164 u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2162 u44 44),(R (R Z5562 u109 109) u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6448 u55 55),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R Z7746 u28 28),(R u1 Z389 1)⟩,⟨(R u62 Z1510 62),(R (R Z5143 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,(R Z5676 u117 117),Z2402,Z2402⟩,⟨Z3456,Z6734,Z3456,Z3456⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4758 u20 20) u76 76) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1760,(R Z5240 u96 96),Z1760,Z1760⟩,⟨(R Z2611 u122 122),(R Z5780 u120 120),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3710,(R Z6877 u55 55),Z3710,Z3710⟩⟩,⟨⟨(R u90 Z899 90),Z4927,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1963,(R Z5431 u96 96),Z1963,Z1963⟩,⟨(R (R Z2874 u117 117) u120 120),Z6012,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3881,Z7140,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u76 76),Z7222,(R u65 Z25 65)⟩,⟨Z1041,(R Z4979 u96 96),Z1041,Z1041⟩,⟨(R u71 Z2018 71),(R Z5470 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6144 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,(R Z4239 u117 117),(R Z7605 u99 99),Z289⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5095 u20 20) u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2241 u99 99),(R Z5612 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3323,(R Z6533 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z464 u26 26),(R Z4579 u120 120),Z7789,(R Z464 u26 26)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5714 u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3559,Z6798,Z3559,Z3559⟩⟩,⟨⟨Z705,(R (R Z4826 u76 76) u96 96),Z705,Z705⟩,⟨Z1831,(R Z5264 u117 117),Z1831,Z1831⟩,⟨Z2667,(R (R Z5819 u109 109) u117 117),Z2667,Z2667⟩,⟨Z3760,Z6950,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4121 u20 20) u84 84),Z7263,(R u1 Z41 1)⟩,⟨Z1082,Z5003,Z1082,Z1082⟩,⟨Z2061,(R Z5496 u120 120),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6240,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4376,(R Z7660 u99 99),(R u71 Z324 71)⟩,⟨Z1374,(R (R (R Z5112 u20 20) u84 84) u120 120),Z1374,Z1374⟩,⟨Z2297,(R (R Z5635 u96 96) u120 120),Z2297,Z2297⟩,⟨Z3378,Z6609,Z3378,Z3378⟩⟩,⟨⟨Z514,(R Z4628 u109 109),(R (R Z7831 u55 55) u99 99),Z514⟩,⟨(R Z1706 u99 99),(R (R Z5185 u20 20) u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2507,Z5736,Z2507,Z2507⟩,⟨Z3619,Z6834,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4877 u76 76) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1879,Z5283,Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5850 u120 120),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3809,(R Z6991 u55 55),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4151 u20 20) u84 84),Z7334,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5034 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5524 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3106,Z6380,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4440 u96 96) u109 109),(R Z7726 u55 55),(R u7 Z344 7)⟩,⟨Z1458,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1458,Z1458⟩,⟨(R u62 Z2365 62),(R Z5659 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3433,(R Z6705 u55 55),Z3433,Z3433⟩⟩,⟨⟨Z609,Z4702,Z609,Z609⟩,⟨Z1746,Z5225,Z1746,Z1746⟩,⟨Z2585,(R Z5761 u109 109),Z2585,Z2585⟩,⟨Z3665,Z6857,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1945,(R Z5308 u117 117),Z1945,Z1945⟩,⟨(R u62 Z2783 62),Z5964,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3863,(R Z7088 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4194,Z7510,(R Z190 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2173 108),(R Z5589 u96 96),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3201 126),(R Z6468 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4516,(R (R Z7752 u28 28) u99 99),(R u1 Z401 1)⟩,⟨Z1553,(R (R Z5148 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u63 Z2411 63),(R (R Z5684 u109 109) u120 120),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,Z6740,Z3498,Z3498⟩⟩,⟨⟨Z652,(R (R (R Z4762 u20 20) u76 76) u84 84),Z652,Z652⟩,⟨Z1764,(R (R Z5244 u96 96) u120 120),Z1764,Z1764⟩,⟨Z2629,(R Z5789 u109 109),Z2629,Z2629⟩,⟨Z3716,Z6893,Z3716,Z3716⟩⟩,⟨⟨(R u90 Z910 90),Z4931,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1971,(R (R Z5435 u96 96) u109 109),Z1971,Z1971⟩,⟨Z2897,Z6040,Z2897,Z2897⟩,⟨Z3885,(R Z7152 u99 99),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7164,(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z4960,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1976,(R (R Z5440 u96 96) u120 120),Z1976,Z1976⟩,⟨(R u57 Z2933 57),Z6068,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4204 u96 96),(R Z7539 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R (R Z5068 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2200,(R (R Z5595 u96 96) u120 120),Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6492 u55 55),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4539 u117 117),(R (R Z7762 u28 28) u55 55),(R u65 Z418 65)⟩,⟨(R u63 Z1568 63),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2417 63),(R Z5695 u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3517,Z6746,Z3517,Z3517⟩⟩,⟨⟨Z677,(R Z4772 u76 76),Z677,Z677⟩,⟨Z1787,Z5251,Z1787,Z1787⟩,⟨Z2643,(R Z5794 u109 109),Z2643,Z2643⟩,⟨Z3735,Z6905,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4063,Z7246,(R u65 Z30 65)⟩,⟨Z1051,(R Z4984 u96 96),Z1051,Z1051⟩,⟨Z2041,Z5479,Z2041,Z2041⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R Z6168 u55 55),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨Z295,Z4322,(R Z7616 u99 99),Z295⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5100 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u108 Z2274 108),(R Z5618 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3337,(R Z6564 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z483 90),Z4595,(R Z7801 u99 99),(R u90 Z483 90)⟩,⟨Z1659,(R (R Z5172 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u108 Z2485 108),(R Z5721 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3593,(R Z6811 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z4840 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 Z1855 108),Z5270,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2674,(R (R Z5825 u109 109) u120 120),Z2674,Z2674⟩,⟨Z3776,Z6973,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4131 u20 20) u84 84),(R Z7275 u99 99),(R u65 Z62 65)⟩,⟨Z1100,Z5010,Z1100,Z1100⟩,⟨Z2078,(R Z5509 u96 96),Z2078,Z2078⟩,⟨(R u121 Z3047 121),Z6260,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4391 u109 109),Z7699,(R u71 Z329 71)⟩,⟨Z1386,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1386,Z1386⟩,⟨(R Z2319 u61 61),(R (R Z5643 u96 96) u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3386,(R Z6636 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4639 u109 109) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1724,(R Z5209 u96 96),Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R Z5744 u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R (R Z6841 u28 28) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R Z4890 u76 76) u117 117),(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨(R Z1920 u117 117),(R (R Z5289 u109 109) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2738,(R Z5858 u117 117),Z2738,Z2738⟩,⟨Z3830,Z7003,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4162 u20 20) u84 84),Z7341,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z5042,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),Z5545,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u108 Z3117 108),Z6408,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4459 u96 96) u120 120),(R Z7736 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1487,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z5666,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z6721 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z621,(R (R Z4748 u76 76) u120 120),Z621,Z621⟩,⟨Z1753,(R Z5232 u120 120),Z1753,Z1753⟩,⟨Z2598,(R Z5770 u117 117),Z2598,Z2598⟩,⟨Z3677,(R Z6864 u99 99),Z3677,Z3677⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1951,Z5421,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z5988,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3874,(R Z7121 u99 99),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3990 u76 76),Z7179,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4968,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5456 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6092,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4218,(R Z7566 u55 55),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1198,(R (R Z5088 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2209,(R (R Z5604 u96 96) u117 117),Z2209,Z2209⟩,⟨(R u126 Z3302 126),Z6500,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4554,Z7771,(R u65 Z431 65)⟩,⟨(R Z1600 u96 96),(R (R Z5158 u20 20) u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2449 u109 109),Z5700,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3527,Z6756,Z3527,Z3527⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4781 u76 76) u120 120),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1819,(R Z5255 u120 120),Z1819,Z1819⟩,⟨(R Z2660 u99 99),(R Z5803 u117 117),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3741,Z6911,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R (R Z7250 u28 28) u99 99),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R (R Z4988 u96 96) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2049,(R Z5486 u109 109),Z2049,Z2049⟩,⟨Z3018,Z6192,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z308 7),(R Z4339 u109 109),Z7625,(R u7 Z308 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5105 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2282 108),(R (R Z5625 u96 96) u109 109),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3353,Z6580,Z3353,Z3353⟩⟩,⟨⟨(R Z488 u76 76),(R Z4610 u120 120),Z7810,(R Z488 u76 76)⟩,⟨(R u1 Z1669 1),(R (R Z5176 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 Z2491 108),(R Z5727 u109 109),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3611,Z6818,Z3611,Z3611⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4862 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1860,(R Z5274 u120 120),Z1860,Z1860⟩,⟨Z2683,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2683,Z2683⟩,⟨Z3784,Z6977,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7284,(R u65 Z66 65)⟩,⟨Z1108,(R Z5018 u120 120),Z1108,Z1108⟩,⟨(R Z2082 u120 120),(R (R Z5513 u96 96) u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3060 121),Z6276,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4411 u120 120),(R Z7705 u99 99),(R u71 Z333 71)⟩,⟨(R Z1390 u89 89),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u62 Z2351 62),(R (R Z5650 u96 96) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z6661,Z3413,Z3413⟩⟩,⟨⟨Z545,(R Z4659 u117 117),Z545,Z545⟩,⟨Z1734,Z5215,Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z5753 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R (R Z6847 u28 28) u55 55),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4906 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R Z5299 u117 117),Z1924,Z1924⟩,⟨(R Z2744 u61 61),(R (R Z5869 u117 117) u120 120),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3837,(R Z7016 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4171 u20 20) u84 84),(R Z7360 u28 28),Z159⟩,⟨(R u7 Z1143 7),(R (R Z5051 u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u44 44),Z5557,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3191 62),Z6428,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4484 u109 109),(R (R Z7741 u28 28) u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R u126 Z2394 126),(R Z5672 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z6726,Z3451,Z3451⟩⟩,⟨⟨Z628,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z628,Z628⟩,⟨Z1757,(R Z5237 u96 96),Z1757,Z1757⟩,⟨(R Z2607 u122 122),(R Z5776 u120 120),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3696,Z6872,Z3696,Z3696⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4924 u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1960,Z5426,Z1960,Z1960⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6001 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3878,(R (R Z7130 u28 28) u99 99),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4013 u76 76),Z7185,(R u65 Z22 65)⟩,⟨Z1023,(R Z4975 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R Z5465 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6124,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z269,Z4227,(R Z7595 u28 28),Z269⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5092 u20 20) u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2219 108),(R (R Z5609 u96 96) u109 109),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3319,Z6516,Z3319,Z3319⟩⟩,⟨⟨Z453,Z4568,(R Z7780 u99 99),Z453⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5709 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3534,(R Z6772 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4809 u76 76) u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1825,Z5261,Z1825,Z1825⟩,⟨(R Z2664 u99 99),(R Z5812 u117 117),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3757,Z6924,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,Z7257,(R u1 Z38 1)⟩,⟨Z1078,(R Z4994 u109 109),Z1078,Z1078⟩,⟨Z2055,Z5492,Z2055,Z2055⟩,⟨(R u57 Z3022 57),Z6216,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4362,(R Z7650 u28 28),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R (R Z5109 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R (R Z5630 u96 96) u109 109),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3373,Z6596,Z3373,Z3373⟩⟩,⟨⟨Z499,(R Z4625 u109 109),(R Z7825 u99 99),Z499⟩,⟨(R u65 Z1695 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z5732,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3616,Z6831,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4873 u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1864 108),Z5279,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2706,Z5841,Z2706,Z2706⟩,⟨Z3805,Z6983,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4144 u20 20) u84 84),(R Z7292 u55 55),(R u65 Z70 65)⟩,⟨Z1115,Z5027,Z1115,Z1115⟩,⟨(R u57 Z2095 57),(R (R Z5517 u96 96) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6356,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u96 96),(R Z7716 u99 99),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5127 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u62 Z2360 62),Z5656,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6684,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4679 u117 117),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1741,Z5220,Z1741,Z1741⟩,⟨Z2581,(R Z5757 u117 117),Z2581,Z2581⟩,⟨Z3658,Z6854,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4910 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,(R Z5304 u120 120),Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R Z5950 u55 55),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,(R Z7036 u55 55),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4182 u20 20) u84 84),Z7372,(R Z166 u20 20)⟩,⟨(R u71 Z1163 71),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2164 108),(R (R Z5563 u109 109) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3195 126),Z6452,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4499 u117 117),(R (R Z7747 u28 28) u55 55),(R u1 Z392 1)⟩,⟨(R u62 Z1515 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2404 63),(R Z5677 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1761,(R Z5241 u96 96),Z1761,Z1761⟩,⟨(R Z2612 u122 122),(R (R Z5783 u117 117) u120 120),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3712,Z6881,Z3712,Z3712⟩⟩,⟨⟨(R u90 Z907 90),Z4928,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1966,(R Z5432 u96 96),Z1966,Z1966⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6020,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3882,(R Z7145 u99 99),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u76 76),Z7224,(R u65 Z26 65)⟩,⟨Z1044,(R Z4980 u96 96),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5473 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6148,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z291,(R Z4240 u117 117),Z7607,Z291⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5096 u20 20) u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2269 108),(R (R Z5613 u96 96) u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3326,(R (R Z6544 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z465 u26 26),(R Z4580 u120 120),(R Z7790 u55 55),(R Z465 u26 26)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5167 u20 20) u84 84) u109 109),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z5715,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3572,Z6806,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4828 u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R Z5265 u120 120),Z1834,Z1834⟩,⟨Z2668,(R (R Z5820 u109 109) u120 120),Z2668,Z2668⟩,⟨Z3762,Z6957,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4122 u20 20) u84 84),(R Z7265 u99 99),(R u1 Z42 1)⟩,⟨Z1087,(R Z5004 u109 109),Z1087,Z1087⟩,⟨Z2067,Z5497,Z2067,Z2067⟩,⟨(R u57 Z3032 57),Z6244,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4384,(R Z7677 u55 55),(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5113 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2306,(R Z5636 u96 96),Z2306,Z2306⟩,⟨Z3380,Z6612,Z3380,Z3380⟩⟩,⟨⟨Z515,(R Z4630 u109 109),(R (R Z7832 u55 55) u99 99),Z515⟩,⟨Z1712,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z5739 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6836,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1885,(R Z5285 u109 109),Z1885,Z1885⟩,⟨(R Z2716 u84 84),(R Z5853 u117 117),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3823,(R Z6993 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4154 u20 20) u84 84),Z7335,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),Z5036,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),Z5527,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3107 108),Z6384,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4443 u96 96),(R Z7731 u55 55),(R u71 Z361 71)⟩,⟨Z1461,(R (R Z5131 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z5661,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3434,(R Z6708 u55 55),Z3434,Z3434⟩⟩,⟨⟨Z612,(R (R Z4711 u117 117) u120 120),Z612,Z612⟩,⟨Z1749,Z5226,Z1749,Z1749⟩,⟨Z2586,(R Z5762 u109 109),Z2586,Z2586⟩,⟨Z3670,Z6858,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4914 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1947,(R Z5310 u120 120),Z1947,Z1947⟩,⟨(R u62 Z2786 62),Z5968,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3864,Z7090,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4197,Z7513,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5064 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2175 108),(R (R Z5590 u96 96) u109 109),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3202 126),Z6472,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4518,(R (R (R Z7753 u28 28) u55 55) u99 99),(R u1 Z402 1)⟩,⟨Z1554,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1554,Z1554⟩,⟨Z2412,(R Z5689 u117 117),Z2412,Z2412⟩,⟨Z3500,(R Z6741 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R (R Z4763 u20 20) u76 76) u84 84),Z657,Z657⟩,⟨Z1768,(R Z5245 u96 96),Z1768,Z1768⟩,⟨Z2633,(R Z5790 u109 109),Z2633,Z2633⟩,⟨Z3718,(R Z6894 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R Z913 u84 84),Z4932,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1972,(R Z5436 u96 96),Z1972,Z1972⟩,⟨(R (R Z2899 u55 55) u64 64),Z6048,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩,⟨Z3886,(R Z7153 u99 99),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34286 ok34286)
