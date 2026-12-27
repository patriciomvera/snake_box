import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s17667 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080983764853276730) (lf 155653) (lf 155653)) (node (lf 12819284142) (lf 7305649324896429572116) (lf 12819284142) (lf 12819284142)) (lf 136905372803303) (lf 94567328481308)) (node (node (lf 80999653353768227677749252) (lf 8634112174264247173210) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 981897982089117834) (lf 12752044070) (lf 981897982089117834) (lf 981897982089117834)) (lf 974931) (lf 117657073008712)) (node (node (lf 33537051025429) (lf 16845717546) (lf 33537051025429) (lf 33537051025429)) (node (lf 102762974726248130400632852) (lf 122059347443786) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195139) (lf 117653516009500)) (node (node (lf 97318390243469) (lf 7969759126551875895304) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 3391829) (lf 136347495694376))) (node (node (node (lf 1335435) (lf 1117009263874179144) (lf 1335435) (lf 1335435)) (node (lf 14161633475) (lf 7674728321559367811092) (lf 14161633475) (lf 14161633475)) (lf 9224444022773874507946) (lf 117656804573224)) (node (node (lf 1140957193) (lf 1130496974085505032) (lf 1140957193) (lf 1140957193)) (node (lf 6376005711) (lf 8191237165519779430438) (lf 6376005711) (lf 6376005711)) (lf 991349) (lf 1035944471588290644)) (node (node (lf 12013854883) (lf 138004279984176) (lf 12013854883) (lf 12013854883)) (node (lf 122610110881991) (lf 1044949475913236548) (lf 122610110881991) (lf 122610110881991)) (lf 3211535) (lf 1053958868151468060)) (node (node (lf 12819243183) (lf 909831587460890632) (lf 12819243183) (lf 12819243183)) (lf 6913040483) (lf 3514795) (lf 963864884029227052))) (node (node (node (lf 10000375941) (lf 136347495694408) (lf 10000375941) (lf 10000375941)) (node (lf 56630687899719) (lf 91269800181786) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058063) (lf 1053936880133685292)) (node (node (lf 1243008891726479364) (lf 1130534357749841932) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16040714439) (lf 108863462883376) (lf 16040714439) (lf 16040714439)) (lf 16712130743) (lf 125353654517856)) (node (node (lf 88858040197222780681601030) (lf 138004682752110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 66526426882121) (lf 3211559) (lf 954857684640038952)) (node (node (lf 11879702701) (lf 1044949471886704648) (lf 11879702701) (lf 11879702701)) (lf 128108474425541) (lf 3441009) (lf 954863182198407222))) (node (node (node (lf 40134926016521) (lf 9150639019429028773972) (lf 40134926016521) (lf 40134926016521)) (node (lf 48933166964805) (lf 7674638258362913259556) (lf 48933166964805) (lf 48933166964805)) (lf 132507192074417) (lf 1080963975456096310)) (node (node (lf 1777815) (lf 138001461313572) (lf 1777815) (lf 1777815)) (node (lf 1728595) (lf 15973466222) (lf 1728595) (lf 1728595)) (lf 761917) (lf 94560953106460)) (node (node (lf 90068884478223274941366282) (lf 81372987424776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224371956933029675162) (lf 3359035) (lf 136347495497768)) (node (node (lf 1396180759362289702) (lf 7969759128750899150860) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 135805726957799) (lf 3219847) (lf 9150639002936354357302)))) (node (node (node (node (lf 548883) (lf 1117018059967332410) (lf 548883) (lf 548883)) (node (lf 17181425840) (lf 7674593213570546450452) (lf 17181425840) (lf 17181425840)) (lf 136355080093924) (lf 9328721948)) (node (node (lf 11543879818) (lf 9150666044325327929434) (lf 11543879818) (lf 11543879818)) (node (lf 8634058124478159274122) (lf 114360350015526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13651122103079349665842) (lf 125353386082376)) (node (node (lf 2080595991) (lf 1130517867088445482) (lf 2080595991) (lf 2080595991)) (node (lf 121510599237781) (lf 15570960464) (lf 121510599237781) (lf 121510599237781)) (lf 3318163) (lf 128649974464540)) (node (node (lf 1062946280693907596) (lf 7969786148149640167432) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6376087639) (lf 3359063) (lf 1080992560946429992))) (node (node (node (lf 1597603) (lf 1053959967663112264) (lf 1597603) (lf 1597603)) (node (lf 5704851525) (lf 8191291198819703324692) (lf 5704851525) (lf 5704851525)) (lf 16175177957) (lf 128652189450280)) (node (node (lf 5436219409) (lf 1130517864806744072) (lf 5436219409) (lf 5436219409)) (node (lf 7449731147) (lf 96768432144426) (lf 7449731147) (lf 7449731147)) (lf 991351) (lf 1117009265149542484)) (node (node (lf 1351717) (lf 16845979722) (lf 1351717) (lf 1351717)) (node (lf 9076798002144061571270) (lf 1044953874094030918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773) (lf 1026938369496236060)) (node (node (lf 16040452267) (lf 7453367386077380771848) (lf 16040452267) (lf 16040452267)) (lf 15772459235) (lf 3457381) (lf 7896161321232462676012))) (node (node (node (lf 13221666949) (lf 1117019159478976584) (lf 13221666949) (lf 13221666949)) (node (lf 98531217821735768226848774) (lf 8781415875692177211418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1080995317913796814) (lf 100064618414134)) (node (node (lf 14295408787) (lf 16845553686) (lf 14295408787) (lf 14295408787)) (node (lf 62128917192783) (lf 15570698288) (lf 62128917192783) (lf 62128917192783)) (lf 2039929) (lf 131950455947360)) (node (node (lf 819750800901554310) (lf 1130534361642156102) (lf 819750800901554310) (lf 819750800901554310)) (lf 66526963769417) (lf 3522857) (lf 100060390408232)) (node (node (lf 1466419) (lf 81373255860236) (lf 1466419) (lf 1466419)) (lf 128108474179749) (lf 3391859) (lf 1053942375476953142))) (node (node (node (lf 9740205152083120300038) (lf 8855419057754612645974) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 48933166964745) (lf 111061680865316) (lf 48933166964745) (lf 48933166964745)) (lf 132507057660081) (lf 116557561364538)) (node (node (lf 1777801) (lf 1130534359360454692) (lf 1777801) (lf 1777801)) (node (lf 14430150867) (lf 118760409858116) (lf 14430150867) (lf 14430150867)) (lf 2105581) (lf 6442778652)) (node (node (lf 1053936882281627786) (lf 855766401699463176) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1810525) (lf 3547567) (lf 117654187327528)) (node (node (lf 105015642742935) (lf 8781442889593360089100) (lf 105015642742935) (lf 105015642742935)) (lf 128108608413863) (lf 3441021) (lf 6443040826)))) (node (node (node (node (lf 1138821) (lf 1080992560946430010) (lf 1138821) (lf 1138821)) (node (lf 5570617411) (lf 12751896596) (lf 5570617411) (lf 5570617411)) (lf 61030076801067) (lf 9060483100)) (node (node (lf 647215) (lf 1117021358502264928) (lf 647215) (lf 647215)) (node (lf 5436383245) (lf 130853024677926) (lf 5436383245) (lf 5436383245)) (lf 2023603) (lf 136348502523976)) (node (node (lf 2617548835) (lf 16845766704) (lf 2617548835) (lf 2617548835)) (node (lf 990909030104334484) (lf 130856380121176) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761) (lf 119852807815196)) (node (node (lf 3288719403) (lf 111059801817096) (lf 3288719403) (lf 3288719403)) (lf 14967062734) (lf 3391835) (lf 954857684640153644))) (node (node (node (lf 1409359877) (lf 1026940568519524424) (lf 1409359877) (lf 1409359877)) (node (lf 125908377182403) (lf 7231871356900223533078) (lf 125908377182403) (lf 125908377182403)) (lf 62129856929895) (lf 94567328596012)) (node (node (lf 1812127763) (lf 1130494775330652172) (lf 1812127763) (lf 1812127763)) (node (lf 14027448523) (lf 114360618450986) (lf 14027448523) (lf 14027448523)) (lf 974951) (lf 1035945571099918422)) (node (node (lf 15369281699) (lf 15972868206) (lf 15369281699) (lf 15369281699)) (node (lf 9076798002144061472918) (lf 1044957172897398858) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927) (lf 126450683084828)) (node (node (lf 8781505959783715651750) (lf 1044942874816839688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15504007363) (lf 3539303) (lf 8486484153190006341676))) (node (node (node (lf 188423) (lf 963886874932985940) (lf 188423) (lf 188423)) (node (lf 127008023044291) (lf 118757591285786) (lf 127008023044291) (lf 127008023044291)) (lf 1080995317645164718) (lf 963870384875814966)) (node (node (lf 1237015) (lf 1130525562327777302) (lf 1237015) (lf 1237015)) (node (lf 62128917192777) (lf 7969930285327948841008) (lf 62128917192777) (lf 62128917192777)) (lf 206716307144792) (lf 1035953267949748324)) (node (node (lf 22542605918217) (lf 1130525566220091472) (lf 22542605918217) (lf 22542605918217)) (lf 16711885013) (lf 3309867) (lf 136347495383080)) (node (node (lf 1466515) (lf 91268860657676) (lf 1466515) (lf 1466515)) (lf 1062975421309026468) (lf 3375481) (lf 9150539923744552026166))) (node (node (node (lf 352267) (lf 1080981565830070358) (lf 352267) (lf 352267)) (node (lf 48933703852041) (lf 8781623046772594769956) (lf 48933703852041) (lf 48933703852041)) (lf 141303419117745) (lf 125353654517818)) (node (node (lf 50031738724379) (lf 138001461329958) (lf 50031738724379) (lf 50031738724379)) (node (lf 14698602707) (lf 111063962566726) (lf 14698602707) (lf 14698602707)) (lf 210014640652382) (lf 954857684640038940)) (node (node (lf 26941055131661) (lf 91268592222216) (lf 26941055131661) (lf 26941055131661)) (lf 6510321749) (lf 3342663) (lf 1026940568519524392)) (node (node (lf 33539064422427) (lf 114358605185036) (lf 33539064422427) (lf 33539064422427)) (lf 131407143297191) (lf 3359103) (lf 136347495497786)))) (node (node (node (node (lf 1204359) (lf 1026937269984591944) (lf 1204359) (lf 1204359)) (node (lf 15235326147) (lf 118757188632596) (lf 15235326147) (lf 15235326147)) (lf 9224444023324234498250) (lf 136348770959388)) (node (node (lf 1433735) (lf 9150639029324633423974) (lf 1433735) (lf 1433735)) (node (lf 1495245659191148556) (lf 1071961176059789350) (lf 1495245659191148556) (lf 1495245659191148556)) (lf 1859795) (lf 981901276328181844)) (node (node (lf 11476967587) (lf 1130514568956166192) (lf 11476967587) (lf 11476967587)) (node (lf 48934106488855) (lf 7674737355146901635140) (lf 48934106488855) (lf 48934106488855)) (lf 3178765) (lf 131948912115740)) (node (node (lf 7449468971) (lf 15570370568) (lf 7449468971) (lf 7449468971)) (lf 1585320401457348696) (lf 3318163) (lf 1026915279751823404))) (node (node (node (lf 2483200005) (lf 125351037239368) (lf 2483200005) (lf 2483200005)) (node (lf 1026937276495052932) (lf 114359276273686) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110620845065368920025317422) (lf 981879286095626284)) (node (node (lf 12013723795) (lf 16845471756) (lf 12013723795) (lf 12013723795)) (node (lf 13893198023) (lf 1071961176328224810) (lf 13893198023) (lf 13893198023)) (lf 7986798647) (lf 119856096346202)) (node (node (lf 1026915284114751620) (lf 138002266832970) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 48934106603593) (lf 3522845) (lf 1080989262411497500)) (node (node (lf 91882494582086001678942224) (lf 1044943974328483848) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1876069) (lf 3162479) (lf 963870381587251254))) (node (node (node (lf 1237127) (lf 9150548947436481200212) (lf 1237127) (lf 1237127)) (node (lf 1035945575395639430) (lf 7674728324857902694426) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 202317723713616) (lf 100064887046198)) (node (node (lf 963870385950048390) (lf 16845586458) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16107839694) (lf 13960200272) (lf 16107839694) (lf 16107839694)) (lf 140754200477912) (lf 1080990363735162982)) (node (node (lf 1400875) (lf 7231754255613330292744) (lf 1400875) (lf 1400875)) (lf 52232909840411) (lf 3309873) (lf 125351037042728)) (node (node (lf 1458340) (lf 93467883945996) (lf 1458340) (lf 1458340)) (lf 13208400242012121219142) (lf 3473785) (lf 981884780768084022))) (node (node (node (lf 1400971) (lf 1026940568519573594) (lf 1400971) (lf 1400971)) (node (lf 7181393995) (lf 96768163708966) (lf 7181393995) (lf 7181393995)) (lf 9445818464106941382832) (lf 136348770959418)) (node (node (lf 10403070090) (lf 1130517866820010022) (lf 10403070090) (lf 10403070090)) (node (lf 14698569875) (lf 15570878534) (lf 14698569875) (lf 14698569875)) (lf 2105593) (lf 100060390408220)) (node (node (lf 11068316686594672459788) (lf 8191102041038283653128) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 6241820701) (lf 3457357) (lf 125351037239336)) (node (node (lf 4094124077) (lf 130851279847436) (lf 4094124077) (lf 4094124077)) (lf 9076843046387410583718) (lf 3473791) (lf 1117010363385823290))))) (node (node (node (node (node (lf 286725) (lf 1117012562409111610) (lf 286725) (lf 286725)) (node (lf 1564849) (lf 7674584206371291693076) (lf 1564849) (lf 1564849)) (lf 136905372803301) (lf 100064886702108)) (node (node (lf 94567463469188) (lf 8855473103149164445786) (lf 94567463469188) (lf 94567463469188)) (node (lf 1053955576127045770) (lf 107763280150566) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 811091) (lf 119856096297032)) (node (node (lf 33537051025421) (lf 138001461362730) (lf 33537051025421) (lf 33537051025421)) (node (lf 102762974726246480931749908) (lf 15570911306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3219847) (lf 119852807700508)) (node (node (lf 130304007577765) (lf 96766150443016) (lf 130304007577765) (lf 130304007577765)) (lf 53332690034775) (lf 3424597) (lf 1117018059967332392))) (node (node (node (lf 1597579) (lf 981902372551442504) (lf 1597579) (lf 1597579)) (node (lf 8338874188302428700867) (lf 7674737328758622568468) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177963) (lf 9060483112)) (node (node (lf 3288473613) (lf 16845438984) (lf 3288473613) (lf 3288473613)) (node (lf 7449747535) (lf 7969930279830390702118) (lf 7449747535) (lf 7449747535)) (lf 958565) (lf 1053958870366240852)) (node (node (lf 15235080355) (lf 1130534360165761072) (lf 15235080355) (lf 15235080355)) (node (lf 135804250415303) (lf 1044953873959813188) (lf 135804250415303) (lf 135804250415303)) (lf 3244303) (lf 1080980466318344220)) (node (node (lf 16040468655) (lf 936853185225162760) (lf 16040468655) (lf 16040468655)) (lf 7181475939) (lf 3375461) (lf 94564443029548))) (node (node (node (lf 11074117765) (lf 1117018059967332424) (lf 11074117765) (lf 11074117765)) (node (lf 56630687883331) (lf 7231871359099246788634) (lf 56630687883331) (lf 56630687883331)) (lf 132507192058031) (lf 1080958477897957420)) (node (node (lf 10182981046450943836164) (lf 1130500273425743892) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040845519) (lf 111062486171696) (lf 16040845519) (lf 16040845519)) (lf 16577781975) (lf 126452897726560)) (node (node (lf 88859811084653856798556166) (lf 1130514570432561222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332287332425) (lf 3227943) (lf 963864884028997672)) (node (node (lf 16174686383) (lf 1044953869933281288) (lf 16174686383) (lf 16174686383)) (lf 128108474425509) (lf 3457393) (lf 963870381587365942))) (node (node (node (lf 9740061023700435124228) (lf 981902372954128470) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 40136939708425) (lf 7969786163542802956324) (lf 40136939708425) (lf 40136939708425)) (lf 132507191877809) (lf 1116992772475125814)) (node (node (lf 1220745) (lf 1130512369127571492) (lf 1220745) (lf 1220745)) (node (lf 5839167571) (lf 108864805060676) (lf 5839167571) (lf 5839167571)) (lf 208914994659388) (lf 3892641820)) (node (node (lf 783720904639398026) (lf 7231790284410349322248) (lf 783720904639398026) (lf 783720904639398026)) (lf 9224371956933029609626) (lf 3391803) (lf 1026937269984591912)) (node (node (lf 1396180759362289686) (lf 96766418878476) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 131407277777095) (lf 3375485) (lf 116553870278714)))) (node (node (node (node (lf 548899) (lf 1053968763756265530) (lf 548899) (lf 548899)) (node (lf 1597507) (lf 8191102047635353419796) (lf 1597507) (lf 1597507)) (lf 136355549880550) (lf 116557561364508)) (node (node (lf 253969) (lf 1053967664244621408) (lf 253969) (lf 253969)) (node (lf 5436432453) (lf 118758396592166) (lf 5436432453) (lf 5436432453)) (lf 2056439) (lf 126452897726536)) (node (node (lf 6375596059) (lf 1130525563669954602) (lf 6375596059) (lf 6375596059)) (node (lf 119311307415701) (lf 130855843250256) (lf 119311307415701) (lf 119311307415701)) (lf 3482023) (lf 136347495383068)) (node (node (lf 1062944631225090188) (lf 12751798280) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122610245099727) (lf 3424599) (lf 1117021358502264872))) (node (node (node (lf 7158066364012550996100) (lf 1080981565829988424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778593349) (lf 1044949472692011028) (lf 6778593349) (lf 6778593349)) (lf 16175177901) (lf 131950724382760)) (node (node (lf 1204243) (lf 1130522262853320712) (lf 1204243) (lf 1204243)) (node (lf 6375989319) (lf 7969786166841337839658) (lf 6375989319) (lf 6375989319)) (lf 8121147495) (lf 981902375839809622)) (node (node (lf 55528357437477) (lf 16846028880) (lf 55528357437477) (lf 55528357437477)) (node (lf 8191327264458147414166) (lf 1044957172628963398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157) (lf 1080981565829988380)) (node (node (lf 12819226791) (lf 7674728314962298044424) (lf 12819226791) (lf 12819226791)) (lf 15369789635) (lf 3506533) (lf 954857685445673004))) (node (node (node (lf 13221798021) (lf 1080992560946430024) (lf 13221798021) (lf 13221798021)) (node (lf 98531217821735768159698950) (lf 12751945754) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317913796782) (lf 100064886849590)) (node (node (lf 1220741) (lf 138001461198870) (lf 1220741) (lf 1220741)) (node (lf 6510223433) (lf 130853695766576) (lf 6510223433) (lf 6510223433)) (lf 1693419988264583256) (lf 136348502524000)) (node (node (lf 1035923583015338118) (lf 1130517869235929162) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 136903762043093) (lf 3162411) (lf 1053942375476805672)) (node (node (lf 3959873587) (lf 6272586616372495335436) (lf 3959873587) (lf 3959873587)) (lf 1062977070778040516) (lf 3424627) (lf 1080963973643829302))) (node (node (node (lf 9195012228) (lf 9150566962934502342742) (lf 9195012228) (lf 9195012228)) (node (lf 48933703852101) (lf 114360215797796) (lf 48933703852101) (lf 48933703852101)) (lf 141303419314385) (lf 117657073008698)) (node (node (lf 118757323341960) (lf 1130496976098770982) (lf 118757323341960) (lf 118757323341960)) (node (lf 14698586323) (lf 122058944790596) (lf 14698586323) (lf 14698586323)) (lf 2105565) (lf 128649974317084)) (node (node (lf 1053937981793255562) (lf 7231799291609604079624) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 6510321755) (lf 3162439) (lf 1026938369496236072)) (node (node (lf 1107989974220161190) (lf 12751831052) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131407143526599) (lf 3473789) (lf 125351037042746)))) (node (node (node (node (lf 1204357) (lf 1117021358502264890) (lf 1204357) (lf 1204357)) (node (lf 13356277955) (lf 108861583835156) (lf 13356277955) (lf 13356277955)) (lf 61030076604459) (lf 9328918556)) (node (node (lf 81605370723245044590002182) (lf 1117024657037197408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1495245659191197764) (lf 891817190964641830) (lf 1495245659191197764) (lf 1495245659191197764)) (lf 2056419) (lf 136348770959432)) (node (node (lf 2885984291) (lf 138001461411888) (lf 2885984291) (lf 2885984291)) (node (lf 1761367) (lf 15571075166) (lf 1761367) (lf 1761367)) (lf 3211529) (lf 6443040796)) (node (node (lf 3288719399) (lf 114358336749576) (lf 3288719399) (lf 3288719399)) (lf 14967029966) (lf 3440987) (lf 963864884029112364))) (node (node (node (lf 2483101701) (lf 1053962166686400584) (lf 2483101701) (lf 2483101701)) (node (lf 125358554259650) (lf 7674593214670058078230) (lf 125358554259650) (lf 125358554259650)) (lf 7584211051) (lf 94567328710700)) (node (node (lf 10403094675) (lf 765688910319009804) (lf 10403094675) (lf 10403094675)) (node (lf 14027448519) (lf 122057199960106) (lf 14027448519) (lf 14027448519)) (lf 974935) (lf 1035945571368353878)) (node (node (lf 11611185285) (lf 16846274670) (lf 11611185285) (lf 11611185285)) (node (lf 9076798001593970114710) (lf 1044953874765119568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079) (lf 128649974775836)) (node (node (lf 1450033) (lf 8781532959386884407304) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 3391851) (lf 1116987273641721900))) (node (node (node (lf 319495) (lf 8486466160781729382484) (lf 319495) (lf 319495)) (node (lf 127008023109831) (lf 122056126218266) (lf 127008023109831) (lf 127008023109831)) (lf 1076488969238724782) (lf 963870385144250422)) (node (node (lf 10256777031044682629126) (lf 1130494776270176282) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62128917192721) (lf 13154893892) (lf 62128917192721) (lf 62128917192721)) (lf 136905775456473) (lf 1080989264223535204)) (node (node (lf 26940786663433) (lf 1130534362313244752) (lf 26940786663433) (lf 26940786663433)) (lf 136354006221012) (lf 3457325) (lf 116553870278696)) (node (node (lf 12282388643) (lf 7231871351402665394188) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 3408249) (lf 8043744286519220420662))) (node (node (node (lf 614411) (lf 1117010363385905238) (lf 614411) (lf 614411)) (node (lf 12101460473106039095364) (lf 6494019617145101828134) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 9445818464107210014896) (lf 126453166161978)) (node (node (lf 50031738740763) (lf 1130511269750145062) (lf 50031738740763) (lf 50031738740763)) (node (lf 14430134467) (lf 114362497499206) (lf 14430134467) (lf 14430134467)) (lf 25636552814) (lf 1035922479140667420)) (node (node (lf 24741897609229) (lf 7231871349203642138632) (lf 24741897609229) (lf 24741897609229)) (lf 794717) (lf 3457353) (lf 1035947767908483112)) (node (node (lf 32439015923739) (lf 118756651761676) (lf 32439015923739) (lf 32439015923739)) (lf 135805189808295) (lf 3383707) (lf 116554675683386)))) (node (node (node (node (lf 1335431) (lf 1035944469373550664) (lf 1335431) (lf 1335431)) (node (lf 13624729795) (lf 15570468884) (lf 13624729795) (lf 13624729795)) (lf 9224444023324234498218) (lf 94567328481320)) (node (node (lf 1695879) (lf 9150666050922397696102) (lf 1695879) (lf 1695879)) (node (lf 1695823) (lf 7305793449980110340134) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 116557293027412)) (node (node (lf 12013838499) (lf 1130517867491098672) (lf 12013838499) (lf 12013838499)) (node (lf 52232641372183) (lf 7969885260326791331908) (lf 52232641372183) (lf 52232641372183)) (lf 3244301) (lf 136347495497756)) (node (node (lf 7449468967) (lf 130851011411976) (lf 7449468967) (lf 7449468967)) (lf 1585320401457348688) (lf 3408225) (lf 1053936877918699564))) (node (node (node (lf 9463472261) (lf 126450683084872) (lf 9463472261) (lf 9463472261)) (node (lf 1026937276495052932) (lf 122055857782806) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507192090855) (lf 94567328907308)) (node (node (lf 12013756563) (lf 138001461116940) (lf 12013756563) (lf 12013756563)) (node (lf 14966972619) (lf 8191291210914331230250) (lf 14966972619) (lf 14966972619)) (lf 7986667575) (lf 1053962168901124186)) (node (node (lf 30239321546787) (lf 138002669486160) (lf 30239321546787) (lf 30239321546787)) (lf 66526426882133) (lf 3178789) (lf 1117021358502264860)) (node (node (lf 11216124826914795126800) (lf 7674755336560062316552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1603345245797105732) (lf 3285391) (lf 100062001053750))) (node (node (node (lf 1368199) (lf 1053958868151566420) (lf 1368199) (lf 1368199)) (node (lf 1035945575865442438) (lf 6494001601647080685604) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 202317723713584) (lf 1026920779927552054)) (node (node (lf 1237141) (lf 999883787524096026) (lf 1237141) (lf 1237141)) (node (lf 16107839694) (lf 14497071192) (lf 16107839694) (lf 16107839694)) (lf 140754200363224) (lf 1117019160754192486)) (node (node (lf 58827831877675) (lf 7453115184498247565320) (lf 58827831877675) (lf 58827831877675)) (lf 12765570287955625001034) (lf 3359031) (lf 126450682888232)) (node (node (lf 1458324) (lf 7231889365801174908940) (lf 1458324) (lf 1458324)) (lf 13208400242012121219110) (lf 3506553) (lf 9150566945342316298294))) (node (node (node (lf 1663115) (lf 1053962166686449754) (lf 1663115) (lf 1663115)) (node (lf 99740291233317385788735498) (lf 7453277330577507614758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9445818463007429755056) (lf 116557292929096)) (node (node (lf 14631002250) (lf 1130525563401519142) (lf 14631002250) (lf 14631002250)) (node (lf 1744981) (lf 130855172161606) (lf 1744981) (lf 1744981)) (lf 2105585) (lf 100062001020956)) (node (node (lf 97318390292645) (lf 93467615510536) (lf 97318390292645) (lf 97318390292645)) (lf 761885) (lf 3490125) (lf 126450683084840)) (node (node (lf 4094124061) (lf 7674728317161321299980) (lf 4094124061) (lf 4094124061)) (lf 9076870067985174806694) (lf 3506559) (lf 119853210615866))))) (node (node (node (node (node (lf 548869) (lf 125351037239354) (lf 548869) (lf 548869)) (node (lf 2105535) (lf 91269397528596) (lf 2105535) (lf 2105535)) (lf 1117024664621465828) (lf 9328607260)) (node (node (lf 9463480452) (lf 8855491117547673960538) (lf 9463480452) (lf 9463480452)) (node (lf 1053962173398212746) (lf 108862791794726) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 811059) (lf 9060483144)) (node (node (lf 33537050976269) (lf 1130512369530224682) (lf 33537050976269) (lf 33537050976269)) (node (lf 102762974726248130400518164) (lf 118761215164496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227907) (lf 6442926108)) (node (node (lf 792728653582860428) (lf 7231916385199915925512) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510338139) (lf 3473749) (lf 1080990361923141672))) (node (node (node (lf 1335443) (lf 117654187327560) (lf 1335443) (lf 1335443)) (node (lf 1613893) (lf 1044943975133790228) (lf 1613893) (lf 1613893)) (lf 15906726117) (lf 125353654517800)) (node (node (lf 3288473609) (lf 1130512367248523272) (lf 3288473609) (lf 3288473609)) (node (lf 5302214727) (lf 8191291208715307974694) (lf 5302214727) (lf 5302214727)) (lf 958549) (lf 1080980467862077524)) (node (node (lf 12013887651) (lf 2056382) (lf 12013887651) (lf 12013887651)) (node (lf 119311441649815) (lf 7969930297422576746566) (lf 119311441649815) (lf 119311441649815)) (lf 3293455) (lf 1117009263874179100)) (node (node (lf 11745452199) (lf 127556100620296) (lf 11745452199) (lf 11745452199)) (lf 7181492323) (lf 3391845) (lf 1080958476085690412))) (node (node (node (lf 13221601413) (lf 1053968763756265544) (lf 13221601413) (lf 13221601413)) (node (lf 98530627489893313900199942) (lf 7305658335394219212826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411994831) (lf 1116987274916986924)) (node (node (lf 1220755) (lf 1130496975025029142) (lf 1220755) (lf 1220755)) (node (lf 8781650092566125297862) (lf 114361021104176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781943) (lf 126453166162016)) (node (node (lf 88859811120685952419553286) (lf 1130517868967493702) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 66526963769429) (lf 3260711) (lf 94564442800168)) (node (node (lf 16174686381) (lf 8781623031379431981064) (lf 16174686381) (lf 16174686381)) (lf 130307766132933) (lf 3482023) (lf 981884780365283382))) (node (node (node (lf 9740205138888510980100) (lf 8412697199984778100822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 48933703852103) (lf 12752027684) (lf 48933703852103) (lf 48933703852103)) (lf 132507057856721) (lf 9060286522)) (node (node (lf 1777813) (lf 1130514568150859812) (lf 1777813) (lf 1777813)) (node (lf 6107603027) (lf 111063828348996) (lf 6107603027) (lf 6107603027)) (lf 2105595) (lf 4832165916)) (node (node (lf 8633859947400709554314) (lf 7305577260705321746440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9224362949183415074970) (lf 3522875) (lf 1053958868151468072)) (node (node (lf 105015642841255) (lf 7674638245168773726220) (lf 105015642841255) (lf 105015642841255)) (lf 131407277777063) (lf 3391869) (lf 117653516124218)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080990361923141690) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4765294659) (lf 96766955749396) (lf 4765294659) (lf 4765294659)) (lf 136355549880548) (lf 117657073008668)) (node (node (lf 385055) (lf 1080990361923141728) (lf 385055) (lf 385055)) (node (lf 5436432397) (lf 122056931524646) (lf 5436432397) (lf 5436432397)) (lf 2023651) (lf 128652189450312)) (node (node (lf 6375596055) (lf 138004279935018) (lf 6375596055) (lf 6375596055)) (node (lf 990910679573217428) (lf 122060286967896) (lf 990910679573217428) (lf 990910679573217428)) (lf 3514795) (lf 116553870278684)) (node (node (lf 1062946280693858444) (lf 107761266884616) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 122610177982670) (lf 3490135) (lf 1117024657037197352))) (node (node (node (lf 1089541) (lf 1117010363385823304) (lf 1089541) (lf 1089541)) (node (lf 55531042054213) (lf 855768601662275606) (lf 55531042054213) (lf 55531042054213)) (lf 15906676909) (lf 136348770959400)) (node (node (lf 1543675923) (lf 1130525561388253192) (lf 1543675923) (lf 1543675923)) (node (lf 7449731143) (lf 107763548586026) (lf 7449731143) (lf 7449731143)) (lf 8121147479) (lf 117656804655190)) (node (node (lf 10773096719422698307588) (lf 16846143582) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9076798002144061571222) (lf 8191291228506517274698) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227925) (lf 119853210615836)) (node (node (lf 16040452263) (lf 7969876220142187741192) (lf 16040452263) (lf 16040452263)) (lf 15369789603) (lf 3359079) (lf 9150539918246993887276))) (node (node (node (lf 1105927) (lf 1117021358502264904) (lf 1105927) (lf 1105927)) (node (lf 118211393151171) (lf 111061009776666) (lf 118211393151171) (lf 118211393151171)) (lf 8855513644349823500462) (lf 954863185621057590)) (node (node (lf 14295408773) (lf 1130514567211335702) (lf 14295408773) (lf 14295408773)) (node (lf 7583965257) (lf 7674728336952530599984) (lf 7583965257) (lf 7583965257)) (lf 206716307161204) (lf 136348770959456)) (node (node (lf 1035927981061849222) (lf 1130525565817438282) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14564384981) (lf 3195179) (lf 119852807700520)) (node (node (lf 1499315) (lf 84671790792716) (lf 1499315) (lf 1499315)) (lf 1062977070778040484) (lf 3506547) (lf 1116992771199664182))) (node (node (node (lf 106507) (lf 1026938369496318038) (lf 106507) (lf 106507)) (node (lf 44535120437257) (lf 15570599972) (lf 44535120437257) (lf 44535120437257)) (lf 141303419314353) (lf 119856096297018)) (node (node (lf 1269787) (lf 1130500274633703462) (lf 1269787) (lf 1269787)) (node (lf 14295916739) (lf 15570862148) (lf 14295916739) (lf 14295916739)) (lf 1941725) (lf 136347495235612)) (node (node (lf 1417261) (lf 6125012661583527231496) (lf 1417261) (lf 1417261)) (lf 761947) (lf 3227975) (lf 1053959967663112232)) (node (node (lf 1107989974220161174) (lf 107761535320076) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 127008828350631) (lf 3506557) (lf 128649974579258)))) (node (node (node (node (lf 1335429) (lf 963886874261880904) (lf 1335429) (lf 1335429)) (node (lf 13624713411) (lf 111060607123476) (lf 13624713411) (lf 13624713411)) (lf 1630363545429098570) (lf 125353654517788)) (node (node (lf 1433739) (lf 9150639028225121796196) (lf 1433739) (lf 1433739)) (node (lf 1495245659191197708) (lf 972881984257458214) (lf 1495245659191197708) (lf 1495245659191197708)) (lf 2056403) (lf 963886877550231636)) (node (node (lf 2886000675) (lf 1130511270421233712) (lf 2886000675) (lf 2886000675)) (node (lf 52232775721031) (lf 130856782774366) (lf 52232775721031) (lf 52232775721031)) (lf 3227913) (lf 125351037042716)) (node (node (lf 7449485359) (lf 118756383326216) (lf 7449485359) (lf 7449485359)) (lf 122610177982670) (lf 3473755) (lf 981879282807029804))) (node (node (node (lf 4630585349) (lf 1080983764853276744) (lf 4630585349) (lf 4630585349)) (node (lf 116561454579844) (lf 96767089967126) (lf 116561454579844) (lf 116561454579844)) (lf 7584211047) (lf 954857688331354156)) (node (node (lf 14161191059) (lf 1130496974353940492) (lf 14161191059) (lf 14161191059)) (node (lf 14966989007) (lf 15570649130) (lf 14966989007) (lf 14966989007)) (lf 974903) (lf 1053959969877868630)) (node (node (lf 15369347237) (lf 138001864179780) (lf 15369347237) (lf 15369347237)) (node (lf 1777753) (lf 1044957173300052048) (lf 1777753) (lf 1777753)) (lf 3326231) (lf 131948912312348)) (node (node (lf 62125695672361) (lf 7674737322161552801800) (lf 62125695672361) (lf 62125695672361)) (lf 15772442819) (lf 3441003) (lf 9150638997438796218412))) (node (node (node (lf 581639) (lf 8634040113371674230868) (lf 581639) (lf 581639)) (node (lf 963883583311200390) (lf 130852219371546) (lf 963883583311200390) (lf 963883583311200390)) (lf 1974385) (lf 981884783653765174)) (node (node (lf 84023517546408279781031942) (lf 1130496975293464602) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101553901350691461298454544) (lf 13289111622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141303956185305) (lf 1053968765970890854)) (node (node (lf 26940786647049) (lf 6493884492663606050824) (lf 26940786647049) (lf 26940786647049)) (lf 1794139) (lf 3178801) (lf 117653516124200)) (node (node (lf 12282388627) (lf 7674593209172499939340) (lf 12282388627) (lf 12282388627)) (lf 65428391780423) (lf 3424633) (lf 963870382258569270))) (node (node (node (lf 1155211) (lf 9150639020528540401750) (lf 1155211) (lf 1155211)) (node (lf 1663051) (lf 93469628776486) (lf 1663051) (lf 1663051)) (lf 8892402629997261095088) (lf 128652189450298)) (node (node (lf 85232590831888008332066826) (lf 1130512369261789222) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14430134419) (lf 118760544075846) (lf 14430134419) (lf 14430134419)) (lf 25636552798) (lf 1053936877918584860)) (node (node (lf 33538124898317) (lf 7674593206973476683784) (lf 33538124898317) (lf 33538124898317)) (lf 6510321693) (lf 3490121) (lf 1053962166686400552)) (node (node (lf 1414163272303001642) (lf 122055186694156) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 9076870068535266394310) (lf 3408255) (lf 981902372551442490)))) (node (node (node (node (lf 1597575) (lf 1053958868151468104) (lf 1597575) (lf 1597575)) (node (lf 14161600707) (lf 130851816718356) (lf 14161600707) (lf 14161600707)) (lf 9224444023324234301610) (lf 9328607272)) (node (node (lf 1695919) (lf 9150666053121420951658) (lf 1695919) (lf 1695919)) (node (lf 5436465227) (lf 7674728331454972461094) (lf 5436465227) (lf 5436465227)) (lf 1728691) (lf 116557561462868)) (node (node (lf 15235063971) (lf 1130522265537675312) (lf 15235063971) (lf 15235063971)) (node (lf 103367511432038939215151174) (lf 1044943978355015748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293453) (lf 963886874261880860)) (node (node (lf 11879702699) (lf 882809989696618504) (lf 11879702699) (lf 11879702699)) (lf 1585320401323098192) (lf 3440993) (lf 1116987273641410604))) (node (node (node (lf 11074084997) (lf 128649974775880) (lf 11074084997) (lf 11074084997)) (node (lf 125358554259588) (lf 130851950936086) (lf 125358554259588) (lf 125358554259588)) (lf 132507192090831) (lf 1026915282369413164)) (node (node (lf 1220629) (lf 1130512367516958732) (lf 1220629) (lf 1220629)) (node (lf 16040714443) (lf 1044957170749915178) (lf 16040714443) (lf 16040714443)) (lf 16712130791) (lf 1117012563684425818)) (node (node (lf 56628540153895) (lf 138003609010270) (lf 56628540153895) (lf 56628540153895)) (lf 53332287348809) (lf 3227941) (lf 94561892663336)) (node (node (lf 11216124826914795094032) (lf 7969903241739952013320) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1603345245797105700) (lf 3375473) (lf 1026920777309962294))) (node (node (node (lf 1630343) (lf 1080980466318442580) (lf 1630343) (lf 1630343)) (node (lf 8486466157489704943750) (lf 91270471270436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 202317723467824) (lf 1035927979182309430)) (node (node (lf 14563860629) (lf 1130494776941264932) (lf 14563860629) (lf 14563860629)) (node (lf 16107839694) (lf 14899724382) (lf 16107839694) (lf 16107839694)) (lf 2056427) (lf 1080992562758418538)) (node (node (lf 58827831894059) (lf 7674476113383164837896) (lf 58827831894059) (lf 58827831894059)) (lf 12765570287955625000986) (lf 3424567) (lf 128649974579240)) (node (node (lf 1343636) (lf 7453250294686092181516) (lf 1343636) (lf 1343636)) (lf 131407277777123) (lf 3539321) (lf 1035927976699232310))) (node (node (node (lf 1155085) (lf 1080983764853325914) (lf 1155085) (lf 1155085)) (node (lf 129206509461699) (lf 8191147093527231856678) (lf 129206509461699) (lf 129206509461699)) (lf 974965) (lf 116557561364552)) (node (node (lf 119857170497674) (lf 1130534359494672422) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933972254741) (lf 114362765934666) (lf 48933972254741) (lf 48933972254741)) (lf 3162371) (lf 4832313372)) (node (node (lf 97318390292621) (lf 7231889363602151653384) (lf 97318390292621) (lf 97318390292621)) (lf 14832853205) (lf 3178833) (lf 128649974775848)) (node (node (lf 4094009373) (lf 82473304375316) (lf 4094009373) (lf 4094009373)) (lf 132506789404901) (lf 9060286475) (lf 1026940568519524410))))) (node (node (node (node (node (lf 286739) (lf 136347495694394) (lf 286739) (lf 286739)) (node (lf 2105521) (lf 7305658332095684329492) (lf 2105521) (lf 2105521)) (lf 131957033582820) (lf 9060286492)) (node (node (lf 94567463469188) (lf 9150639022727563657306) (lf 94567463469188) (lf 94567463469188)) (node (lf 1053962173196812426) (lf 111061815083046) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 679987) (lf 9328918600)) (node (node (lf 10478164998020038606860) (lf 1130514568553513002) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 121510599237829) (lf 122059750096976) (lf 121510599237829) (lf 121510599237829)) (lf 3252619) (lf 125351036928028)) (node (node (lf 1062946280693907620) (lf 7674638242969750470664) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510338135) (lf 3490133) (lf 1117019159478976552))) (node (node (node (lf 1597587) (lf 1026938369496236104) (lf 1597587) (lf 1597587)) (node (lf 55531042021443) (lf 7969930269934786052116) (lf 55531042021443) (lf 55531042021443)) (lf 15906726061) (lf 126453166161960)) (node (node (lf 5435957257) (lf 1130514566271811592) (lf 5435957257) (lf 5435957257)) (node (lf 6375989323) (lf 1044949473899970598) (lf 6375989323) (lf 6375989323)) (lf 2023543) (lf 1117009264881107028)) (node (node (lf 15235113123) (lf 16845946950) (lf 15235113123) (lf 15235113123)) (node (lf 122609976533143) (lf 1044949476047454278) (lf 122609976533143) (lf 122609976533143)) (lf 3326223) (lf 117654187327516)) (node (node (lf 12819226795) (lf 7305793433487435923464) (lf 12819226795) (lf 12819226795)) (lf 15504023779) (lf 3424613) (lf 1116987273641525292))) (node (node (node (lf 11074183301) (lf 1080990361923141704) (lf 11074183301) (lf 11074183301)) (node (lf 98531217785703672605851654) (lf 8191102050933888303130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411994799) (lf 100064886734902)) (node (node (lf 14295408787) (lf 1130500273559961622) (lf 14295408787) (lf 14295408787)) (node (lf 1712209) (lf 118759067680816) (lf 1712209) (lf 1712209)) (lf 16577650871) (lf 128652189450336)) (node (node (lf 88859811120685952352403462) (lf 1130525565549002822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526426865737) (lf 3309863) (lf 1116987273641295912)) (node (node (lf 131953275027628) (lf 1044957168468213768) (lf 131953275027628) (lf 131953275027628)) (lf 130307766132901) (lf 3359091) (lf 100062001168438))) (node (node (node (lf 79791760605864921497911300) (lf 8634058128869695373398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 44535120453641) (lf 108862657576996) (lf 44535120453641) (lf 44535120453641)) (lf 132507057856689) (lf 9328721978)) (node (node (lf 14563844233) (lf 1130525563267301412) (lf 14563844233) (lf 14563844233)) (node (lf 6107619411) (lf 114362363281476) (lf 6107619411) (lf 6107619411)) (lf 2056429) (lf 117653515862044)) (node (node (lf 1053937981860438154) (lf 82472499068936) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9224371956382669815962) (lf 3350935) (lf 1117009263874179112)) (node (node (lf 105015642841239) (lf 7969786150348663422988) (lf 105015642841239) (lf 105015642841239)) (lf 135805324288199) (lf 3416479) (lf 119852807815226)))) (node (node (node (node (lf 1106053) (lf 1117019159478976570) (lf 1106053) (lf 1106053)) (node (lf 5033746499) (lf 7305703368091958116372) (lf 5033746499) (lf 5033746499)) (lf 1925227) (lf 119856096296988)) (node (node (lf 647199) (lf 1080992560946430048) (lf 647199) (lf 647199)) (node (lf 5033730061) (lf 15570616358) (lf 5033730061) (lf 5033730061)) (lf 2023635) (lf 131950724382792)) (node (node (lf 1335331) (lf 1130534359763107882) (lf 1335331) (lf 1335331)) (node (lf 972894631594852500) (lf 15571026008) (lf 972894631594852500) (lf 972894631594852500)) (lf 3547567) (lf 117653516124188)) (node (node (lf 1433647) (lf 108860778528776) (lf 1433647) (lf 1433647)) (lf 14967062742) (lf 3359067) (lf 819749695013699628))) (node (node (node (lf 872488965) (lf 119853210615880) (lf 872488965) (lf 872488965)) (node (lf 6778691653) (lf 855775198732140566) (lf 6778691653) (lf 6778691653)) (lf 1957999) (lf 819749699509993516)) (node (node (lf 1812111379) (lf 1130493675819008012) (lf 1812111379) (lf 1812111379)) (node (lf 7449862223) (lf 111062083518506) (lf 7449862223) (lf 7449862223)) (lf 8121147447) (lf 117657073090646)) (node (node (lf 11611185315) (lf 2056424) (lf 11611185315) (lf 11611185315)) (node (lf 9076770979996205891734) (lf 8781587038866296668234) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391) (lf 125351037239324)) (node (node (lf 16040583343) (lf 8191237149027105013768) (lf 16040583343) (lf 16040583343)) (lf 15772475619) (lf 3424615) (lf 963864884700430380))) (node (node (node (lf 73735) (lf 1117024657037197384) (lf 73735) (lf 73735)) (node (lf 127007486173379) (lf 114359544709146) (lf 127007486173379) (lf 127007486173379)) (lf 1080995317913600174) (lf 954863185889493046)) (node (node (lf 1745045) (lf 1130517865746268182) (lf 1745045) (lf 1745045)) (node (lf 7584096337) (lf 7969876242132420296752) (lf 7584096337) (lf 7584096337)) (lf 1693419988264583256) (lf 1035953267681312868)) (node (node (lf 1035927981531652230) (lf 1130534361910591562) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16711885015) (lf 3244331) (lf 128649974464552)) (node (node (lf 1466531) (lf 7969732107153134878732) (lf 1466531) (lf 1466531)) (lf 1044961022799544484) (lf 3252619) (lf 954863183003811894))) (node (node (node (lf 221195) (lf 1053959967663194198) (lf 221195) (lf 221195)) (node (lf 48933166948361) (lf 7969903257133114802212) (lf 48933166948361) (lf 48933166948361)) (lf 132506789224625) (lf 9328918586)) (node (node (lf 50029725442067) (lf 16845684774) (lf 50029725442067) (lf 50029725442067)) (node (lf 14295916691) (lf 130855037943876) (lf 14295916691) (lf 14295916691)) (lf 140754267504860) (lf 819749693805658140)) (node (node (lf 26941055131685) (lf 84671522357256) (lf 26941055131685) (lf 26941055131685)) (lf 6241869853) (lf 3293511) (lf 119853210615848)) (node (node (lf 1107986125593821334) (lf 111060070252556) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 135805726941383) (lf 3539325) (lf 131948912115770)))) (node (node (node (node (lf 1597573) (lf 116554675683400) (lf 1597573) (lf 1597573)) (node (lf 14161584323) (lf 114359142055956) (lf 14161584323) (lf 14161584323)) (lf 1630363545429098538) (lf 128652189450268)) (node (node (lf 1695883) (lf 8855491124144743727206) (lf 1695883) (lf 1695883)) (node (lf 1495245658788495372) (lf 127556100866086) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 2056371) (lf 963886877818667092)) (node (node (lf 11208532131) (lf 1130512369932877872) (lf 11208532131) (lf 11208532131)) (node (lf 52232775720983) (lf 15973810286) (lf 52232775720983) (lf 52232775720983)) (lf 3293449) (lf 128649974579228)) (node (node (lf 3154468903) (lf 122054918258696) (lf 3154468903) (lf 3154468903)) (lf 12986944728738600517712) (lf 3490139) (lf 94564442914860))) (node (node (node (lf 1409392645) (lf 1117012562409111624) (lf 1409392645) (lf 1409392645)) (node (lf 125357547602052) (lf 111060741341206) (lf 125357547602052) (lf 125357547602052)) (lf 7449960551) (lf 963864887586111532)) (node (node (lf 10403111059) (lf 1130500272888872972) (lf 10403111059) (lf 10403111059)) (node (lf 16040730831) (lf 130853293113386) (lf 16040730831) (lf 16040730831)) (lf 7986798679) (lf 1080981567373705302)) (node (node (lf 15369281669) (lf 138001998397510) (lf 15369281669) (lf 15369281669)) (node (lf 53332287348821) (lf 8781650092559614853200) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 136347495694364)) (node (node (lf 11215841098488869093392) (lf 7969885227341442498568) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15772442787) (lf 3457387) (lf 100060390441014))) (node (node (node (lf 1122439) (lf 8855401042256591503444) (lf 1122439) (lf 1122439)) (node (lf 1035941177349128326) (lf 999903581216423962) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856716849) (lf 100064618610742)) (node (node (lf 14429905047) (lf 1130500273828397082) (lf 14429905047) (lf 14429905047)) (node (lf 1712334) (lf 13557547082) (lf 1712334) (lf 1712334)) (lf 140754200477928) (lf 1080990363466727526)) (node (node (lf 1333091880732508196) (lf 76974940848136) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 51133398212635) (lf 3244337) (lf 6443040808)) (node (node (lf 12013838485) (lf 8191102043237306908684) (lf 12013838485) (lf 12013838485)) (lf 61029808136231) (lf 3449251) (lf 9150548930943806783542))) (node (node (node (lf 1269899) (lf 9150666042126304673878) (lf 1269899) (lf 1269899)) (node (lf 6107521091) (lf 8191120071929467584550) (lf 6107521091) (lf 6107521091)) (lf 9445818464107209818288) (lf 131950724382778)) (node (node (lf 85232590957989897410068490) (lf 1130514568285077542) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14698569923) (lf 122059079008326) (lf 14698569923) (lf 14698569923)) (lf 17249018097) (lf 1116987273641295900)) (node (node (lf 26941055082509) (lf 7969741112153366380552) (lf 26941055082509) (lf 26941055082509)) (lf 761941) (lf 3195211) (lf 1080983764853276712)) (node (node (lf 1414163272303001626) (lf 15570403340) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 9076870068535266394278) (lf 3441023) (lf 1026938369496236090)))) (node (node (node (node (lf 1204363) (lf 1080980466318344264) (lf 1204363) (lf 1204363)) (node (lf 15235342531) (lf 7305793440084505690132) (lf 15235342531) (lf 15235342531)) (lf 9224435015574619766954) (lf 9060286504)) (node (node (lf 113261375733894) (lf 16845881461) (lf 113261375733894) (lf 113261375733894)) (node (lf 5436465223) (lf 7969876236634862157862) (lf 5436465223) (lf 5436465223)) (lf 1126035161941164210) (lf 1026937272601968724)) (node (node (lf 11476983971) (lf 1130525564072607792) (lf 11476983971) (lf 11476983971)) (node (lf 119311441748167) (lf 7969930296323065118788) (lf 119311441748167) (lf 119311441748167)) (lf 3162383) (lf 116554675683356)) (node (node (lf 11879702695) (lf 891817188951375880) (lf 11879702695) (lf 11879702695)) (lf 1859683) (lf 3490145) (lf 954857684640268332))) (node (node (node (lf 13221568645) (lf 131948912312392) (lf 13221568645) (lf 13221568645)) (node (lf 1630279) (lf 999903580947988502) (lf 1630279) (lf 1630279)) (lf 132507192090799) (lf 1035922481624170540)) (node (node (lf 46731190509587) (lf 936825696159399948) (lf 46731190509587) (lf 46731190509587)) (node (lf 14966972615) (lf 107763951239216) (lf 14966972615) (lf 14966972615)) (lf 16712130775) (lf 125353386082400)) (node (node (lf 56628540137507) (lf 16846225598) (lf 56628540137507) (lf 56628540137507)) (lf 66526963769431) (lf 3162407) (lf 94562832187432)) (node (node (lf 11216124826914660876304) (lf 7969930263337716285448) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1603345245796859940) (lf 3408241) (lf 1116992771199549494))) (node (node (node (lf 1122313) (lf 1117009263874277460) (lf 1122313) (lf 1122313)) (node (lf 44535120453701) (lf 7969759141945038684196) (lf 44535120453701) (lf 44535120453701)) (lf 132507192074449) (lf 1053942377691824182)) (node (node (lf 1237129) (lf 1130500274499485732) (lf 1237129) (lf 1237129)) (node (lf 1966289) (lf 1900734) (lf 1966289) (lf 1966289)) (lf 2056411) (lf 1117021359777448042)) (node (node (lf 90067113590792198824411146) (lf 7969624018563054534664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9224371956933029675210) (lf 3522871) (lf 131948912115752)) (node (node (lf 1499191) (lf 7674611223571009454092) (lf 1499191) (lf 1499191)) (lf 128108608643239) (lf 3187075) (lf 1116992771199860790))) (node (node (node (lf 3020136461) (lf 1117012562409160794) (lf 3020136461) (lf 3020136461)) (node (lf 129207314768067) (lf 8781442903887011250214) (lf 129207314768067) (lf 129207314768067)) (lf 974947) (lf 117656804573256)) (node (node (lf 15944730714125) (lf 1130500274902138922) (lf 15944730714125) (lf 15944730714125)) (node (lf 102762974726248130400632900) (lf 118760812511306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3187075) (lf 116553870163996)) (node (node (lf 95119232770189) (lf 7674611221371986198536) (lf 95119232770189) (lf 95119232770189)) (lf 14832845012) (lf 3375445) (lf 131948912312360)) (node (node (lf 12819292335) (lf 84672327663636) (lf 12819292335) (lf 12819292335)) (lf 136904835916005) (lf 117656804573195) (lf 1035947767908483130))))))
set_option maxRecDepth 524288 in
private def p17667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2fde1318246973f0abc5cf4bb388de071a46fc4dd11be23fc03c8bb28ae304645fb45678ace15c20bec07509ba05f40b34bf980f2158a5fbc4dd00f205ec0b44bf586d60b9c1c1835c8b87016c2e14beb89422faa2b1c4dd17e915462f385628a3b15442cc851c830301d40c0850297eb047c0d2816a97e7067c0a44bf1899a2fbe27185d30bce17925f6c33301c20ca2231c463089d143628685868b87067c2e14b7596ea0e625f5c4a9099916462f385908bab175c2ea4be98a4a024a5b4c0bd03b516062f385808a97152c5b481b697cf11542254be589660e1c27a4be3821e05a25f0c1cb03ed2f0626e81af056e117c22745f18be617c45c8452b8a5617842894bbd8322064c47540ab80a2242c48280ab021a2f02320c4dd0896114c22a829b0c812db60d7819300a613745de829b08a6113c1e9845516da2efa283c4df09ba241c5b7890489ff014c0ca80930a46141c2a1851f09fe15545df843503792f7e03c81a709ba059c0b68bbc97bb04541eb8146915322a45d44bdb8b9e14525e8c05302a62f425ecc4df09ba0aa415688f716de23d25ebc05101262d4c06a45618be615825eac4df09ba2f4e03d828497a300c40314ba591ee0f5c4a14b47974a06e22e3c48909c62d1c2e34bcf979613d25e6c4a117222f2e2718b470be12eb659d85a2914312245d685a28a07010c041407380e6140c0298b971216042c5d38b9712160d64085807300a603d40498503814a037c45040f582da01cc02985210a46140c28385370a8605140a181df000e080407a809500fe022445a454180e2014c08a8bbf02c215042f0854c915322a42a14bc980a62efa5cbc2bf172d229e47b88a7177e02945b64087808a021a5dac4dd0866202a2b7c2b11769142615482ad1285001629f854709fe1424288856f00092f1e2838523012523565e4819509be2f2c46a8905121222841568457110620340798bc38126147c29184ff0a0e14442b68005800a019a4a5c093048e148c2e7856c91a705fc0b3489780e2065426f84dd12960a8c22b8897110620340ad81b90aaa13fc28f853f01262efc07988d29297137c47c8945177e0ab42a385090ade091c124820f0626252c15d8394977f04540a14bb580ea137c26e8284972f137c46448d980a613740a08ba9021e23fc0d3816a91930c9c1ca48b989be137415482ad12322dbc48b48a596de251a0ddc8a5176a14b40dd8900815702ac0588b9711a906ee4888933114a2ed40d5820103be07a40dd88b8807b00f40354641979e024a0ddc8c900b603ec08480b100a2028c0b8819900e2190404f829b0126147c29184ff0a0e155429881bb01aa115c49582b5056624b418d89268c83137403d8641082624a207dc0fb11b12eee2e7853096a714c4454c5cf0a4522960d58bc3022e01d45df805b1266080404f81df03d203ec5e3816d1796052c5e688d9122224bc0ca829b07d22eec4648051016222940528093124e147c29184ff0a0e155429881bb01aa115c18d892b056a24b2452c0510536137c26e84950916229445088a905620ad45a988a7066622b4209831b10cd22a60ca8bc91152024c22b8bcf8a4a06ec2acc5090ab12f36464810911b12346084810b11a100160028246979701bc03888d4979302a405288a8978f125c5d081da91af235c08488c6978b235408488c4974301d45d04bc3892e07625d1c06301262e8c2884bc1863603525dfc4dd023e05aa5dec19300a62e9a5ddc49701c6076a5dcc1b716d605025dbc5df0a7d2ed627384dd0312063403c81a7176704640b54bb18bbe15aa07dc4df00ee03ea5cdc4970916016402d81ef17352ebe2f0852a975b17cc2e3452d89ba01e42964bab8a8e024c28485248a5b069c0b3451b8a36141c29680c0975304540a04ba7836e2e9604985551747177c28f4ba18082020a5cfc4df09ba0aac1538b9d92922dbc4a74b9b813208025ccc05b0356170e08b81488a17142c2e14b3d895213cc59e84ca807f00fc0354b9789be03f603b80fc967f12a459f455f86920b445bb450f8a1e157a1a5c34b09b1048e0908123093d143628685da972b035c0f74b938956132a5c8c4a909e92e3e25b824106392e360e681da9717130426c4b8989822df25c3c11d00552e161cc84a505c616742c18300970712d427a455b8be6156a5c0c0cf03b52dfe25f834f16fb13e426c45cb8b9612222c1c5d70b05163e2f9858e96f715fc2c4c5f30b11070e0e1809e96f3069c0b14b7789960e5c5bac5d50bae16725b9c4a506720b8c17f4b7180f204640d381648503086c1404b6f80f60ae410d828896db06e45b5c53f16d3177c2aa4b6784ca26e25b2c097013600aa5b1c4a3077e138c2d385d70bd1047608d811d093d2d8602e82b904a92d7e25f838e96bb123424c832c96b70ad41c644db89f2136a5a9c355169e2d4a5acc2b505b92d5e2068407097a1364272849e96ab0314097802a8663068c228428180f60ae4140432b8662123c1954b53914e0d644564b5185660174109825680d7015c0354b4f856a0e425a6c2b304a92d2e17982f5093a07645a4c137026200aa5a3c5f30bc52d1608f81629687174c2d2c5e70b49154e27185530b8a17aa5a0c36b06b92cfe26684f3167b174459dc5f30be1133e25084af099d0bbe17682ef00552ce61b5838305ce0d6a265c4a10995) (q (ReplayFast.packedGroup 6 0x2292001c04f0126147c2ef851100ce000c5b54143917605f448140ef828603bc05280a704ee080c46943d589be2d3a079c2c709ca139c23b84930916137447a891707f6054c22b80f286af024c5a980d2828b013c27284e709ba06bc100844f08a6077c22a847b07a60f8c49088f502a6051213bc4df169e24ea0ccc1e9040103be077814309be0e420a3cb9b013d03ce3c284370f1103be0a182bf124e050c15a892b02860b0c49982bb056a0a6c1c0806f009e139427384dd01de066413b8477028e06ec49c889f12260d5c2098457102203cc0f880930a46173c2b68bc707aa2f3a29dc04f123223dc5d28153112d09de0a182bb125209dc0a182c3126603bc13384dd08261fb213bc143057630ac14d806f02860b0c49980ef0332013c07980930a46173c2b6826709be083c29d4147828603bc15d81471252050c161848b057e124c1fd893309ba104c61e880a828f050c161893301de066415d829b013a01bc02780f30126148c2e7856d0a8623bc08a83d7178e051c61b893881df050c16180ef04ee2fe40dd890284ef050c16182b509ca139c077847704ce24cc15d82bf0536027404b80ed0926122c26e83fb1162059c0b681a101e620341eb827711d920365da880c834322d4037804f0342246447b815308ae2d1a45ac195033623b2458c04f00be23fc475815307ae2352077c0ef17f22402077c143058624cc15d82bf013a025c249848b07f603bc45a828d1162080c45d48b589ba241c5d28167176a071440640ef81e6238c14680ef116305f448040ef82860b0c49982bb053622d407788b091c7050c161893305760a6c48388f701df066c07748d389be2d3c48d48bd89ca139c26e82c705462e742d9c1ad0b66113a1f8c1ad07e122be02783d316d6054c49045b388a60f9423d45718b66179c2fa84f0850b01ec26f84dd05760a1229dc24506260e3a0d0c06f009e024c26f81a111da146404e83908a3301e428f85df0a7613740b3816b02da043c08c88dd0066055409641a1841e01e402780930a46173c2b684df09ba0f5c5e3824b06260e5404e82b502d6246c0878c2881df01e4037804f0126050c26e819d0ae205f40b3816b02da006c08780ef0a3206844a14519857e027a0d0c5210bc2140428f85df0a3201bc02788e3117a00cc0d040ef80de013c04985210bc2140428f85df0a3222bc01988c111ee22c410780ee9183013c1eb815116d522be29085e10a02147c2ef851900de013c47288af041e00bc077c0ef010113fe26f820f09fe099c5a7895289ff01e402784df09ba09140338313005e00cc1ca88c111d2027446942898352309213bc4e509ce1374163845708ee10dc408417d833a05f20a1c143125906de02784dd00f2158c0d3852d11f605ac100816d0336043c08c81df11ce05440a0853f0bbe15540db8203123d0686040827701df03bc0064143982e050c0d080a1014e30b460341a19786305c60f81431266066403d8b9f021601bc02784df09ba024c29185cf0ada06840dd8c11186630ec49d41a1982e2e7c037810b1786307c0a189330332013c04985230b9e15b40cf8c21187224aa0a1cc1f186a050c05280a1014e301c0d08c2e8287305c60f8bc3186a24cc03d84df09ba027414482150416063c5b78b9f021601bc02780930a46173c2b68bab034213fc0a18c3d87ae23ba5d5cc171266013c60888f1175624d261acc1f186a029405080a7180e080c6174c3b85620a1227fc93311ea13fc48b4c35982e2e7c037810b178624cc0cc804f0126148c2e785430ada137426f8c1f16de308461a8c3989ba137c5b78c33124d30d661a8944986f077c1004c2180f6137c26e8c20986b066402788f9127604541eb820103be051a610c2b118420a22619c04f04ce01ec26f84dd0712091410582869787305c5e18bf9120630b610181ba9787305c4998c1f00f62e7c085806f09be13744808c2d013a063c0d3819d051230444788913042a0f5c0528153178624d2616c901183e137c26e807b185930c61dc8138985f22dc2b7891a985b05ac0148286984f02946134c2b840624e227fc15309fd2f6e5ed854e97ab0af45ea4bc7853a013c1078bc69847013c5e3c267048d24565d4853f000a23ce2ef83d30aaa308c225408782da021a0a1c04f05562f1c0a148b7814a028445b4143809e15b42a1824704c623cc48a811502a6050a60acc1501252f0e1318bc29853054c5b54c2784062462612c4dd00f205ac00d8079013d305e60b892c984711540de4c21803a027a60bc4df09ba305c60fc359125130765e98938983701e426e81a902d600a426f82bd0511306615b84930916137403c85630352113c229845f07f1305e03d82bd050930562918bdb00cd301e49e893b11760d6460345278a4e024a609c5070552243a5cec4df09ba2e72608c4df09ba24dc49e8b6f06b224e24a0c90303322502607c04f01a5303618d88cc9817104c13d43f189ba0fc25e1c04f17852f5e18d8bd68a1314244a482a5129d30265fc8902980f15bc49c4c0597f6240a490c92107c6245a5fbc4df09ba0a9c155893916de24da4a6c941033623c2452c8a512992eae1eb8bf696d72eac0a1414596d60512601c41312052dae5b581bc8b93179c2e484889803013c0a8803300c52ffe5ed855697fb0f4c2294bfb8322244a1f8c3f108a5) (ReplayFast.packedGroup 6 0x24e2001c29f053a05f4142894280030b1c46680ef09be1394273800308ee00240dd89330002115c3bb806982a623ba000c001119a000c00481bb126603cc08882c709ca139c23b806f01da013c47680690126042c46b8b97123d01a602784dd0a46173c2a1806911fe01e40d3816b0402237c08781df02a20502034c4dd09be2dbc48c80ef08262214166883280130b1c46684e509ce000c23b800101de001407b80ab000a0b1c46684e509ce000c23b800101de137c03480090212023440640098006253400282c7119a13942738477000203bc037804f09ba24cc478800908ae021c0a9807907a62d1c5b5816d17c502ae00282c7119a1394273800308ee000407780ab01ef2fe4004c4df09ba24cc49b890308ae2dbc00440ab800a0b1c46684e509ce000c23b800101de01a415f880d09ba137c077800100060b1c46684e509ce11dc002806916de253404e809700de013c49988f11272115c0a98885168e104c0b68167120501a6249848b12920fec043400380020b1c466800300d222940334069919a01a4055814505122ef2055c1af0402077c037804f05860b0447a894702a6064c0858bdf012622a44824069922e0b0414483f1028a145447f400380020b1c46680690006019a034c00109be000c0348109101a24dc046c8c9119501a6000800500062334037804f09ba23c414481530326240c08a88af08a6112404a8455168e001e0b6817102de22ec28188e080070b0449b4001858e233407784df0926122c27284e709ba08fc0038477000206ec49983fb010e023447683d708662202000c00309be01a400380ab17f2250407788cd058e139427384770002244a055c2c7119a1394273800708ee08fc077849309160fec4998913010f115c04640078006099c16388cd01de137c27284e709ba10bc00381af089e114c23d83fd080220c441b84a3167d001e46682c70006019c26f800700d30e44406406789ca139c26e85b2800f099c466806f009e001c5fd80930a3e177c288800511e2054c0344007800a001c0c988f0800f000c037804f09ba024c4818c1b03522ff44054005919a244a001c2c7119a03bc26f84e509ce13740018bf9000a06ec23b8913000e203449989030576115c004c93908262212003c0ef119a000c5fc800503760b1c27284e708ee244c4a0800184ce01bc02784df09ba024c28f85210a46177c2f085cf0a2215f429b854d0ada240c00081f303e224cc44f8457110a0b54208843706e6308c12484b30422171a000c0ef00de013c26f80f7100200040038067036a057a002c003013a0b0c002880d03322342002c2bd0586000c5fc809d04ce08fc46680ef009e137c24584dd092a001410081df03d20ccc0438009032202ac433815d0fe9002613388cd00de013c04985230b9e15b42988009015624b40df8c0c8157247c18d88c6810f08fc4858907118a083c055831b0a6a159c1224005857a0b0c04e8267119a01bc02784dd000a2fec049851f1016177c1e9857d0896115416a893d0a46173c2b68267009e24e4107838704890016604800384ce08fc16388cd01de03b426f84930916139427384dd010e11dc1fd81110006042c499808d08ae244c476891f000a0f5c15d8881082614ea046c4df09ba221421b8882800b027402788ed11be23641eb81510009000e466808702220274037804f0126023429185cf0a86000c100893303be2f744774003919a021c0888267122623c4037815300060f5c4994111916a24ca046c8cd09ba027404b80ed058e099c043811102ce05ac0b68029047e01bc02780930a3e148c2ef85cf0a2215b4046827b058a068447e894f02a613fa13dc4df09ba0a1a088c23f0916124c1fd84e509ce11dc458890e811b23b446f892302222302043c09d04ce233402784dd0586021c046810b101a23ec48f820102a6077c0aa89151215055604e809709ba05ac0b3810f02da2ee2043c2c3013a2334037804f010e08040ef815511f6247c0a98193012622a44734155919a05540ac827b177a14560cb88ec84f7055404e82bd119a244449481bf80de013c04985230b9e15b429085e10aee099c077820f178e09ec12283d3062619040ad881082ab027404382bd012e099c466806f009e1374472816b02ce043c08c816d11ce230c0c988f711ba00cc0aa80670a2214542ef85cf0ad6155c5e381bf07a62f9a461c09d119a01bc02788ed1232237c107803302a2019c28885df0ad613f4122800d06360c5405788c7123a037446148e789ba027404b826711ca059c0b682bd009e024c29185cf0ada150c46c8641174e0f4c0a98bc711ed236604e820103be025c47688df02a22362472c04f09ba23fc475819302a6024c00188f30a3d021e04e809704ce2334037804f09ba021c481816b023223c448988e10326054c0198c14810f0af404e8097119a01bc02784dd17f6024c40583d308961154478893912260a341458153168e22ec043893491c724ec159893691ab0adc160894491a70b0c15b8950919b080c49248a58582249a06ac20f181500261228009041e0354466489790f60e1c433481189be1fec1c387f4901b042c49e480b8a46173c2b68bc7127106de0db890a8f13137c26e807918061aea231c4dd0346118a284c4df053613745e985088f0b01e40ce809e82fb137c26e82a1053a))) (q (q (ReplayFast.packedGroup 6 0x1a019c03314d10036042800d014627ba006c0851322038c01d8a87007a04540c881610a9e2eec1b283d30152022c029807101be03a450a8a3715fa29a457f80af0072034c18b8319001a0c4c5808af104160ad40334085950e0ed44f78171022a01c404243b580d2264201dc16d0076020a144c3c90471030629480c08103146c0404219842608e210bc16117b6018a096c0810a3a0582089c219042e127a019c191006605bc08981610a9e0a24096439583d209dc1cb4085832202121b3c0cb16a90d960cb854086c709c45b34063809e018a032c04f00c905860388160848f0154123408180da0202125c0550495034e02880d2860b12941824303894a0c0a180c4a506010d8625084cc86bf128426842ff894a0bfa1a5c4a3077d0c9e25183ba85ab128c1de42c58bae172a154c5d70b5d0a962eb858a8547175c2ae429d8bae169a0efc5e703bd00362e7800c8513173c29e417d8bbe05f2143c5df0b710a162b48564850715a42a4427b8ad214e213bc5a10b3d09762d0859684b716842c642598b42161a12bc5a10af509562d08574849317142db42458b8a15e2108c5c50ae5083e2e285a883e717cc2d641998bc206620f8c5ef09c507a62f684e283bf179427141bf8bc6138a0ddc5eb09c506de2f484e283431734244400d8a0a00320ccc501001905f627e800c82d7016c5f94169897e0d2a0b3c07916f1059602e8b4c8293016c0a4416380f60a0a0afc4dd0835053602d814c8297016c0a5414f80b6053a0aec07902d5055603c8162828f01e40b2414580f22d120a1c07902d1050626f83608223137420f410f89be0d8a07dc4df06c903e626f835e81ef017412b40d980b20362041c0750105022603a808881eb137420e40f389ba1082077c4dd0831035603b80f88157137c1b3409380ba0962048c05d04b5023e02e8254811b086c5b04001800222b2043c001115502162a5816080e70ed4015406b814a2f42034c03b00d5019e02e825c80c30e441c982f106c9017e275820880172b0c0a9899080130004451400780ea0212002c1170271000600080fa80072ec4288400189be13740778001014a029c0028007116e246c03a856f184e002c4998003122e0acc04388ff082600243ba400b835e0adc0a340078406001600380ef0002028405380051276137c26e88bb126615bc49c84130eea001c002893301de000405080a7127622ec2b789390826137c26e800980c220ca003c001014a244c00080a10285001600080a5000a0adc2318912800b0004053893a800303bc4668007053602440028001126606ec04982ad17b2021c609815300bd00060028141119a000400380050012137414d808f01de01bc26f891b00ce23e40a98b6d0e9a056c3ba4009853601a4039800b17aa241c15383d512150016003800509be13740044005800e0a6c00283f117aa24dc1528938800b02ac002808d000e023c048829b009e137c06a8bf711e224f449b8153072a0c9c18988cb0162303c29785330bbe16ec288854500c62efc01a83d302890356003829b09be13741528c1c811b001c26f84dd011a002649982a900121422049c8b912450236003890300e70a6c1444069851223fa003c8cd01de023400380d5126606ec088807300d2017e027805f09be124c24584dd0e9a1dd421b815b082610cc3b988a716de0fea039c8cd000e03540dd811112660234077806f01da013c26f849309161374079808711d6054c3ba843708661dcc1fd823f0a0e01cc5e2809301ea2d1a079c001011a001c00588cd01aa06ec088893300de013c15a80f30126042c0db40f3800e027410081df011a233406a81bb0222240407b804f02a60552005c909034e002a06ac007011a000446681af040203540c880f3021e05065e0892e821f077c03788f903d2019c46788d511a602c40848bd681e7023406a8191000e06bc10081df000201bc02784dd02a62ea42a3853f0b32177c2928555012606f4085845511a6113a06ac007035e0234000800b056e2f04043890c801708040ef804f09ba242403c85630a5a05ac47c816d021e054c0c98bb8800f023400088cd01de01bc02784df09ba05040798bf9180a024c29085e10a9a15dc0ae815f01aa24cc49b8b6f12721e242098c0b0016001c0b040d582be0574000814100de013c46680f317f2301404985210bc215dc07784df09ba24ec49980d5127201ec61d415f981203ca0aec00101e613740d6893b056e114c1f2893e828b2d4449a40f381e6000449d88e305ad03ce000814100de013c079894d0126148c2e78543011a0514478893302a60f5c5df4145891603cc249823f07f625340008141011a03bc037804f09be137447889031266054c03c83d711022dac087843302d205b45a340f7813a1462079c0010282233403784dd01e623540a28bfb015623c408a88af01ed0516000814101e623541448902828309dc40640f381e602ac4668bfb011a01bc027809311e2148c2e78543056e013c26e8153177e0f4c07bc44908be24fa079c23f0156306448140ab800224ea046c8cd1221021e0d38c24800706ec476892309be124c24584e709ba08fc1eb83fb11021ffc3b9815100060564209815b12321ec42b78188800723fc0d388de8003233426f84dd058e000414d8091053e0a8c14e8b9d117a0514001800996de) (ReplayFast.packedGroup 6 0xbfe1b484f90626157426c833501a20d54300863503f6129417181e904b20bfc114863286ab0da427683130aba034403d807500f207e41aa8499093a0444181860b0d4601fc0ad89d88607129427e830286ab01dc03d80ab070207e41b484f909b2034403a807906aa182c03f8575094622cc34f815b02c21a8a2bac33503d209dc1cb82cb0cf90d561b484f909b20cd425281e904b2146c05e83548abb025c03d8077091e0e4c055435586d201ec03b81db093a02ac1c0825c86072da428d4107807601ec03b86630c5e07e432c81070caa034432784a506e207a412c8b7f0ca60c0c28d8381017a02ac24e81da860707e41b884a5066e0972083c1070c0509762968398836f0b5c11a82cb04522b9a083c0f116fe19641b583550c5e07e404b8077071a194c5fa838304ba236c0f4403b820e00ec32c412781e201d403b857e807715d409381b7039607e4250830306de00ea181c107024e034435c41b781a2183c25781f909420db45f841278aea049c25081b706f6161a0dbc575020e049c34e807b00f21b1c0b086c100ea008c008807f0ab9049e30581cb09420ddc09381f909420ddc0db829d03d2096403d807902c218541178b63064e04a424181dd017a0c0a2aec23b045e27b20d0c07b00f2058408886c1073e08bc0d0855784b20bfa13dc42909dd041e2ba81070c0609ec00880210aae033c09c81dc8aaf0344307836b0942072c03d807902c2049e09386168a9b1a8c0b0869e84f7180c3058371068a15da083c57503f212841ba857d0a9a193c0f880d104f61954078837500fe041a2a6c57d06ea15d40fc84a103e2077c14285d30aba133c19f86970aae15340788be08aaf01ec03b82f10aae02aa2aec01f0aea15f42ae84a106ea07e40df8b3b03e20a140e584af03ee03c4068858b17ca1aaa2c5c0d1012e01ec03c834d07222d74279842f01e5160e08880f3084611422aec4a106ea07e40f882850396160c06885870aba07da2c3c1cb024d160e09386a28aff01fc4e6457d8aea0d141ba81f90af712840ef85798ba60d7a2bbc1f909422fbc26745758c5e15d430084af0c6a07ec1bc863b083b12841a2841c8aeb034431c8601012a01dc07882011495040e03a8079085a040a2b9c07500f207140f1456f89da06222b6c4af06c115ae25784ab0cb9155604b807b00ee15541c9810e8ad312845f8456387460b522aec55d0c2d151613c835a81a301ec03b837d05d603ea00fc09501a2080400f80d916fe151430c43dd87ba127a0f1c42b0311040e09a818a81a3040c06885630c0612bc0e581e30a1e0d822b2cbcb09e5049e0fc81268ac7025410085448abb03c435d450f8a1e177201dc0f1007607da2abc3811799155603d80770a9f0bc407d454d8d320d1435c450d8a1a0c02081c6050c8e007c06c80d116fe19e42578103066a037426585d10ab6078c0e481da858b0b142fb454b812a071a235c46b036d152627e82fe8a8f128420e454380fe27c2081c01f01b22dfc33c807500ee036c33785470a85040608189c902022732081c105020627fa2a3c3490ccd151603a807701b6292c4f580ff1421150e50c8a5101fe27ca2a0c1a5023e052a29fc53f022e05ac2628203039a076c06d81ec8a7f067c207453d8ec608ac3a9412782b606fc2b081f4824b0494093849e881f045c0a540b181620d5a0a3c40f028d14ee25884f28a732ba41368b048a6f0b04048419d833a05ec08c81548a6b17c42e8453386962d0c1b0453188b614be28585d88a5b09dc0f4452b80f2069c04f42fd84de0bf4032852b01850d5e02883568a530ec4292c4c5093d148e19082bf012108f615c823c849309742fd8595049210cc20a847f09e1119623284ce8a43138428d83870afe147e59d84f08a3b0e8416a451b85c60cdc180451585c6145228cc2770bf5145619b850997ca0c042c185f68a0f10cc2794505884613ba11ec21b01ed08ce11980170479140e0dd850b08b9140610a823489ff126c1e844fd84b207a2273c4bf09b113962fd84f489c70e141b5839889ab0df4175830c89a3174c5f544cd8b021694193848305fd124e06b84c70665122e26381ec89130ea407744718b360e5a20cc4190b3911b62ed84ca88d7160c18044698952132c232c5d1167613d2231c5d30995108627d84ee883f0eb41d5802a81f30bac07c441d97de132a20dc2450b2910662ea84ca8823084c0474045808a001a085c4110212042a208ca2d021a295a085c10b147d091e05380a1014a279201ac3af01dd000e01a8263048e000c03243f184c609a456740b7816e03521f7c0bb01a902ce05980d4876f04e40e781da82c310940b04073876e01ca1f5c3eb07de127a10fc21f043a127a089c1130469081e10384ee87ab0acc07b43d3839a07621dfc46d09aa1032005c00b04062b5a1dec3a907950eee0d18461038d0b6623782d8876b11c423484ee8083010400343658306044424d81da862f0ebc0884217887a027a005cac300162aba0c8c37703e105861d48110825b0ebc1fc400b80162932069c02f00c5022e15982d6810b11ac23284ee807715840df4033842608d2006c1af08a1002e543800d0066045401d80e3001500ee0c889ef142a05c405180ff006e04b2019c06900150036019800d014a2a1c08a819113de05c401782168067003401980398086)) (q (ReplayFast.packedGroup 6 0x834001457d80ba015c4e283d7136d15de350813d0c99153632b813d0d8512fe04d84bf07250c662a680570ae2265c2a6857100b201741958b0d15ee28ec13483190cfd15d63588651027a18822b8c09b00ba01641c98391097e0bc4197456b8726265a2aec09b05ad15361a7809b00b60e4c54681010a9a026c1c9805d160e068457b83d716291536080809b06a20d3c1c9809b003a003c58382dd0802100c34586a10d9e08e41168aea820304042a4c4910a2b03940ed4501885a04d427fc4ff03b113f602d8059039a07ba25cc05d00b60e9c1fc448380ba015c4c7815114cd068604d81a088f32d9407b4475858203da207c3e9081d1176091814888a701440868be8882b11d42748478880b0ba41dcc4c7093d0e7e116838d87460c9a1b0c22b064d09261c28249090612042b8841484930e14124816886b70dc41a1822d09990d561b88514847707f411d431784ae16aa16ac3cd0796012c280423b80fe06ec122829882d30dac1c2835a821f01ec03c831680cf00ec04b809504760b540338627021e041c1008453086a2b82087c23b0202019c01d8573021e0ee4203406780ce19741aa865b02d20e84193822b0c9505a601d823b05aa019c32e816909f216942df8095040208240d9845a86ab040c01d428395de266c1318afa80cf019c11d8095012e2dfc359820107261b141c38adc80cf00ec081806682af25c454182631509019e09e803b0476055c141803b0ae6025c04a844d04760b540108149003e008c25f806704022a5c2698a2f15322a4c54a843106321ad2141c57306a9055e09e84b900f601d403c8427022206240c580f5073e06cc094842f07b616c4141815685ab15cc330810305aa041c1aac40702010b562b986d30db21b741d282d50b460c9c115868e85ab1b6436e83a5097218ac09e81f3086e0f6a11dc03b0ae608ec0818404847702540108149007615cc11d86610c5605d436c423b807615cc03d807500f208ec1aa836102c2109c08886250312062c07a839f036604a4217845b05fe0b521b0c627012e0254314844d08622c5a1aac56b007615cc04b809500f601e41aa8ab516060d842e985a5071a113436a8413162d0e3603d807500f2058421381110da2062c1cf812905a90d5604a8021029200ec2b9809702ea0e341aa844c871b0254010814902ea05a458b435582d201ec03a807902c2109c32d8189031606cc094845b0a3a0bfe14e85c082d301ec03c842f086205a432f423b812a00840a486db0cc618b40bac13d151d05a621380f4821f040c3124105897a040627c84d681a300ec2b9867701a2191c08080bd019e19a40818671020a19e45bf866f0cd6146c2c2820f0a16043c094834b045a199a087c07500f206140d982cf08b9041608186710cd201ec03a8023002201e403b810f0252062c0ec84ed084e127407d823b0cea19b4117827915c9040601d80d10c8e01d403b81db03ba124409481350c0a04140938679095e04042b4412789f20d4426c4105807615cc33b86710c0a034404b807500460044334866f0cce08e416e82d1045a28844f6810516c5043e257822f0a6500ee01d810f0cf2049c32384af06c2034425085d303be19dc318809500ea01e430e81c7036a278c0ba8aa881a3034433741278076043c33c84a10c8e18c4093866f0ada03442e981df00ea01e455a817513ed03461b8836b0cd203443364127807618c43238095002200840a4861d024e04f433983fd0ce204e4095809504022992093c63100f601d40088079004229d44e88a8702e205cc53c8a5d08de04e41e48a8905162a0a087c03b0c62191c008802109f2043c09384d702d219cc17f81690ce618c404b809500f601e433b861d038e0d540da813d14f605845398675089a104c53f43558ce219dc31880950022008430e81c7027206d4095813d14b50bfe201867102721874095813d14b905a63378631012e0254008802108020ffc30e86670cee071c16e8671027206d409582d114c1049e04b8095097e12f42ae810716be19ac33982ff0cea114c21b8b14820f025c04a807b00f2123425e8582807700ec083816901a21af432281270c310c0e1b884a50b0d05a601d810702d106de1e6849b03b105a635486cd012e008c00881b70d25041e1aa810709f20e340688169060618321c6c107071a2dfc306438d820e13f2181c09700ee1aac1c6830289fb01d4011801116fe18dc34b868100fe08a411a89ec86ab041c04b8075004600441aa80d116fe18dc357860d0d2e08d416b868100fe08a416589fa86ab041c27e8b7f06a913f65bf86aa86ab0e1435741078626025c04a8107071a080417f8adc860703c452942ff870e0e2435c41a188be0b72087c09500420522083c31309f2041c03d807701a2157426b84d9066a068408780fb07020b8424e82ff0c76180431a835506e207ec25282cf07290bfe27c84d9012e01ec03a8023002201e416b823505fe182c34e867d00fe0b2c4ef89fb02b608ac2a642ff83f20bfc1b8830285ff0cd4309868706f212940fc82290a91068627c83130aba136419a80d1020e12ec0e580750046004403c84ed06d208d417f86870c76184c34e822900fe129417181a113b6056c36343558626025c04a80230022008431a86430806100431e823b0292186c31f80670c6608bc09e82411535) (ReplayFast.packedGroup 6 0x12cc290424b858e092a061c05301850926219824885b30d3c27342a9884a12220a2c1a502890a8e0d4809e833f067c0a7429f822e0532144c49d03dd0a1e5818b1708262ad2125c26704950a0e21a84331089090e12189c106c6270a121c305093106e61a582ff08b5068608c813883330bac0a0413b876600aa084c4a90905029e27d8476813713dc26b409988920274225404d886a13cc2fb82a30552078424283da8037006c34d833f0d29006e1a2833b0d590066296839c801f016402e832b013613541c8400180ae0064000805912ce02b42ae81091326066414f825f131a006c086831b009a260c0538009003a003c11a8237060e0f14103404d80ae01644b3805b12e200740078193015204ec11a401b8032015c2ae89930596019412186ca8033066404d8267009a006405280a100360f644f1401b81360b640cc8267003202841ec89f080330664133800100ae002402e805b001e006c00c855d021212fc5448b09180201ac5358ac505120f24183813903060efc27740198332099c04d8019009b0b5c58440198a2602642ae80010332099c02c8a39015a2ebc00e8019001e08d41ec82fb13e2013406a8a4e832b2c5458084131565051e02c80ea81330664131805b1506099c57385170ab214441438bb70136026402e805700360b740d0845508de0a0c55f82ad07ae06540a981b9179210e40b68147155906660cc805d1582080c56a4199833201742ae8af30596016c2b58a8487e302f407543d9801e001a125cb1d04da2c9a113c31d04b611b20ccc05d00ae263a061c071022a0662026c03701fe030a000c09b09fa0b741ec82270002017402d805900ae0134007898f12e2259c4c682ab1332043418d820d034211bc141898307ae092c2b383f1000e255a27ec3d9044e017402b898f131a097c4c943f180da064c051852687b3026c16b83f104da0f6428d43f187b2089c02e8ae287b3099c113809b00ba0b5c25f4357886a0f62185c4350a75095612a8272844f00740078235044e015c1f880010136017402d80590616258450989fd140a286c16e846f069a0d5c506422787e2017402b8227061625845098267142d130624e849106650fc604d82d702110f0625684ca86af0c6c0a9862082130174084835704d2099c582435795ea0c661388af2860b09a41338b32848714d45f5410980ba015c4c7899504ca264a042c9bb051e2572000c4fd00ca1b2c18c83f1066a0004361824109561ab426585d30b0202141318335069a1a6c18283790c21021627e80650d96000436183f1066a12ac26585d116760c6402d805712e20f5c278400187e20cd418c84fd00ca1b2c084805d00b60074007835700020c2c1a9823909860f041fd842f1679000627e810906320fc41ab82430002026c02b898d04be264c16e83fd0d7e08b4042869a86af029c121c0650136017400e800f04ce0d5c2608b0906160b741a9824304710d5e133809b00b600740078357061608e414483fd05ba188c544815114d50d5e1318267013601741ab82dd097d0d5e02e805b0c4612fc541846f06ad0fc62ba83f08907132c28f85d087e30c6427e80650d96026c02d80570d360d1c1f88977044e26b412f822d137e270c35f82dd03420ff42be86c287e313f403286cb0d360d1c18c801d001e08d413182670136016c5918b1f153e0b74237856b07e10c66241805d00ae263c2b88318890713f42ba805d00b62a1457c82890906188a2bac0cf0211146e02e8af289332c9c1388b28821313f402e805b00ae00740078109140e259424c8a230aea289411b83c90a3628022bbc5d30b020c1224cc4fd0212126402b805d12ca016c503809b05ba11bc2b58a0e89330174512410981361264133810905ae28aa084c49904ce13f42ae8109145115ae0a986228213098c13482671442289c04d856b14060424144456b80b6282428dc1510c45126602b896086131264246832e810b0c2404244fd89fa157428d425584aa176a28dc0570596264a27ec2cb013613f416b8a1689fb0394165809b09fa0b5c58244fd80ba0b2c04d826905ae2bca260caed04c62be225fcaf30973098c573435782a62afa144c01d001e0a2218cc05d0aba2bca121c3fd098612e2084c34d072502c608480b0844f007400782348003026c02b84df0722000209fc42302c504ee1ab834d0bfd02fe2b8898e814f015c4cc406589fa0d4427c806509ae12fc589406580ca039427e406580ca13f419a8319003a003c053857504720ffc201834f02760b4405f86a48277017435686c30482284a05fc6c90dae1adc1b882e3171e2dec28d40a780ca13f419a86850cf60d3c1b88b850cfd01962b5803109fa0c64053833500ba013400e800f0aee04fc1ff82390ae217f4342867b00ca181c30f868906e2144c05f83990982166c32484cd0276089c0cc413f89fa15ac018857700b20d3c18c80a700ba01342bf8af71476099c05685fd00ca19fc3458511048605f409f84c10c9115fe04d83928aef13f41a7809b00b60e4c546456b89fa026c02b834f0ad515d602e857504ce09b450f457580ba015c4b2825f12c515c6133826d15c5153613389c689fb15c4586805d00b213f431185710656188419e861e89fb13e426c84bd0922139c2608b810afe15d42a683370aed130626084fc8aff016c2b88a8c8007)))) (q (q (q (ReplayFast.packedGroup 6 0x10fe27d842b038a11ea10bc43f042d13d627a83d2890312041bc846a8a7f07342d741eb839a0f4c104853f03d5189e03d82bb013d13a627482088c4b165c43e4623838a0822149c55704da26da13cc36d04f20a4c2a241e983fa07a230cc61906f20dd442f4621835e027a1e8cb8d0b850ea61d483d088eb117c1f9c2b705b90aae155847487db0fb41f9849e8c3f0c841c943e18586113a1eec3e107b9155e2ab89ad04ce2c7a2abc25f04c626fa191c323063e127a0a8ca6d151e05444cc43f584ce097c4d8415b85d2155a03bc15b00f601d403c807700fe27744e5827901e219d2087c427021d08de248849b07e9078e03a807903c500460118011046d187617880aa896310cc258461b895a0e362b3838c8c331c941b887368c2f01e403d81608c2b07f41ba81de8c2715cc01d431797fe06f214cc299062e0d2a2b2c4b503f61592266c427075e057a0a4c08d083104860d58b99029204840ec4463835611720f2c4cd08c5048e24f83fb024606ac0f281488bdb09b456741d383a600aa287c4af0bda143c5f545ed827a17b2308c4ad07062dda0fac1cb03e9151617385448c1f10ec01a460d83520572305c2b301211146252837903bd04b6227812d08a1181e0d7844e82ab04940aa4605824a059a300c4c90819173625784ad0f850696038806f1395047e08f81a50291147600284f5839a011c0ed448b884a18020d6c42b030d053e0d6814e882f075401580c503b50cee171833b082d0cb60e685cd09150b1616284f4864f1274248832c85ff0b34115845905fe0c9a21ec51f087a03ba12ac25509950c2e1858bad0a39180e1b784ef83f6077a054c0a905422e9a157c04b02e50a9e15382a1055e2cba0a6c12302990bf601882fc840b081427746018752057a0ccc37d03310d6e168835a8bff000433f45fd84c62c822f9c0010be30e1c33f45ef86e20d141cc450d85c6143426545ed8396078228cc42b09f6071423944b1836a12c200dc31300361a9c19b86ca86cb04940ae417b82f60d92058c06f01610e5e1cb851909e917ae0e0809e8bd316941a545e7809208d22e2c0d903a2076a279c4f3103a0d2442d418d831a062c0e0815c8b6b0e145c141d383a61712242c2b105ad0d5e1ab8484888710ec221815c8aeb15d42da887e8bcb0bcc11145e382a22a2a297c4c70a5d17861e482228b9b045c2d74471877e00041a2868485db08c4176831085eb130c17a417783be0e04238417380f617320b7c16f1556279c0b98a6282df17840b7817713c117864e7817114bd0ee617883b885ab0b5415445df8232050a2eec86b04f221d22e6c2150055171e2e387e9068e1fca2e3c3450b8d0d5e1ab83490b99175e4ca8ac702a62a2a245c0d70b5e122c0a5c1ab029511d618d80b087ab0f5423a841480070f5c00145cf8ea60d543ab45cd8f821f1c1a287cc8b97084c0ea45c786921f8a2a6cb2b0a9a2cd22e2c4c705e917063d183450f3d07560e781d10055074e0e981d48b771e9c3d983430f5907560ea802a856b0ad416b45b98002187a2dbc37305960e722dac38710d516ce4cc8ac902a62a3a2d8c135031916be2638b94890b12143e845ad90ba21c419c883e8b4312a42d045a994be29bc2098a708b4f084c0494531886614c41af45a1896612d43eb441b8986127c09dc3b102750d76014813882fb121c1ae412b8256106a060c17d018114a61798528882f14341af429d853a105a20dc4cb1686158a149c41b0525167e1b6876e8b3304a40ec4597870a0e1c43444178746105a2cac81906aa209a25fc13d154d0d6e1ad84be84b309641a54593835a1172297c2f3093d0b6627c833706860b644154315862a14bc5c943cd88520f322c6c43308b1005600a8029046914961d385248a0706d428144858fbe0d0c3e643578f9e0d1c3e3434186820d5c242858c86830d042ca85928683214442f8341102d165619d83471049164e420833910e5163642c833d1041162e13c857c8b0f10cc0844585813a071a124c2790491160e16782cb106915fe16782cb109515f61658b2c875b0eb41d38478896314c45f54315886a1162182c2c1011d0a56167807f052907ce1d0851d0b46083c59d81f30bb212c41828315172515e618e82a50b2514461c285108aeb0e241c288728ad70d34194456985960e5a2b3cb430995157621483a707fa0f2a2abc4c3093d14ee1b9837b0e5d0f6e21583da873f0b8c116839f0aae16aa29cc22f099914d61c384f08a5b0d143894297898a07ba12bc043010507a603f81e904ae0a5a293c37706f60dcc38f4521899a15e21e6c3a707fa0f3228fc2b1057a11da28dc2b102c509761c3825c8573086c15c81628a2f00043424419897a0fea1ccc419073114461c38864853b16d414e838c89fb000434844f785e600aa23fc47f0995096612c85aa89e70d141a3883c89cf0d141a3883e89ab0af4227401985a2006225fc5bf08b112c6258843509e112662198437108d122621984371119121619f8349102905a6172816885eb0bd424f44838a722652236c22d16e5119604783fa88970a0c425444988662cf221cc343066e20a21edc1c5014d0f662548568878b0d0c1a2884c877f000433d43b3867a21521b1c11f034a05721abc343068a0cdc416404d896204f4026423b86f608ea1a7c4b508c90c16258835685d7) (ReplayFast.packedGroup 6 0x8ee1128b810922049c11887990fd620241658707094208ea12dc6650055083606781dd02fe012c618420b888218820e9c17f03a6089406781dd02522e040e88517171a0344025802b046220142488127100e0d2c10785d917d5074e5c0849d019e2e340ee87bb0922049c40387e9095e04a4187833503a6140440281ed8456159a0e9c517019e07745c0849d171a1eec2488127100e03443f481d301820c3c382833506d212bc3cb81fd0a8d074e09b81330096010c402879704561c1403f89ec82ff073c5c0411b88262b0a08ac0ef0319037e1a980c386822c3a038c89309ce2172037c07100de292205dc4c7065e0c2424a849d01750306177831080ab083402a40bb8a5e074a05bc06f0555015602a82ad129502be26281cd03d902b63e387dd04821f52051c62100bd02061a383450f4501ae1bd83770e1901a60fe8790806f00dc05181710101014e50b80ad016e293c0578059171a07740ed801f023607440348ac5030206742e189f115622a2401b80ff022a014c03580bb13260304105802b00962b9c1068af301b20c9417e8b04818302bc03780c0817700f40ee406b8142030a034c1db03ba02b45c6801f016e293c02c8a1715b202ec0998b9903aa2a24105806b00d20294061c0df132501ae50b8037007227c2034c16d015e02044f8817f1562030c289806b00d2264a040c0af01fe020205dc1db015a2b64248849d03ba285c05b8a4f015e24ac12b860513e22ac401b80ff014605c404040ad815a00e40ee40ad83ba285c4f88037147202b405d816d03b6074406a8a4f01fe096c56280a3010102ee05d8ac504b7080c56c40bb817604640b38ad8817727c450b8ab104b603fc52780d50176076a12dc1710146285c01b8a39015a0202124c24907422282124c3a106c107de2a8859103ee121c5a0417d8b6e1c420b2c38502c900d6223803482cb03c41b7817c81a702840694155870211a2095c491092e12741b240b98172036207dc0d501f504260e7808e819b0b9c1c4831c818f1f141b983870ad1023e1a6808d011e0274182849b0922125c24e8155019a0d341a8805d011e025c063825b04f20cd41398093060a059409588250952092443681090a8a21c2124c22b071904ae254808f057e024c1828165011a0cd41c2858b02560924415412b82120f6c41387a102561d52139c27310de20a41c2863484b70cd417d823f06da18ac12d889086db023404782bf01f2059419a823f06da03e41ca8872844f12b41738383044d0e562ee882d0aea15f212dc38305ce12cc18e825b09c90db62ba84b304a909e619a8273847e12b41738389044d0956173857906d908461c182cb04f10336108834d011e023415f80f906a20cd40668469106d042624d8491079a0ff41fb83d108290336108834d011e023415f80f9013a024c1828351066a08fc139886310fe12a408481a5055221f406682cd04a9042607c887b0a2204242c3887c821321ec1fe83950211144643c80cd0c350e56598841302ba2af2139c34d011a023c15f835102ca0c14108809304e60694288833506be176c13b83948a2303e404e88870a6a0b2c2888b2c8a6b0b2c59b4273811a023c15f80f9013a0c140b2853504e6221c44482d108662cda139c08d011e0afc04e830502ca12a407c8583165a2cdc13985118826057455d427386e6157c4424211869a023c04682bf01f20274049830506a208fc29a85750b3a0cd41088575094216741af85d305961cb41bd84ef0ff5084644b84a90a8a189419a835f0bb2084413982250aba14422a2c2cd066a132c2ec850b0b1914d624d8491092e12740aac0ef084e05540794511819a08ac28840cd845621e2063c0c7019a00aa26fc4b30a690db61b68544887b108c21e44ab89f2188a232c2bf0c3d06b60e281ac81f30df407c43bd884a0ef20d2c4230c1d01b603681a4877312ac2a3429586ea0a521d6c4bd08c90eae26f83b886370eac1d6421d842608741884281860e17544ce89690502267c18d882304be268c4d282df08de017a140c2811342022c14589a28bab0c1c569859d04c609b456a808b15b116764118387105d0a8e077811105820a8a2abc047170d0a26247828885270a4c2ab826904ca09844d5429385261674137826b1369167658c8271134d0a4e1498b1a817f02fc579459b89f218c20f2c373045e0d140f2447f86920e542cd859d0b4a175423f83608c730e1c5e743c196ea0f0231ac34908d111ae252846a8a730ddc29c4623897a136215bc2b70c410a4e1498b248aa713ec3114541956e27e40b88aca886f150444d8437113915062198435113105e60fe807f06f6154c0bc44738946129440c436388e616cc2a0843b06c518c60ec849109b10ea621283a88c5b18c41a2862d0c6a16ea31bc1cb0b9118d619b8b7f0f4118c6316879e8c5f0cb41e9462d86860d2419e85bb16fe1ea2315c875069a21821f2c33f07810e561b9856886d70dac19e83830729053e1f2814e82fb2e442fa85510b2205f40fb462983fa07ec3ce45cb80ba172a29ec9ab051a26a227bc21f011d08a629e84f704521d6227bc22f0a79013e027815303262e8a05ac0b509ed153e059854e85f3087c04942f785f20bdc5a445af87f610bc08445678ace0d2a012c983158a09b455f4013804a004c09c450583f6151a23dc4dd0a09)) (q (ReplayFast.packedGroup 6 0x4f60008784825b000429541278002070a084c00106cd040e0008b4881fb00045a5409f8002027a015c001005503ee13a80aa81f30de41b88712818f138411785208183073427b40738b8e1fc2032c27503490176257841c80b704a40d640598fd61fc43db80c10fd1015e0008072803714f44ac400180022dfc00080650be6145a007c135085a06da000c5b909fa003c02c80570a2e0004189801b06a60f941df85d306e20b8c2c083f1060100062ff800f00ba016c02c800108e2031c324828902aa124a063c51708e2133c2e8855b0ba6160425783bf06e2031c18082e1090e0554257800100ba016419984c30d1604f40f040c7877e02f42f78381018e076a007c0f90bfe0d3400740f98626145c19f80010be211a2067c20315b503364ab82911319031e02e80590981030625781e4811f132c01fc5390ba5003e067800e803b030401f8b8103a212740bf80cf03ba0074188804b00560bb41db401d818e030400f834d066a033c5c0801d0922049c24d8b8d02fe0774276836906fa0c1c1e58139002e023c0a3838f0b4203342a38575162503360fc81fb0dde1bdc370850f0de501f603e89c10bfa2c9a063c0c11702127406781dd019a031c18840cd80960f241db40c7819e077400f80f9171a2e041a6820302fe03040b3803f066a127400e8491024e074424d84ed09d60da41be8201013a06bc16b815f08ee2f4c20685a1020608fc06380cd01f611a443f8583072d03ee2ba86250892225a066c0cd0aea0e241c2854703f21eba066c469170617dc2fd82a504ee0334271887281f3007c1a680cf1702127400e81d102fe077401e80f9055e0c441be80fd01c20df41c7837d15ba292c1408389070a03c439340f982fe033c5c681dd17021274248812701f605ac01f81d1093603e4081840d081211841fd41038792088c5a440fb80be082418884fb0792103207cc01f069a033c5c081d103ba042410e837d01fa0e3c01e80e115ae292c56e83590501031e2d080c70aea1f5c3ed82550fc1031e1af85db04ee03e43e980c70fb103e62ed82770ba2162427180cd0fa9030601f8b810922049c0e8817f019e077409981350056030410e821b01f2154c2068ade81f313b424d81dd040600e4151812b0add03065c0849d019e00fc0ee81350922049c24d8497020603041018ade81832e0424e84970922126c093801f007e033c0ee8135020603e428c8b8d028e0a7c0e8817f02660d3419a801d025200f42d9812d00be13a40608225055e03bc07d412d805600e401e849b025a109c077815f04fa14aa096c519028e1274094812b0ade030411282af01f703ec09682df071e05f421b81d281f306a40678b8d03ba2e0424e84970922126c093801f007e04d408181d102fe04cc015834d066a00f410080f882fb05f43bc87590ee21dac165861082fb0d2c5b181ed0b5607ec2a682770dd205f41c186e6825b0dcc2cf40f9885e051c14f849d0252126c2488553025a026416182bd02f603e411185b3044a074c1af81c10ba617a429d41d38f1a1e1c3c1876107420bfa0e0c35f0952176c13b81c10ed21dfc3bc81f30ef507061cc839d070a160a0d4c0cf007e05fc0ee8133038206bc0d4820d09d2062402280c0828f126c2488497093a0fe42c982368207103420485530416048a01fc01f17021244093849b092e12740678b8d02fe008c04a803b011e117403381030ae610341fc401f819e2e340ee8147007e007c01e80ea828f015c0a3403f819e07745c0849d061e012c18681d10922049c5c6817f055e00ac118803f03a5083e02583b6841b02740d180a283a713b4025849b027210340e9817b0222017c0d3820083a7074c56f41ed86962d8c10781fb0bb215b437c41d38256080c02281888257069c095403f809604e42a9803f05ae034604e8200807f0114139401d97021274067801d06220df41b4830f069a0cd40e98b8d01a2124409381d102fe077401f81370a02020c12d81ed041a1c0c3ca81fd0af50836250820d0f721c043c984cf0c2a174a106c4ad0996174c2c8849b093a089c59c823f04ea088a0f6c7f10e161fe4401879d0c520b2c1c1807f03da22fc1b541ed96b627d201fcb81093a033c00e831106fa0da4187834d066a074c248812703ba04a40e48b8d007e083416381ed10121efc3f887f91006128c11584bb05ce08441a582491026168c407858f034a09d459c41ed847607b43fe86110fed07b612587b9095e07b2125c4ad03d908ee3f286110fcd08365c0849d019e00740e8831106fa03f41b4830f069a0cd40e98491024e0774094820d04761f943f38383078108ee06782cb00a5083640487f10e160b2c115829914b203fc510407d84960fd44dc403f85be014c16582cf0fdd00760e980cf171a03445c08491024e077409481d10936125c24e817f044a012c2e5820d026a096c00e823b10121d443f8837305960a6403e803f00a509ce0e2842b087e0f6c0c48443081100fe16f803f09f607142a9842b03120adc1b18123081108ee06781dd171a083409a8225025208ec3db87eb095e14ca11dc1d3019e07745c68b81093a1244068804b041a04d42e5822502520d2411d84af0996176c13b85b684770d243de856708fe12b41c0856b0f71083606781dd0096074c5c680d1170207440bf820d0476096e015800104b5) (ReplayFast.packedGroup 6 0x13541f083bb0156060c1bf820680b70ffc20c808d010a012c10c40518122016c07280d10c0e08740c3810507fe12f40ed81dd093a125c24d80b902562e64074820b0406048c1d6820100a602342088017031e02ac0ca83b702da025c0f98051021a01bc01280c680df115c0378a911336054c054409790e20e24312405b820a0ffc25e84f9015a039410481db03ba06cc0ce8187093a125c24d81290b8607dc02980b7085e068c26a83e1089e0f8c1dd80ab012e04cc0aa8223044a03fc239805b08b606e42df87eb0c0620c202dc7ef0f96016c41a40ff85a2165c56e40b78832023423280ab032a165c16880b6815b12f40c3821d01a2181c0568515093a125c24d812b024602340558195016f0e142ce40ad81ca0344303821d030e12f40ed849d092e126c095820b0246014c04682d10156165c0ca409189f2026402784890122039410481dd143a06040c389f901fe2952048c04f0132122449880d101222bec05680b700d615943f440b781ca03a4105899b04ce014a027c09909f20754113804f01ca08240c381db03ba038424884d7080e04d416f81c700a602740c782d105a602441418a3d14aa2bec05b8b14809f04040688091030e075404c8407045e039407080e90416080c1418121143a266c096805303e62b2c0378a91162a00c4164810d009d089e2a484f909ae101c07280e903ba0f2409a82df044e014c1188209038e0274048822c84630344048822f81ca03a410581dd00a60f24116c0bf045715c412f898c844f207c3e587ef06061e920eac4f90a4603941c981db012e027424884d703aa101a10ec0d10725075607281db03ba075424e849b03a2178408141898e721cac3918189073d086e0d1844c842f0074430837908d5013600e804d03e221841e2889083e300745bf817782ee20a440e8337107905de0bb8439067221ba0bbc3b310b50136026801f109a227444882d101cf0b7c582404d803e0134426889d01ce224416881f1109a227444882d1001e1ed439d80cb05be020c2a140e7803e013439d886106f2129410b884d113a224416886df01fa1e2c20583a701ce0774409813503f6140c3da40e78986224436f80cb01ce0374004849f02aa204c12881fb02ee0cca10bc01f06a5013600f884d10c22254116840d04662bb200fc04d06a2007a026c04d0423040426d404d96fe01342558b7d0b3602642488b1103b6101c1e480e3089607d65748483007a182c4ca826315e901365bf8199009a07d441e8717105211cc25987ed03f618e2106c2e30a11082e06882dc83eb07e402684070332134c5bf80e503b6077424e8497093604a40fb805303ea0b44437885b111608b412c846c83ef11d416e809d056611741fd404d87fe07e40fb884b0f922114026875c83f303945c641f781ca0b7c02982cd03eb15fc44741f3947a28e422b8a3483e30b7c02940ed89ce03b440f41e583ca151a0ccc19906e20de439941e99322266c209897a83cf0e8c2d285c90ac607242cc40b983ce02e2027c0a5009d079623e848083970dc420e40818b76170404083490f5501a60e581fb00d1072e37f81f90de106fe0df81fd03f21c220dfc79b03f61bd20ddc4c3093606ec0aa40ed899203b20ddc25107f5066642d83750e4106462fa850681f703ec37181fd0e7906260c4872306ea21720c4c37106f21cd201cc42b007206b20c3c3ef0166076a0b4c039030d05963d281fd0e3101662648058824f1df43a786eb00b61dd207dc1fb03f21b8207cc4fb024e0822078c42d0b6103b61a48070807300e40c4408f8a3210fc0f2855280e700a400b813880cb0bcc0e9403f80b2210c3e687f109461c6c0fd884106ea00fc02d8837011e06fa02dc1fb0b6a0e1407881f70be900fe01f805910861f343f8871b108220840e58065106e0dd40fd84a3096a016c3d38639037e2f3c416856107020bc45f0822f01da03ec0f4405b83f6128c11781bf0ac207d40ac805b16c5019625184b50b6a0e1417285f5058a16441d083a302d22124032884c80b3007402c819100e603e40cc414383f6059202cc143037601640f880f981f20dd440b41f1895e141202cc0590fc506ee25781f28287007437c87c106f2050c1ec4199894213bc26841918a5a1c32063c59d070a0e24412408f967615845c1838117c203b40cc403f803a11cc047803f1042210c42787cd0fe2064414281f502b21c6c1bc8565085e10d42198849109a0ebc07984cd045e09d40f487a6807f023c239803f0b8e031c3e081bb050a01ac0f841bb8e1a01ac0fa8159103e15940dd842f086a10cc122881b103a0ebc07984cd04ea1e7c14a8816818f023c01f83450e260de41ec403f88e6031c1af85d3041600fc386806b09dd082e40c84510e29031e3f186fd06f215ea047c08f0fe207ec38d408f8286031c0fd870d0e2a14b404740c78fd61f8c2e380c6811f12bc04741f38e1a023c38a41438f6e07ec37c403f807e2faa092c233044502ee0928142810b0214146828b13d90216572829113dd006e00d808505160a444ad4001800202ea051c00101450076000801c83db00042ab41e580020ada0f0c00105ed07560008626816b000405a413b800204ea0e9c0010835070e00082168383000415741b7800218820d4c001083d05fe00085ea82fb000420b4173800205ca0aac00103a9))) (q (q (ReplayFast.packedGroup 6 0x12c054800308be06dc15e806f00b6054c00d405b958a2afc1458ac28007016c042851b014e04fc14d800302a626344ab82911325000e0458247157e2b040018aca811726144c3829112a90216042815303d10216554811b1595016e02d851b00df2a0c4e882911511016e54189d1051e2a1a025c3350526117c28d805b009609844c7405b84de09a4571405589f6082419a8b7d0922076c05e848d091e100c200857308560424016851f02d201340ac83db085e14dc1118225053a016c2ca8838804f0cd45be849103b6011c27d8b8b008a100c20081c508c211bc0c08203027202540d080db0c2603e401480b3012601b41498a81004e01bc15d810b00a901be042806e8027001c20184fb00262e2c5be80450922076c05e804700d20254067808b0bae02a2045c40103e901a65be849103b6123424784fb080610040e285730856154c084802d0a3e01341ed853702490136246848f01160492016c42b038a04b40b44013800e100c20084fb08aa134c00f801300d2011407281db076e177c24e820f002e00b40218093009a082406a821d040203440b1818f035e02ac05280c7032900de5058a7d148e275c01b8a76814b055c0468063014325844b7897b006e255a031c0a502a606f45ff8062811b2b0455f82631305013600384010806007c07283b7002e024c021820f09a601a430984fb008a1184237820301f20a6c029804d15c227ac56a898b15a60284001405595c227ac56a898b15a602841eb8054809b2a0c14889d0804f065c0cd8ab8803f001c0e2855301ca076c0958038800f001c069803d000f001c013804d033205dc00f8007037e077405e857b0e7621d443082e3042d007e003808d003e05dc587408d803e0134013840d0816023405780b78b8a03aa057c01f009a103420583c9026e04c40038177010e066405e804f05be0a4c414881d06762132046c00702ee021c0e6852505c206fc5c680bd033211ac0468860809b001c264804c804f007c04e80b7015e07640e780270a0102de00f809d026a02be20680de813b166c26d84ab026a101a00fc01f06a502561ae8238803f0cd4003801e811b06fc2bd4069971a073428e80dd03dd017e1ac8896809f075c06280c0808b170c5cc8208804f10b4022818c800f001c069803d000f001c01381dd009e1324020c0e50185001e02f804f09920d04300802703ba02f42938041000e13a407884ff044a12a42a384cb0aee01a2003c04f0992009c300852708160d040ee80e5019607640e7849b0922125c24e83d302d6001c05d83bb07f612a404685470b5202642f180fa80bf009c0ec8203009e13241a081dd01ca1804065849b0922125c24e83d308160b7c0688527008203c401d81b70952048c04e85cb0905009e02784c901ce030c07380e3026e04c409a804f09920f242058341015e025416f80b700be149c2548547004e0f8c1f485df007606c40be824f013d009e09b8131026a0a4c0b285870702031c2aa817d03c2009c06a8140816f013c2648341010e04d41e383c9040a0da405b808d06fe04d40c3803b043a078405540b78526173404ec5470892059204ac0af01ce013c2648341010e038c20583c7079204dc0988135036602740e38207012a0da40be84a9004e036407581d701820a4c2a3853102c902be073804f09920d0404380e3026e102c1e383c902622e340e684c5015e149405e80c5017e081416f829306fe02dc0f040e7809e13241a940e3809e132430080de803318643c687670dda1d843a38781094a07f400c40af971a036c05740d381c60772060c3e7043e2d9427b40bf839a030410f8b64813b103409a8bb3013a0b6a05cc1c1042a04c411c40b78cfa1a1c1aa8680815b2e641db803b002e03440db83ac8063275413689d2805f00c401789c88153173c3aa40999302271420989bc809725f44d9841313510126024804b03b9025e584899904da2bb2048c0bf045612e44c9406f96162bf42098ab080b7016c4c98265131d016e1348318802b2664584826715f1001e0038501085a04d402d80150c1a062a02dc501085a04d411a8215008a005408a404f809e0d041a9805b00de20b44208433070e2c4458682c3072501be02d8353068210cc58883f3059a2c1202dc3530682213c4498877070e2c345ac82cb1609013e0278b7d0b3612ac24884a7025202640ed80e300b612245888931133616b4037806b10761c4c18581911072077c09a81fd0f4501be137826915de169c57d405b89f2013c2cd8b7d0922076c05e84ab0132136c02d806f00d60a0c5888931080e04d431680910366116c2df861503be1c3c175870c812308245d08b710a8101be16880e706860cf4429843105be2c2a02dc59b16fa12440ed80e30956136c02d881f09320b64588405b80b607d41e4840680b70d0c19e885680a32c444ca8ac7151627cc0cd80a5062e034a027c1f9066a0144027810507fe016c03786fb0e3e1c9c39784b5094a0b8c0f3819080df01bc168843308b216f459d84df0e3a0d6c394406f8df21c3c38686fd08e61c5425a82e3074618dc0c8405b83121c62027c0510132013c38987310e3e1c9c39a8489074a12dc25282e3048224cc58b81910b922bec26981c905f1014627c8091097a041402880e50412076c0ee8181030e127424b849b0b8607dc029805b0346) (ReplayFast.packedGroup 6 0x314065802f03ae00c401d8135081a00fc07280328063130c09d81d300b203f408b840d0b660fe4026831f006500be06581d9039e00bc0be807900ea061401d402f83b2127400184c304a2009607280db065d004e0278052800b09440a3400180062dfc27d800300020014263820303d5001600081c5000600ec002801d004a004c12982bf049a00bc0ee81db03a2001c0818409003500be06d80e5019603142f3832716ca07640988409009600fa009c025000213ec00e80050006009c1c58012804f009c0ed849d09222fb2013c0db01ca0caa012c001038a00ec07c82030001004e1bf827b084200fc119846700f9001e02485ca800b0004001805f05ae0ad4158801d06fe061c30e400189f6000c104801d000a0f4c5c684f5039a14fc06b84c703fe0394089800103c618bc2ae851c800b13ec00e8209040203440d782d708ee10a411984fb0412000c06882d7040206bc23b8429007e108c0d38039011206ac0c78187003a11541898027000a0384037809106420ae40128247000e00c4153801301622902009ca31052228ca002c043000a004c01780628027015c4af89bf052226b2002c0050025009e16b84fb08ee10a401f80390112108c276845501ca036c14982b90a9e018401f82930572010c0368027048e120c0358068804f015c2eb8099004d015e02b8080804b00bc012819300c501be06680528003131c0f78117000202d4207821f07da0f52035c043000a054c4c9826b131901a60028193037a1564034826f04e22b9a034c99304d625ac4d782a108a5010e021806904de09c45664069930e09ac4c2404380862622032c75d0ebe11243b0405f876a0b7a019c2430066012a02bc05704d625f44c2817112b1016e3b0875b01f60ee202cc2f500ca00aa02bc98712ba05c44bf405588120b7c03e8059009a1f3402084bf1091014626e83af02b5012e025805104de09ac4e04051936209c4590404f85960b343bf404d80b21d82025cb23166609b44e14041909e0b3c4204003803a000a01ec761109a1e9c38d884f036a01fc21989e8806f1d243e687cb0f1e12c43e4403585be025a016c11f029e122a003c007154900a603e8021962e1264225401b812e00fa006c2870d19001e4bc826d15410016002897504de2a72002c27104d625ca001c00301a600f4001c00d000a001c0068005005203140658003084600b400d81c30042185c09c401b803601e40d0805705a90016001800d09f611ec211800507a607640ee849b039e032c309817d038603bc13f837e800b001427d842306a600dc02380c5006a082402084090c2e0f0c0e1815f087a04b2020c4230876012c0d2403588460714230801b00f204640d0813d02fa09f41544005800a13ec211804101ca136424681070069012e24280a68083108c5c681db0c26126c01ac1c301de057c242819d014d003600681dd00960104025800d03ba032c0ec81cf03a2000c206840b0c2e10941d48173055200d4222809e8097003400240458dca1d4c39f84a502f10036006821101bd006e0af80f500f6015a006c00d06a610341e48137026a04c400186170816011426e817d006e0d0405e81d7009e012c0a285d705be149c00d404b89ba0584245822107b90036022800309f208240258b8909b2123c248848d097a03441008b57001a069c1e3815e809713e40228209000613740258617026204d41e183c702ce08140af8111057a028a025c0450006101c1d784f9041203945c680d1015a04b42138168808b000c0ce804b008a1032025c1350095011602280e509560274203804b8776122a022cb8d03b6170c24d80450776122c0798149080d0116213813502f6057c203807b088a05fa00dc2930035010e2f68ad08007007c001400783b200a4248809b0081000e0038003008600a60ed8491013600a2021c00301ca136c061402d8ae6023a001c003003f00f40694013802625da001c00709f6000c01683d303b2077424e8497092202f4065801f04120d041a984630256175c0d6808302de1d1c3a186e10e8a1d0425683750a1900b60018353005a00de5c680b6805b011c0038003003e0d4c1a0808709f6082401b802d00162e842eb80bd01f6010c03586e50ea607943b040438906175c22a845f00a100b60eb80c5008e13ec1048573026a04bc215802d02121024220851f076203041ed804d07f500de08b81ab029605741fe80390271007e001801f00532e341a980b6803f000c10180e506822b6a00dc7550ea60cec3b040178d1a199c319860900ee1a0a009ca9f04da2a8a005c3c90129000e001800583ba03942cd4003800e100c00181f10332007c0df801b000e1004201801f000607c400984fb041200141db80170126010c5c6804503b6083c24e8b71012213ec10481870a360874055800b004e02340a980a0804f049c3a5400b804e002c10e80ab00be00da013ca451486098c4b64005817a011c07280050bae1d943b683550ef9007e003801f00d1004e001819903e2001c2018401038a11bc00983b7037e083c00b80930122006e414847304ba20f2009c007038a000c0cc81f10806100405e8047027202540148093002620a440e820d1079004e23780e50525000e0038403080213ec009833517162df4022849103b602f402380270412015409c809503422e8401080290126)) (q (ReplayFast.packedGroup 5 0xc7c00683e90065003634986670c121a1c0a1868280170734263821f05d21014064811d03da0c6c23c807900f60044206805107da0fac14b832500960032003c00507a6000c1968003000a131c0e684f5171a0f4c00082df0a52007429f80c50226045c015800700fa1a4c33386090d0e19f40fd84a90395001e00281cd000614a427a83d300022e3429f8117018a00ac263801d02260b7c20683df026a185c1d58091002d00160018b7f000a06cc000801d004a102c0cf800f03ba076c0948067033a0744005823d000e004c09a81610b0a086c010840b0069004e03381db03ba000c009813300360552005c19d0252067c20581b3002a04dc09a8585003202e40b0821b001600860228287108a05d43e440198b0a102c16f83bd00fa0cc4010400f800a0094000840b003a0b7c001800f008e075c00c823d018a008c2a58585002606a4191833100660aa40104023800604bc23c8023003709340bf4019808e067c20580c5002a04d42c28331003202e4154800b0041006600a840b05be0ef4014401584660152007c40b05be076400d8067093600c400783cf003201242e58014804b00140008003098600940ee81db0b86126c01383f7028e0b040d181c7013e043c227402783ba076c00185c3081a04dc09a854b077606ea012c0050002000c01383a7004a011c0eb8131026a152c02c402580060764013801d0196009412885e702aa140401d40258006130c0ec849d0049009e00e8001081a00fc11980010069006e0ec8151039e05aa009c58500e603da002c01d00020b7c01781dd000a102c14f85b3006204d400980198a4e1d4c3b08757068a016a005c40b0085001601781db03ba007400082df0006006c09a81370076095c0aa8251000a002c01c814f005a009c1c08019012200f4020834f006d01060278080803300643a987610eae0d14032401981f6149c16f8293066a15ec00c4039800600bc0ed849b03ba000400e849d0922006c09b81350076055412880050016179429382df037610bc15e80390122013419a80270702014c2d78040809b094419485d707020e44040835704fe12d427885f90bf6142c13b804d0082013e07684b109e5013622c839b00e100e629382df01f602443a487530ec201743ab401b85be1034119801a805f0074000802f0816032c01c829f0b6600c4007803b0002007401780cb0072102c14f85b30062075c06282df000606a4026803306460052026c75f0ea61d843ad8757068a0b3c18a404385be005201cc40b00060764033849d0922126c0aa814d0b6600c41e78213004900c616f8233007e08a40278b20805f007400082df0006) (ReplayFast.packedGroup 1 0x1f0012000c5bf8003000a0f4c196800300020b7c00283d3171a13d4003800b039a131c10f853f018a045c1f6802b05e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17667 : (runProg 6 (evenMask 217) (s17667,get4 s17667 0) p17667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h52 h54 h63 h64 h76 h80 h84 h90 h93 h94 h96 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u76 Z1432 76) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17667 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5563 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z7088,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2697,(R Z4056 u78 78)⟩,⟨⟨Z268,Z5828,Z268,Z268⟩,⟨(R Z1919 u102 102),(R (R (R Z7588 u28 28) u31 31) u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z2940 57),(R Z4480 u100 100)⟩,⟨⟨Z658,(R (R Z6456 u28 28) u92 92),Z658,Z658⟩,⟨Z2159,(R (R Z7756 u28 28) u92 92),Z2159,Z2159⟩,Z3319,(R (R Z4970 u78 78) u93 93)⟩,⟨⟨Z1114,Z6825,Z1114,Z1114⟩,Z2401,Z3708,(R (R Z5176 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5670 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z1703 65),Z7147,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2771,(R Z4154 u84 84)⟩,⟨⟨(R u7 Z335 7),Z5984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1986 7),Z7609,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62),Z4570⟩,⟨⟨(R u65 Z851 65),(R Z6528 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2220,(R Z7810 u52 52),Z2220,Z2220⟩,Z3384,(R Z5017 u78 78)⟩,⟨⟨(R u71 Z1163 71),(R Z6850 u31 31),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2509 57),Z3763,(R Z5249 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5691 u100 100) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1773,(R (R Z7322 u28 28) u92 92),Z1773,Z1773⟩,Z2857,Z4240⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6100,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u71 Z2022 71),(R (R Z7690 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121),(R Z4652 u112 112)⟩,⟨⟨Z938,(R Z6600 u31 31),Z938,Z938⟩,Z2250,Z3500,(R Z5063 u84 84)⟩,⟨⟨(R u96 Z1210 96),(R Z6876 u52 52),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2589,Z3828,(R Z5444 u100 100)⟩⟩,⟨⟨⟨Z160,Z5784,Z160,Z160⟩,⟨Z1820,Z7517,Z1820,Z1820⟩,Z2911,Z4360⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z6368 u31 31),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z2083,(R (R (R Z7740 u28 28) u31 31) u92 92),Z2083,Z2083⟩,(R u62 Z3193 62),(R (R Z4904 u78 78) u84 84)⟩,⟨⟨Z1046,(R (R Z6738 u28 28) u92 92),Z1046,Z1046⟩,Z2344,Z3589,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),Z6978,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2644,Z3868,Z5504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5575 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7102,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z5835,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1923,(R (R Z7592 u28 28) u92 92),Z1923,Z1923⟩,(R (R u57 Z2948 57) u61 61),(R Z4490 u100 100)⟩,⟨⟨(R u7 Z716 7),Z6476,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2175,(R (R (R Z7761 u28 28) u52 52) u92 92),Z2175,Z2175⟩,Z3326,(R (R Z4975 u78 78) u93 93)⟩,⟨⟨(R Z1126 u94 94),Z6835,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u63 Z2413 63),Z3716,(R Z5187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5676 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u38 Z1723 38),Z7164,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u126 Z2809 126),(R Z4176 u84 84)⟩,⟨⟨(R u7 Z344 7),Z6012,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1993 7),(R (R Z7633 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 (R u57 Z3019 57) 63),Z4584⟩,⟨⟨Z864,(R (R Z6548 u28 28) u92 92),Z864,Z864⟩,⟨Z2236,(R Z7828 u52 52),Z2236,Z2236⟩,Z3412,(R Z5023 u78 78)⟩,⟨⟨(R u71 Z1171 71),Z6857,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2538 121),Z3780,Z5268⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5700 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1790,Z7342,Z1790,Z1790⟩,(R Z2872 u127 127),(R Z4322 u100 100)⟩,⟨⟨(R u90 Z476 90),(R (R Z6196 u28 28) u92 92),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z2038,(R (R (R Z7695 u28 28) u52 52) u92 92),Z2038,Z2038⟩,Z3071,(R Z4662 u112 112)⟩,⟨⟨(R Z964 u84 84),Z6652,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2259,Z3515,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨Z1235,(R (R Z6891 u28 28) u92 92),Z1235,Z1235⟩,Z2602,Z3835,(R Z5450 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5793,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1827,(R (R Z7525 u28 28) u92 92),Z1827,Z1827⟩,Z2920,(R Z4384 u93 93)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z6400,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u121 Z2112 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3201 126),(R (R (R Z4914 u78 78) u84 84) u112 112)⟩,⟨⟨(R Z1074 u93 93),(R Z6755 u31 31),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2348,Z3620,(R (R Z5158 u84 84) u112 112)⟩,⟨⟨Z1384,Z6991,Z1384,Z1384⟩,Z2649,Z3876,(R (R (R Z5525 u93 93) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5581 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z1674 1),(R (R (R Z7128 u28 28) u31 31) u92 92),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2732,(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R u7 Z316 7),(R Z5848 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u38 Z1937 38),(R (R Z7596 u28 28) u92 92),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z2957 121),(R Z4506 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R Z6496 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2187 u122 122),(R (R Z7765 u28 28) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3351,(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6842 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2451 u79 79) u112 112) u127 127),Z3735,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5681 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1746,Z7219,Z1746,Z1746⟩,Z2826,(R Z4200 u93 93)⟩,⟨⟨(R u1 Z398 1),Z6052,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z2007 71),(R (R Z7647 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 (R u57 Z3029 57) 63),Z4602⟩,⟨⟨(R u90 Z899 90),(R (R Z6565 u28 28) u92 92),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2240,(R Z7840 u52 52),Z2240,Z2240⟩,Z3425,(R (R Z5037 u78 78) u112 112)⟩,⟨⟨Z1177,(R Z6861 u52 52),Z1177,Z1177⟩,(R u121 Z2547 121),Z3792,Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5754 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1805,(R (R Z7358 u28 28) u92 92),Z1805,Z1805⟩,(R Z2876 u127 127),Z4334⟩,⟨⟨Z493,Z6224,Z493,Z493⟩,⟨Z2047,Z7723,Z2047,Z2047⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4676⟩,⟨⟨Z973,Z6680,Z973,Z973⟩,(R u76 Z2284 76),Z3524,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z6961 u28 28) u92 92),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2611 u122 122),Z3858,Z5471⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5799 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1836,Z7563,Z1836,Z1836⟩,Z2924,(R Z4400 u93 93)⟩,⟨⟨Z609,(R Z6416 u31 31),Z609,Z609⟩,⟨(R u121 Z2121 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4927 u78 78)⟩,⟨⟨Z1079,(R (R Z6808 u28 28) u92 92),Z1079,Z1079⟩,(R u62 Z2360 62),Z3651,(R Z5166 u84 84)⟩,⟨⟨Z1455,(R (R Z6996 u28 28) u92 92),Z1455,Z1455⟩,Z2658,Z3880,(R (R Z5530 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5666 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z1695 65),(R (R Z7133 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2766,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z328 71),Z5864,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z7604 u31 31),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,(R u121 Z2961 121),Z4560⟩,⟨⟨(R u65 Z843 65),Z6512,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2198,Z7798,Z2198,Z2198⟩,Z3372,(R (R Z4999 u78 78) u100 100)⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2477 u16 16) u64 64),Z3756,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5687 u100 100) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1762 u100 100),(R (R Z7252 u28 28) u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2848,Z4224⟩,⟨⟨(R u65 Z427 65),(R (R Z6064 u28 28) u92 92),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z2016 71),(R Z7659 u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57),(R Z4624 u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z6580 u31 31),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2244,Z3458,(R Z5044 u78 78)⟩,⟨⟨Z1205,(R Z6867 u52 52),Z1205,Z1205⟩,Z2560,Z3818,(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1815 u100 100),Z7372,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4344 u112 112)⟩,⟨⟨(R Z545 u79 79),(R (R Z6256 u28 28) u92 92),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z7736 u28 28) u31 31) u92 92),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,(R (R Z3120 u92 92) u122 122),Z4700⟩,⟨⟨Z1023,Z6723,Z1023,Z1023⟩,Z2310,Z3550,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R Z6972 u28 28) u92 92),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,(R Z2634 u52 52),Z3862,(R Z5481 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5817 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u38 Z1879 38),(R (R Z7578 u28 28) u92 92),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2929,(R Z4416 u93 93)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z6432,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u121 Z2128 121),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u96 Z3303 96) 126),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R Z1102 u54 54),Z6815,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u62 Z2367 62),Z3675,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R u62 Z1509 62),(R (R Z7000 u28 28) u92 92),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2663,Z3884,(R Z5557 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5564 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z7090,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,Z2703,(R Z4064 u78 78)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5829,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1920 u102 102),(R (R Z7589 u28 28) u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z2945 57),(R Z4484 u100 100)⟩,⟨⟨Z660,(R Z6460 u31 31),Z660,Z660⟩,⟨Z2161,(R (R (R Z7757 u28 28) u52 52) u92 92),Z2161,Z2161⟩,Z3320,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨Z1115,(R (R Z6829 u28 28) u92 92),Z1115,Z1115⟩,Z2402,Z3710,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5672 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1706,Z7153,Z1706,Z1706⟩,(R u126 Z2800 126),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u7 Z337 7),(R (R Z5992 u28 28) u92 92),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1987 7),Z7623,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2970 57) 62),Z4576⟩,⟨⟨(R u65 Z853 65),Z6532,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2223,(R Z7813 u52 52),Z2223,Z2223⟩,Z3385,(R Z5018 u78 78)⟩,⟨⟨(R u71 Z1165 71),(R Z6851 u31 31),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2512 57),Z3775,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5696 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1779,Z7324,Z1779,Z1779⟩,Z2858,Z4244⟩,⟨⟨(R Z462 u12 12),Z6128,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z2023 71),(R (R Z7691 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3058 121),(R Z4654 u112 112)⟩,⟨⟨Z940,Z6632,Z940,Z940⟩,Z2253,Z3501,(R Z5064 u84 84)⟩,⟨⟨(R u96 Z1217 96),(R Z6879 u52 52),(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2590,Z3829,(R Z5445 u100 100)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5789 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1822,Z7518,Z1822,Z1822⟩,Z2914,Z4364⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z6376,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u57 Z2086 57),(R (R Z7741 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R (R Z4907 u78 78) u84 84) u93 93)⟩,⟨⟨(R Z1070 u93 93),Z6740,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2345,Z3591,(R Z5151 u84 84)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R (R Z6982 u28 28) u92 92),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2645,Z3873,(R (R Z5522 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5577 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1659,Z7104,Z1659,Z1659⟩,(R (R Z2717 u84 84) u100 100),(R Z4084 u78 78)⟩,⟨⟨(R u7 Z304 7),(R Z5839 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u38 Z1925 38),(R (R Z7593 u28 28) u92 92),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u121 Z2954 121),(R Z4494 u100 100)⟩,⟨⟨(R u7 Z720 7),Z6484,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2177,(R (R Z7762 u28 28) u92 92),Z2177,Z2177⟩,Z3335,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z6839 u28 28) u31 31) u92 92),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2438,Z3719,(R Z5188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5677 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u38 Z1724 38),(R Z7165 u52 52),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u126 Z2813 126),(R Z4180 u84 84)⟩,⟨⟨Z387,Z6016,Z387,Z387⟩,⟨(R u7 Z1995 7),Z7639,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57),Z4592⟩,⟨⟨Z877,(R (R Z6552 u28 28) u92 92),Z877,Z877⟩,⟨Z2237,(R Z7830 u52 52),Z2237,Z2237⟩,Z3413,(R Z5026 u78 78)⟩,⟨⟨(R u71 Z1172 71),Z6858,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2541 121),Z3782,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5702 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1791,(R (R (R Z7353 u28 28) u31 31) u92 92),Z1791,Z1791⟩,(R Z2873 u127 127),(R Z4324 u100 100)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z6200 u31 31),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u38 Z2041 38),(R (R Z7696 u28 28) u92 92),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R Z3092 u52 52) u64 64),(R Z4666 u112 112)⟩,⟨⟨(R Z966 u84 84),Z6656,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2271,Z3517,(R Z5098 u84 84)⟩,⟨⟨(R u57 Z1248 57),Z6920,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2607 u122 122),Z3837,(R Z5451 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5794,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1829,(R (R Z7526 u28 28) u92 92),Z1829,Z1829⟩,Z2921,(R Z4388 u93 93)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z6404,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u121 Z2115 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3202 126),(R (R Z4917 u78 78) u84 84)⟩,⟨⟨(R Z1075 u93 93),Z6756,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u62 Z2351 62),Z3642,(R Z5159 u84 84)⟩,⟨⟨(R Z1389 u92 92),(R (R (R Z6992 u28 28) u31 31) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2651,Z3877,(R (R Z5526 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5582 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z1689 65),(R (R Z7130 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2735,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u7 Z317 7),(R Z5850 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z7598 u31 31),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,(R u121 Z2958 121),(R Z4508 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6500 u31 31),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2189,(R (R (R Z7766 u28 28) u52 52) u92 92),Z2189,Z2189⟩,Z3352,(R (R (R Z4995 u78 78) u100 100) u112 112)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6843 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2452 u79 79) u112 112) u127 127),Z3737,(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5683 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7222,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u63 Z2827 63),(R Z4208 u100 100)⟩,⟨⟨(R u65 Z418 65),Z6053,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z2010 71),(R (R Z7649 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3030 57) 63),Z4604⟩,⟨⟨(R u90 Z907 90),(R (R Z6568 u28 28) u92 92),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2241,(R Z7844 u52 52),Z2241,Z2241⟩,Z3427,(R (R Z5038 u78 78) u112 112)⟩,⟨⟨Z1182,Z6862,Z1182,Z1182⟩,(R u121 Z2548 121),Z3803,(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1808,(R (R Z7359 u28 28) u92 92),Z1808,Z1808⟩,(R Z2877 u127 127),Z4336⟩,⟨⟨(R Z515 u12 12),Z6244,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z2050,(R (R (R Z7733 u28 28) u31 31) u92 92),Z2050,Z2050⟩,Z3105,Z4684⟩,⟨⟨Z976,Z6688,Z976,Z976⟩,(R (R Z2289 u100 100) u112 112),Z3531,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u121 Z1276 121),Z6963,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,Z3859,Z5473⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5800 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1839 u52 52),Z7567,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2926,(R Z4404 u93 93)⟩,⟨⟨Z615,Z6420,Z615,Z615⟩,⟨(R u121 Z2123 121),(R (R Z7749 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4932 u78 78)⟩,⟨⟨Z1082,Z6810,Z1082,Z1082⟩,(R u62 (R u38 Z2362 38) 62),Z3656,(R Z5167 u84 84)⟩,⟨⟨Z1464,(R (R Z6997 u28 28) u92 92),Z1464,Z1464⟩,Z2659,Z3881,(R (R Z5544 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5667 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z7135 u28 28) u52 52) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2767,(R Z4124 u84 84)⟩,⟨⟨(R u71 Z329 71),Z5866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1977,Z7605,Z1977,Z1977⟩,(R u121 Z2962 121),(R Z4562 u112 112)⟩,⟨⟨(R u65 Z845 65),Z6516,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2207,Z7799,Z2207,Z2207⟩,Z3375,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6847 u28 28) u92 92),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2478 u16 16) u64 64),Z3759,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5688 u100 100) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1763 u102 102),(R (R Z7254 u28 28) u92 92),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2852,(R Z4228 u112 112)⟩,⟨⟨(R u65 Z430 65),(R Z6068 u31 31),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z2018 71),Z7679,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3034 57),Z4636⟩,⟨⟨Z919,(R Z6584 u31 31),Z919,Z919⟩,Z2245,Z3488,(R Z5052 u78 78)⟩,⟨⟨(R Z1206 u32 32),Z6869,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R (R Z2581 u52 52) u54 54),Z3823,(R (R Z5424 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5770 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1816 u100 100),Z7490,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4348⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z6281,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z7737 u28 28) u31 31) u92 92),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,(R (R Z3123 u92 92) u122 122),Z4704⟩,⟨⟨Z1032,Z6725,Z1032,Z1032⟩,(R Z2316 u61 61),Z3572,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z6974,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,(R Z2635 u52 52),Z3863,Z5486⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5819 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1897,Z7582,Z1897,Z1897⟩,Z2930,(R Z4474 u100 100)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z6440,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z2136,(R (R Z7753 u28 28) u92 92),Z2136,Z2136⟩,(R u126 (R u96 Z3305 96) 126),(R (R Z4959 u78 78) u112 112)⟩,⟨⟨Z1103,(R (R Z6819 u28 28) u92 92),Z1103,Z1103⟩,(R u62 (R u38 Z2368 38) 62),Z3677,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨(R u62 Z1510 62),Z7011,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2665,Z3885,(R (R Z5559 u93 93) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5566 u93 93) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z7097 u28 28) u92 92),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,(R Z2714 u84 84),(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z5832,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1921 u102 102),(R (R Z7590 u28 28) u92 92),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z2946 57),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z669,Z6468,Z669,Z669⟩,⟨Z2162,(R (R Z7759 u28 28) u92 92),Z2162,Z2162⟩,Z3321,(R (R (R Z4972 u78 78) u93 93) u112 112)⟩,⟨⟨(R Z1123 u94 94),Z6831,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u63 Z2404 63),Z3712,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5673 u100 100) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1712,(R Z7156 u52 52),Z1712,Z1712⟩,(R u126 Z2803 126),(R Z4168 u84 84)⟩,⟨⟨(R u7 Z340 7),Z6004,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1990 7),Z7624,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2971 57) 62),Z4578⟩,⟨⟨(R u65 Z854 65),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2224,Z7823,Z2224,Z2224⟩,Z3388,(R Z5019 u78 78)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6854 u31 31) u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2518 57),Z3776,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5698 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1787,Z7325,Z1787,Z1787⟩,Z2863,Z4248⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z6188,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z2024,(R (R Z7692 u28 28) u92 92),Z2024,Z2024⟩,(R u121 Z3059 121),(R Z4656 u112 112)⟩,⟨⟨Z942,Z6636,Z942,Z942⟩,Z2254,Z3503,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u96 Z1223 96),Z6880,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2598,Z3830,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5790,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1823,(R (R (R Z7522 u28 28) u31 31) u92 92),Z1823,Z1823⟩,Z2916,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z6380,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u57 Z2089 57),(R (R Z7742 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3195 126),(R (R (R Z4909 u78 78) u84 84) u100 100)⟩,⟨⟨Z1072,Z6741,Z1072,Z1072⟩,Z2346,Z3596,(R Z5153 u84 84)⟩,⟨⟨Z1378,Z6987,Z1378,Z1378⟩,Z2646,Z3874,(R (R Z5523 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5578 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z1663 1),(R (R Z7118 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2718 u84 84) u100 100),(R Z4088 u78 78)⟩,⟨⟨(R u7 Z314 7),(R Z5844 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u38 Z1928 38),(R (R Z7594 u28 28) u92 92),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u121 Z2955 121),(R Z4500 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z6488 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2185 u122 122),(R (R Z7763 u28 28) u92 92),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3337,(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R Z1128 u94 94),(R (R Z6840 u28 28) u92 92),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2449 u79 79) u112 112),Z3722,(R Z5190 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5678 u100 100),Z35,Z35⟩,⟨Z1726,(R Z7179 u31 31),Z1726,Z1726⟩,(R u126 Z2816 126),(R Z4184 u84 84)⟩,⟨⟨(R u1 Z389 1),Z6020,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1996 7),(R (R Z7644 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57),(R Z4594 u112 112)⟩,⟨⟨(R Z885 u26 26),(R (R Z6560 u28 28) u92 92),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2238,Z7834,Z2238,Z2238⟩,Z3415,(R (R Z5029 u78 78) u112 112)⟩,⟨⟨(R u71 Z1174 71),Z6859,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2542 121),Z3784,Z5275⟩⟩,⟨⟨⟨Z88,(R Z5703 u100 100),Z88,Z88⟩,⟨Z1802,(R (R Z7356 u28 28) u92 92),Z1802,Z1802⟩,Z2874,Z4330⟩,⟨⟨(R u76 Z481 76),Z6212,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u38 Z2042 38),Z7707,(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4668 u112 112)⟩,⟨⟨(R Z967 u84 84),Z6664,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u76 Z2272 76),Z3519,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R (R Z6922 u28 28) u92 92),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2608 u122 122),Z3840,(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5796 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1831,(R (R (R Z7529 u28 28) u52 52) u92 92),Z1831,Z1831⟩,Z2922,(R Z4392 u93 93)⟩,⟨⟨Z599,Z6408,Z599,Z599⟩,⟨(R u121 Z2117 121),(R (R (R Z7746 u28 28) u52 52) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3207 126),(R (R Z4919 u78 78) u84 84)⟩,⟨⟨Z1076,Z6766,Z1076,Z1076⟩,(R u62 (R u38 Z2356 38) 62),Z3645,(R Z5161 u84 84)⟩,⟨⟨(R Z1390 u92 92),(R (R Z6993 u28 28) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2655,Z3878,(R (R Z5528 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5663 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z1692 65),(R (R Z7131 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2740 u54 54) u61 61),(R Z4100 u78 78)⟩,⟨⟨(R u71 Z325 71),Z5858,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z7601 u31 31),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,(R u121 Z2959 121),Z4554⟩,⟨⟨(R u1 Z823 1),Z6504,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2194,(R (R Z7767 u28 28) u92 92),Z2194,Z2194⟩,Z3353,(R (R Z4996 u78 78) u100 100)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6844 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2453 u79 79) u127 127),Z3738,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5684 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7238 u28 28) u92 92),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u63 Z2830 63),Z4216⟩,⟨⟨(R u65 Z422 65),Z6056,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z2012 71),(R (R (R Z7650 u28 28) u52 52) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3031 57) 63),Z4608⟩,⟨⟨(R u90 Z908 90),(R Z6572 u31 31),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2242,(R Z7846 u52 52),Z2242,Z2242⟩,Z3430,(R (R Z5039 u78 78) u112 112)⟩,⟨⟨Z1195,Z6864,Z1195,Z1195⟩,(R u121 Z2550 121),Z3805,Z5308⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1813 u100 100),(R (R Z7361 u28 28) u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2878,Z4340⟩,⟨⟨Z519,Z6248,Z519,Z519⟩,⟨Z2055,(R (R (R Z7734 u28 28) u31 31) u92 92),Z2055,Z2055⟩,Z3114,Z4696⟩,⟨⟨Z982,Z6720,Z982,Z982⟩,Z2295,Z3545,(R (R Z5129 u84 84) u100 100)⟩,⟨⟨(R u121 Z1277 121),Z6966,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2630,Z3860,(R Z5474 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5812,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1871,(R (R Z7568 u28 28) u92 92),Z1871,Z1871⟩,Z2927,(R Z4408 u93 93)⟩,⟨⟨Z621,Z6424,Z621,Z621⟩,⟨(R u121 Z2125 121),(R (R Z7750 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4933 u78 78)⟩,⟨⟨Z1084,Z6813,Z1084,Z1084⟩,(R u62 Z2364 62),Z3658,(R Z5168 u84 84)⟩,⟨⟨(R (R Z1469 u31 31) u61 61),(R (R Z6998 u28 28) u92 92),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2660,Z3882,(R Z5551 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5668 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z1700 65),(R (R Z7136 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2769,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u71 Z332 71),Z5869,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1981 7),Z7607,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121),(R Z4564 u112 112)⟩,⟨⟨(R u65 Z847 65),Z6520,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2210,(R Z7801 u52 52),Z2210,Z2210⟩,Z3378,(R Z5012 u78 78)⟩,⟨⟨(R u71 Z1158 71),(R Z6848 u31 31),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2480 u16 16) u64 64),Z3760,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5689 u100 100) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z7256 u28 28) u92 92),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z2854,Z4232⟩,⟨⟨Z440,Z6076,Z440,Z440⟩,⟨(R u71 Z2019 71),(R Z7685 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121),Z4644⟩,⟨⟨Z926,(R Z6592 u31 31),Z926,Z926⟩,Z2247,Z3491,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R Z1207 u32 32),Z6870,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2582 u52 52) u54 54),Z3826,(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5771 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1817,(R (R Z7491 u28 28) u92 92),Z1817,Z1817⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4352⟩,⟨⟨(R u76 Z576 76),Z6352,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z7738 u28 28) u31 31) u92 92),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,(R u126 (R u121 Z3155 121) 126),Z4712⟩,⟨⟨Z1038,Z6726,Z1038,Z1038⟩,(R Z2318 u61 61),Z3575,(R (R Z5134 u84 84) u100 100)⟩,⟨⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z6976,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,Z2640,Z3864,(R Z5489 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5820 u112 112),Z247,Z247⟩,⟨Z1909,Z7585,Z1909,Z1909⟩,(R u57 Z2933 57),(R Z4476 u100 100)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6448,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2151,(R (R Z7754 u28 28) u92 92),Z2151,Z2151⟩,Z3317,(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨Z1105,Z6821,Z1105,Z1105⟩,(R u126 Z2380 126),Z3689,(R (R Z5174 u84 84) u112 112)⟩,⟨⟨(R u62 Z1520 62),(R (R Z7043 u28 28) u92 92),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2693,(R Z3927 u100 100),(R Z5560 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5570 u93 93) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z7100,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,(R (R Z2715 u84 84) u100 100),(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z5833,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1922 u102 102),(R (R Z7591 u28 28) u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u57 Z2947 57),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R Z676 u16 16),Z6472,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z2173,(R (R Z7760 u28 28) u92 92),Z2173,Z2173⟩,Z3322,(R (R Z4973 u78 78) u93 93)⟩,⟨⟨(R Z1124 u94 94),Z6834,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u63 Z2407 63),Z3713,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5674 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1720,Z7163,Z1720,Z1720⟩,(R u126 Z2807 126),(R Z4172 u84 84)⟩,⟨⟨(R u7 Z341 7),Z6008,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1992 7),(R Z7625 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018,Z4582⟩,⟨⟨(R u65 Z856 65),(R (R Z6544 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2233,(R Z7825 u52 52),Z2233,Z2233⟩,Z3390,(R (R Z5022 u78 78) u112 112)⟩,⟨⟨(R u71 Z1169 71),Z6856,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2535 121),Z3778,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5699 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1788,Z7329,Z1788,Z1788⟩,Z2864,(R Z4316 u93 93)⟩,⟨⟨(R u76 Z470 76),Z6192,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z2030,(R (R Z7693 u28 28) u92 92),Z2030,Z2030⟩,(R u121 Z3060 121),(R Z4660 u112 112)⟩,⟨⟨Z943,Z6644,Z943,Z943⟩,Z2256,Z3505,(R Z5071 u84 84)⟩,⟨⟨(R (R Z1231 u72 72) u84 84),(R Z6881 u52 52),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,Z2599,Z3833,(R (R Z5447 u100 100) u112 112)⟩⟩,⟨⟨⟨Z164,Z5792,Z164,Z164⟩,⟨Z1825,(R (R Z7524 u28 28) u92 92),Z1825,Z1825⟩,Z2917,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u76 Z587 76),Z6392,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u57 Z2095 57),(R (R Z7743 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3197 126),(R (R Z4912 u78 78) u84 84)⟩,⟨⟨(R Z1073 u93 93),(R (R Z6754 u28 28) u92 92),(R Z1073 u93 93),(R Z1073 u93 93)⟩,Z2347,Z3613,(R Z5155 u84 84)⟩,⟨⟨Z1379,Z6988,Z1379,Z1379⟩,Z2647,Z3875,(R (R Z5524 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5579 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z1672 1),Z7121,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2719,(R Z4092 u78 78)⟩,⟨⟨(R u7 Z315 7),(R Z5847 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u38 Z1931 38),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u121 Z2956 121),(R Z4504 u100 100)⟩,⟨⟨Z811,Z6492,Z811,Z811⟩,⟨(R Z2186 u122 122),(R (R (R Z7764 u28 28) u52 52) u92 92),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3339,(R (R Z4993 u78 78) u100 100)⟩,⟨⟨Z1129,(R (R Z6841 u28 28) u92 92),Z1129,Z1129⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3733,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5680 u100 100) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u38 Z1729 38),(R Z7218 u31 31),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2825,Z4196⟩,⟨⟨(R u1 Z392 1),Z6048,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1997 7),(R (R Z7646 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57),(R Z4596 u112 112)⟩,⟨⟨(R u90 Z895 90),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2239,Z7836,Z2239,Z2239⟩,Z3422,(R (R Z5036 u78 78) u112 112)⟩,⟨⟨(R u71 Z1175 71),Z6860,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2544 121),Z3787,(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5705 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1803,(R (R Z7357 u28 28) u92 92),Z1803,Z1803⟩,(R Z2875 u127 127),Z4332⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z6216,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u38 Z2044 38),Z7708,(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R (R Z3094 u28 28) u64 64),Z4674⟩,⟨⟨(R Z968 u84 84),Z6672,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u76 Z2278 76),Z3521,(R (R Z5111 u84 84) u93 93)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z6955,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2610 u122 122),Z3854,(R Z5466 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5798 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1833,Z7553,Z1833,Z1833⟩,Z2923,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨Z606,(R (R Z6412 u28 28) u92 92),Z606,Z606⟩,⟨(R u121 Z2119 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z4922 u78 78)⟩,⟨⟨Z1077,(R (R Z6769 u28 28) u92 92),Z1077,Z1077⟩,(R u62 Z2358 62),Z3649,(R (R Z5165 u84 84) u112 112)⟩,⟨⟨(R Z1391 u92 92),(R (R Z6995 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2656,Z3879,(R (R Z5529 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5665 u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z1694 65),(R (R Z7132 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4108 u78 78)⟩,⟨⟨(R u71 Z326 71),Z5863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u38 Z1949 38) u54 54),(R (R Z7603 u31 31) u52 52),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,(R u121 Z2960 121),Z4556⟩,⟨⟨(R u65 Z840 65),Z6508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2196,(R (R (R Z7768 u28 28) u52 52) u92 92),Z2196,Z2196⟩,Z3357,(R (R Z4998 u78 78) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6845 u28 28) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2475 u64 64),Z3739,(R (R Z5228 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5685 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7251 u28 28) u92 92),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z2836 63),Z4220⟩,⟨⟨(R u65 Z424 65),Z6060,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z2013 71),(R (R Z7651 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3032 57),Z4610⟩,⟨⟨(R u90 Z910 90),(R Z6576 u31 31),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2243,Z7847,Z2243,Z2243⟩,Z3443,(R (R Z5040 u78 78) u112 112)⟩,⟨⟨(R Z1203 u32 32),Z6865,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 Z2551 121),Z3806,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1814 u100 100),(R Z7367 u31 31),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2888,(R Z4342 u112 112)⟩,⟨⟨(R u76 Z529 76),Z6252,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R Z7735 u28 28) u31 31) u92 92),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,(R (R Z3119 u92 92) u122 122),Z4698⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z6721 u28 28) u92 92),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2304,Z3547,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨⟨(R u90 Z1322 90),Z6968,(R u90 Z1322 90),(R u90 Z1322 90)⟩,Z2632,Z3861,Z5479⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5814,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u38 Z1876 38),Z7575,(R u38 Z1876 38),(R u38 Z1876 38)⟩,Z2928,(R Z4412 u93 93)⟩,⟨⟨Z625,Z6428,Z625,Z625⟩,⟨(R u121 Z2126 121),(R (R Z7751 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3301 126),(R Z4935 u78 78)⟩,⟨⟨Z1088,Z6814,Z1088,Z1088⟩,(R u62 (R u38 Z2365 38) 62),Z3663,(R Z5169 u84 84)⟩,⟨⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z6999 u28 28) u52 52) u92 92),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2661,Z3883,(R Z5553 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5669 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z1701 65),Z7145,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2770,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5918 u31 31),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u7 Z1984 7),Z7608,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u122 122),Z4568⟩,⟨⟨(R u65 Z849 65),Z6524,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2217,Z7808,Z2217,Z2217⟩,Z3382,(R (R Z5014 u78 78) u112 112)⟩,⟨⟨(R u71 Z1161 71),(R Z6849 u31 31),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2507,Z3762,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5690 u100 100) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1765,(R Z7262 u31 31),Z1765,Z1765⟩,Z2855,Z4236⟩,⟨⟨Z447,Z6081,Z447,Z447⟩,⟨(R u71 Z2021 71),(R (R Z7689 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3047 121),(R Z4650 u112 112)⟩,⟨⟨Z932,(R (R Z6596 u31 31) u52 52),Z932,Z932⟩,Z2248,Z3498,(R (R Z5061 u84 84) u100 100)⟩,⟨⟨(R Z1208 u32 32),Z6874,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R Z2586 u52 52) u54 54),Z3827,(R Z5429 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5772 u112 112),Z141,Z141⟩,⟨Z1819,Z7508,Z1819,Z1819⟩,Z2910,Z4356⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z6360,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,(R u126 (R u121 Z3156 121) 126),Z4716⟩,⟨⟨Z1044,Z6727,Z1044,Z1044⟩,Z2342,Z3579,(R (R Z5135 u84 84) u100 100)⟩,⟨⟨Z1341,Z6977,Z1341,Z1341⟩,Z2643,Z3866,(R Z5492 u112 112)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5821 u112 112),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1914,Z7587,Z1914,Z1914⟩,(R u57 Z2939 57),(R Z4478 u100 100)⟩,⟨⟨Z657,Z6452,Z657,Z657⟩,⟨Z2157,(R (R Z7755 u28 28) u92 92),Z2157,Z2157⟩,Z3318,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨Z1108,Z6824,Z1108,Z1108⟩,(R (R (R Z2396 u78 78) u102 102) u112 112),Z3707,(R (R Z5175 u84 84) u112 112)⟩,⟨⟨(R u96 Z1584 96),(R (R Z7058 u28 28) u92 92),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2694,Z3939,(R Z5561 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17667 ok17667)
