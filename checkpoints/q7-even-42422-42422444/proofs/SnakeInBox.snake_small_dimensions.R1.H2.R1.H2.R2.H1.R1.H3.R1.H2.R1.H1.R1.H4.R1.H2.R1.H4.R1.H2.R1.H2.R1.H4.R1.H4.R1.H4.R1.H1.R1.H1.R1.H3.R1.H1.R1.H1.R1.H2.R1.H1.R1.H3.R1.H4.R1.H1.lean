import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s33822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900819990092513334) (lf 8781559997477323096102) (lf 90117)) (node (lf 15235063971) (lf 7822257251347178405932) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 119859653066816) (lf 5033730115) (lf 5033730115)) (node (lf 1108012517094375590) (lf 12348882952) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 1035937874518523976) (lf 7969885257028256448574) (lf 1155085)) (node (lf 6862972516324592599178) (lf 7822257255745224917044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 136353133035596) (lf 57729259970569) (lf 57729259970569)) (node (lf 974951) (lf 7305658327697637818380) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 1117018059967332363) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 9150666023434607001652) (lf 3691421747) (lf 3691421747)) (node (lf 15101173905) (lf 9150666044325327929434) (lf 15101173905) (lf 15101173905)) (node (lf 3244321) (lf 7453376399873705295892) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539944263818) (lf 8265042150715703230492) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2039993) (lf 1035927976967716918) (lf 2039993) (lf 2039993)) (node (lf 120410617757850) (lf 765696601867108360) (lf 120410617757850) (lf 120410617757850)) (node (lf 918820094950866972) (lf 1071941381092343834) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 1204359) (lf 100064887128118) (lf 7305766430581369323562) (lf 1204359)) (node (lf 15369281699) (lf 9150485875051465343020) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 8855464081656258527296) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320979018) (lf 999907975236206600) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 253969) (lf 14228185172) (lf 999906876395864132) (lf 253969)) (node (lf 97318390292621) (lf 9150449850652492824628) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 125358553464916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905708208312) (lf 1071957875780075532) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12147990677) (lf 94568469331996) (lf 12147990677) (lf 12147990677)) (node (lf 3557179428) (lf 8486367065097252634678) (lf 3557179428) (lf 3557179428)) (node (lf 14295916739) (lf 1117024657037197418) (lf 14295916739) (lf 14295916739)) (node (lf 3178801) (lf 855785094336987158) (lf 3178801) (lf 3178801))) (node (node (lf 10537361549) (lf 119857237147676) (lf 10537361549) (lf 10537361549)) (node (lf 1532077) (lf 8412616119798322495546) (lf 1532077) (lf 1532077)) (node (lf 53332690018337) (lf 891800691847462920) (lf 53332690018337) (lf 53332690018337)) (node (lf 1116978478823964700) (lf 8191210140623480274976) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2483134469) (lf 1035930178205564986) (lf 8781541988576371720240) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 126455380754476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 123158724870216) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235982) (lf 6272559594774731063308) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (node (lf 13758980293) (lf 8855473099850629562452) (lf 13758980293) (lf 13758980293)) (node (lf 3178761) (lf 7231817312605183361044) (lf 3178761) (lf 3178761))) (node (node (lf 819742003734659206) (lf 8486313007608072929308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531454995955236886) (lf 8486421108292781178934) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 118761551708356) (lf 76972793364488) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195211) (lf 7010483408616565243930) (lf 3195211) (lf 3195211))) (node (node (lf 12819112095) (lf 9150593952646429409308) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 136351925076026) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 792724797103849480) (lf 15369789603) (lf 15369789603)) (node (lf 1035922481624170540) (lf 999900283352629284) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1368199) (lf 1026926277485690944) (lf 972886383511928902) (lf 1368199)) (node (lf 101166882275492) (lf 1080958476085968940) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007486189767) (lf 9150611991234194735176) (lf 127007486189767) (lf 127007486189767)) (node (lf 974899) (lf 7231817308207136849932) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 1035947770391609434) (lf 1187981) (lf 1187981)) (node (lf 62126769446957) (lf 8486484157588052852788) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 131956697071716) (lf 13893198023) (lf 13893198023)) (node (lf 3195157) (lf 747678908983590932) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 9150404801462079504412) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 738672804676943880) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 7010555466210603302938) (lf 3219847) (lf 3219847))) (node (node (lf 10805829789) (lf 8486313016404165951532) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 8486403099391829803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369535652) (lf 93465468026888) (lf 15369535652) (lf 15369535652)) (node (lf 12080701492) (lf 972878685722574886) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 155659) (lf 954863182198259723) (lf 8781650069469870669862) (lf 155659)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 12885770304) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 972881979022753800) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 1080973870792310856) (lf 909831585313407038) (lf 42334217805837)) (node (lf 837765199679471754) (lf 8486340042399976734772) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564270279) (lf 1008918473831350348) (lf 14564270279) (lf 14564270279)) (node (lf 16712130743) (lf 7010528436916257636364) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122323) (lf 1080990363735162982) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 8043618185729653817398) (lf 3959873587) (lf 3959873587)) (node (lf 16174882961) (lf 9150612004428334268512) (lf 16174882961) (lf 16174882961)) (node (lf 3227941) (lf 909808495569223700) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236565) (lf 8855337961075482624028) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293674) (lf 1116992771199942710) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338127) (lf 891797393312530440) (lf 6510338127) (lf 6510338127)) (node (lf 10470088732) (lf 7305658338692754096160) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1335435) (lf 864793387331960843) (lf 8781505956480817807402) (lf 1335435)) (node (lf 11611185285) (lf 8486421102795223040044) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943860034904068) (lf 1116998268758081600) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1957999) (lf 999910174259494920) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 981901276328181844) (lf 8781560015069509140550) (lf 385055)) (node (lf 97318390243469) (lf 8043681235024925491252) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 136353669906516) (lf 120410416439491) (lf 120410416439491)) (node (lf 7919747166) (lf 8191210129628363997196) (lf 7919747166) (lf 7919747166))) (node (node (lf 14295670933) (lf 774704904928591900) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740197) (lf 7822320307239519846454) (lf 101716973740197) (lf 101716973740197)) (node (lf 981901281160872082) (lf 720652908340805640) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3309873) (lf 1071957876451164182) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 10469851164) (lf 2214846491) (lf 2214846491)) (node (lf 1581213) (lf 9150503897146556252218) (lf 1581213) (lf 1581213)) (node (lf 6510280736) (lf 87967909806088) (lf 6510280736) (lf 6510280736)) (node (lf 837764098019508268) (lf 7969885240535582031904) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 11074117765) (lf 1080966174479351866) (lf 891817192172601406) (lf 11074117765)) (node (lf 15503515811) (lf 8486484153190006341676) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 131954818023496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1080995317645164718) (lf 7231790286609372577804) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 954862084163272756) (lf 11879702695) (lf 11879702695)) (node (lf 112713499443340) (lf 9150666041026793046100) (lf 112713499443340) (lf 112713499443340)) (node (lf 3293449) (lf 693635713455046676) (lf 3293449) (lf 3293449))) (node (node (lf 14564139159) (lf 6863008536317934354460) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 8043735279319965663286) (lf 101717107859607) (lf 101717107859607)) (node (lf 118761551593620) (lf 720657306387382280) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277151) (lf 7969714100451206758426) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 9150611967044938924060) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405487) (lf 9150593969139103825978) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 891803990382395400) (lf 1876069) (lf 1876069)) (node (lf 1116987274648551468) (lf 7305766427282834440228) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 9740205138888510980100) (lf 105562445267008) (lf 972888582535184458) (lf 9740205138888510980100)) (node (lf 12349472932) (lf 7379517383576880857140) (lf 12349472932) (lf 12349472932)) (node (lf 1035937878814244998) (lf 1080973869248757832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 64877763379250) (lf 6272613637970259607564) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 8486511179185817124916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714439) (lf 136354877866086) (lf 16040714439) (lf 16040714439)) (node (lf 3227927) (lf 7305703368091958116372) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 8412553052910864777244) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526455) (lf 8486484158687564480566) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 101165136265224) (lf 1794139) (lf 1794139)) (node (lf 136348770959367) (lf 891813891624452122) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 12953329821) (lf 6863008545114027376684) (lf 12953329821) (lf 12953329821)) (node (lf 4362469408) (lf 112163071557696) (lf 4362469408) (lf 4362469408)) (node (lf 57731273252903) (lf 882802288551657480) (lf 57731273252903) (lf 57731273252903)) (node (lf 1008905281906409524) (lf 7231979452087373643814) (lf 1008905281906409524) (lf 1008905281906409524))))) (node (node (node (node (lf 548883) (lf 981884783653765174) (lf 8781442906086034505770) (lf 548883)) (node (lf 29140078338083) (lf 9150449846254446313516) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 8412697187890150195264) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642341) (lf 891820483057057800) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136398098442) (lf 13691347020) (lf 999903577860980798) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 7822284277342989189172) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 8855464088253328293964) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440295513) (lf 7453277316283856453644) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931262867980292) (lf 136348770959466) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 837769593363054646) (lf 12550856883) (lf 12550856883)) (node (lf 1080977173958426768) (lf 1035953265735155812) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3260711) (lf 828747003898052630) (lf 3260711) (lf 3260711))) (node (node (lf 17594132414484) (lf 8486421093999130017820) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819325099) (lf 105565599039546) (lf 12819325099) (lf 12819325099)) (node (lf 123710025195679) (lf 84669374873608) (lf 123710025195679) (lf 123710025195679)) (node (lf 1026906486276390940) (lf 7305703374689027883040) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1597603) (lf 12483354682) (lf 8191327239711350259754) (lf 1597603)) (node (lf 15369281669) (lf 8265096202707324796972) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 9150503904843137646664) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960551) (lf 1071975465952673800) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187979) (lf 1035944471856726100) (lf 999907975907491910) (lf 1187979)) (node (lf 1433647) (lf 9150485879449511854132) (lf 1433647) (lf 1433647)) (node (lf 981896882577490058) (lf 1008922871877861460) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3162371) (lf 909804097522712588) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 12416622741) (lf 8412616117599299239990) (lf 12416622741) (lf 12416622741)) (node (lf 48933972254741) (lf 792710503452475400) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195205) (lf 7969885235038023893014) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 8412697168098940895260) (lf 2080595991) (lf 2080595991)) (node (lf 864793395117523100) (lf 8486457139288823463994) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15101272225) (lf 101166075904008) (lf 15101272225) (lf 15101272225)) (node (lf 11543830572) (lf 7305658340891777351716) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 13221798021) (lf 900825487919087680) (lf 104465953521726) (lf 13221798021)) (node (lf 100617059360931) (lf 8412724198492798189612) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670172896167501956) (lf 8486484168583169130568) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584202856) (lf 8191020978444014092300) (lf 7584202856) (lf 7584202856))) (node (node (lf 1140957193) (lf 16107266160) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 123157382692916) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 136354072559706) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 7010483405318030360596) (lf 3244301) (lf 3244301))) (node (node (lf 14564139169) (lf 7822239228152575868956) (lf 14564139169) (lf 14564139169)) (node (lf 105015642742935) (lf 954863183674900534) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 891794094777597960) (lf 66526426865737) (lf 66526426865737)) (node (lf 3228009) (lf 7453223280784909303834) (lf 3228009) (lf 3228009))) (node (node (lf 8191210140627843104918) (lf 9150666010240467468316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 9150620990736868098106) (lf 105015911309487) (lf 105015911309487)) (node (lf 57181383442468) (lf 1071947978161569800) (lf 57181383442468) (lf 57181383442468)) (node (lf 837768490630152203) (lf 972867686445547556) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 106507) (lf 918844284475113544) (lf 1071975470918910040) (lf 106507)) (node (lf 58827831877675) (lf 8043600170231632674868) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 8412670172889455689804) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1035951068926492768) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 8486529193584326639668) (lf 12953460909) (lf 12953460909)) (node (lf 16174932173) (lf 8412724223781565628506) (lf 16174932173) (lf 16174932173)) (node (lf 3162395) (lf 891813891221798932) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 51683154083866) (lf 909809593067159560) (lf 51683154083866) (lf 51683154083866)) (node (lf 810733704162213916) (lf 7305766421785276301338) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 8265006124671624773776) (lf 8043600165833586163756) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691389089) (lf 9150503900445091135552) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 96764002959368) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035926879670681652) (lf 855775195645329446) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 1138821) (lf 1026920777309929483) (lf 999900283755282474) (lf 1138821)) (node (lf 10773132750418740527108) (lf 8265042159511796252716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1008911876761583680) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 107759119400968) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7526974222789667537028) (lf 112159515033676) (lf 7969885260326791331908) (lf 7526974222789667537028)) (node (lf 24741830492172) (lf 8412580087702768582708) (lf 24741830492172) (lf 24741830492172)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121024600) (lf 909828289194442764) (lf 8121024600) (lf 8121024600))) (node (node (lf 14295408787) (lf 7084324429206577840156) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1117018059967381604) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 7305631311597431685142) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 8486457122796149047324) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 792721498568917000) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 85771235967004) (lf 972878685319921696) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1409359877) (lf 1008908580441292858) (lf 1071957878195994672) (lf 1409359877)) (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 954873079279550536) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927727) (lf 5682263784414951669772) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695889) (lf 1117009265149542484) (lf 1071967769371410506) (lf 1695889)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 5167988804) (lf 1026937270387376212) (lf 5167988804) (lf 5167988804)) (node (lf 3252619) (lf 675621314945531924) (lf 3252619) (lf 3252619))) (node (node (lf 10671546515) (lf 98966515908636) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 9150485880549023481910) (lf 34638307581975) (lf 34638307581975)) (node (lf 48384216432660) (lf 891789696731021320) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260743) (lf 972859989864153110) (lf 3260743) (lf 3260743))) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 123157785346106) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 909817289648668680) (lf 7181475939) (lf 7181475939)) (node (lf 1008900880973791243) (lf 7010555471708161441828) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 188423) (lf 12886007872) (lf 999906881764573252) (lf 188423)) (node (lf 12416508069) (lf 8486529189186280128556) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 675616916899020812) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 16644137080) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (node (lf 1695947) (lf 131956428636256) (lf 1695947) (lf 1695947)) (node (lf 3260687) (lf 7969714097152671875092) (lf 3260687) (lf 3260687))) (node (node (lf 118759605059732) (lf 8412535038512355262492) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076653869361651925158) (lf 123157516910646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 81370839941128) (lf 15101272277) (lf 15101272277)) (node (lf 3309935) (lf 747682207518474266) (lf 3309935) (lf 3309935))) (node (node (lf 53330676293661) (lf 7822230229749414133804) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299262110) (lf 109964048269376) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369781444) (lf 891806189405683720) (lf 15369781444) (lf 15369781444)) (node (lf 900818890580885556) (lf 8781442903887011250214) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1155211) (lf 981894679258415176) (lf 7453367415764194721854) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 8855256909476329340980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 9150539935839179931724) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 8191075021639542636556) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1035953267949748324) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 1035926877456089140) (lf 16174686353) (lf 16174686353)) (node (lf 15101173961) (lf 1026940568922259546) (lf 15101173961) (lf 15101173961)) (node (lf 3293467) (lf 8191210134026410508308) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 864776897476165660) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 8486529194683838267446) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1071939182068416520) (lf 122610245001371) (lf 122610245001371)) (node (lf 837755301926486044) (lf 891797395594592282) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 12953460897) (lf 8486457142587358347328) (lf 12953460897) (lf 12953460897)) (node (lf 135805189808295) (lf 108863999754248) (lf 135805189808295) (lf 135805189808295)) (node (lf 1116991671687872523) (lf 8191246172719034187814) (lf 1116991671687872523) (lf 1116991671687872523)))))) (node (node (node (node (node (lf 155653) (lf 900819990360948790) (lf 8191327237512327004198) (lf 155653)) (node (lf 11476983971) (lf 9150422824656682041388) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 123158187999296) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720617126) (lf 882809985133166600) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 1035937874786959432) (lf 8191246185913173721150) (lf 24740957921293)) (node (lf 783720904639398026) (lf 102266661453876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57730333745161) (lf 9150566957436944203852) (lf 57730333745161) (lf 57730333745161)) (node (lf 974903) (lf 747674510937079820) (lf 974903) (lf 974903))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 7379535399074901999670) (lf 3959857203) (lf 3959857203)) (node (lf 16174915729) (lf 8486529217773582450784) (lf 16174915729) (lf 16174915729)) (node (lf 3277089) (lf 7969885233938512265236) (lf 3277089) (lf 3277089))) (node (node (lf 8043618171440365453450) (lf 8412616103305648078876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 8855473083357955145782) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 792718200033984520) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 918820095219302428) (lf 7010501426313609642016) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1335431) (lf 1080963975456096310) (lf 7453340383171314171946) (lf 1335431)) (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 9150611986836148224064) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320978986) (lf 108858631045128) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 385041) (lf 14227767307) (lf 1071964470836527172) (lf 385041)) (node (lf 11611234469) (lf 7527172400960118521908) (lf 11611234469) (lf 11611234469)) (node (lf 99740291233317385788735498) (lf 126458065109076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905708208312) (lf 7231979437793722482700) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14295474325) (lf 8264916049926136627228) (lf 14295474325) (lf 14295474325)) (node (lf 3557179412) (lf 864791191127326774) (lf 3557179412) (lf 3557179412)) (node (lf 14295916691) (lf 666609712007053320) (lf 14295916691) (lf 14295916691)) (node (lf 3211569) (lf 909828289865531414) (lf 3211569) (lf 3211569))) (node (node (lf 10805813389) (lf 123155772080156) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 8486403096093294919738) (lf 1532061) (lf 1532061)) (node (lf 6510329944) (lf 909815090625380360) (lf 6510329944) (lf 6510329944)) (node (lf 810742500255236140) (lf 855771897110446112) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 4630683653) (lf 102261695397899) (lf 8781560002974881234992) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 11543593004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 125357748158536) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235950) (lf 6493920523659648335884) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 13758980237) (lf 9150621005030519259220) (lf 13758980237) (lf 13758980237)) (node (lf 3211529) (lf 7305604288900155785236) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 810733701947621404) (lf 14563860629) (lf 14563860629)) (node (lf 101717107957927) (lf 8855355989767643299894) (lf 101717107957927) (lf 101717107957927)) (node (lf 118761551708308) (lf 1071933684510195720) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260747) (lf 7231844337501482516506) (lf 3260747) (lf 3260747))) (node (node (lf 14966595743) (lf 8486529180390187106332) (lf 14966595743) (lf 14966595743)) (node (lf 4228309039) (lf 9150566947541339553850) (lf 4228309039) (lf 4228309039)) (node (lf 15504007363) (lf 101166210138120) (lf 15504007363) (lf 15504007363)) (node (lf 94567328989228) (lf 101166076461092) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 999907981276201030) (lf 1630343)) (node (lf 11812520100) (lf 1116987273641803820) (lf 11812520100) (lf 11812520100)) (node (lf 127007486173379) (lf 1035937872572366920) (lf 127007486173379) (lf 127007486173379)) (node (lf 811091) (lf 7305604284502109274124) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 119856096428122) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 8855419039062914973748) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972619) (lf 136354743648356) (lf 14966972619) (lf 14966972619)) (node (lf 3227925) (lf 6494019607249497178132) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 7084387479601361141788) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 136351656640566) (lf 12416639157) (lf 12416639157)) (node (lf 16711950553) (lf 747680004065902600) (lf 16711950553) (lf 16711950553)) (node (lf 85771235328007) (lf 8781442897289941483546) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 12953329823) (lf 810742498040643628) (lf 12953329823) (lf 12953329823)) (node (lf 4362584112) (lf 900825485704495168) (lf 4362584112) (lf 4362584112)) (node (lf 1892455) (lf 1071950177184858120) (lf 1892455) (lf 1892455)) (node (lf 12080734260) (lf 999900283486847014) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 286731) (lf 954863185889493046) (lf 828759099868315690) (lf 286731)) (node (lf 15235113123) (lf 8265006130714777223212) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 131954281152576) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 999903577189629960) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 1080973871060746312) (lf 8191327250706466537534) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8855274923874838855732) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 9150593979034708475980) (lf 14564270277) (lf 14564270277)) (node (lf 16577781943) (lf 7305676342096147333132) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 1117019160485757030) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282405043) (lf 8264979114614571089974) (lf 12282405043) (lf 12282405043)) (node (lf 16175079569) (lf 9150621011627589025888) (lf 16175079569) (lf 16175079569)) (node (lf 3162407) (lf 972858890352525332) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 9150485866255372320796) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293658) (lf 9150666024534118629430) (lf 34088820293658) (lf 34088820293658)) (node (lf 6376087631) (lf 909811792090447880) (lf 6376087631) (lf 6376087631)) (node (lf 10470121500) (lf 747685506053357600) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597579) (lf 864793392365174842) (lf 7969885246033140170794) (lf 1597579)) (node (lf 15369347237) (lf 8855355984270085161004) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853827) (lf 9150666030031676768320) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856929895) (lf 111057654333448) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 1008922871206674439) (lf 8191327255104513048646) (lf 647199)) (node (lf 11879686285) (lf 8265042163909842763828) (lf 11879686285) (lf 11879686285)) (node (lf 8043708269824413548682) (lf 9150566961834990714964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7919747134) (lf 855760901994168332) (lf 7919747134) (lf 7919747134))) (node (node (lf 117108525670533) (lf 8855211860285916020764) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170917) (lf 109963377180726) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 738667307118723080) (lf 1744981) (lf 1744981)) (node (lf 3244351) (lf 8191210135125922136086) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 131951865233436) (lf 2214846487) (lf 2214846487)) (node (lf 1482925) (lf 116560715481146) (lf 1482925) (lf 1482925)) (node (lf 15101321433) (lf 1071944679626637320) (lf 15101321433) (lf 15101321433)) (node (lf 864785695783780396) (lf 891800694129475616) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 13221601413) (lf 1116994970222804999) (lf 909831590682116158) (lf 13221601413)) (node (lf 12282355879) (lf 981879283881033772) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 136352864600136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 15435874315) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8855392017465150701620) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 125358956118106) (lf 1695823) (lf 1695823)) (node (lf 3326217) (lf 8781343814799604269076) (lf 3326217) (lf 3326217))) (node (node (lf 12416458901) (lf 7084369465202851627036) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 8265096208204882935862) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 747678904554258440) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 720660609754202138) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1035913683316555804) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405471) (lf 8855464078357723643962) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264549) (lf 909818389160312840) (lf 57731139264549) (lf 57731139264549)) (node (lf 1116987273641295883) (lf 8781505953182282924068) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1188989884648439812) (lf 1080969473014235200) (lf 111063023288394) (lf 1188989884648439812)) (node (lf 1400875) (lf 7527091336166825705524) (lf 1400875) (lf 1400875)) (node (lf 1035941177416278150) (lf 1117002666804592712) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023651) (lf 6493974566855176880140) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1026943867054456843) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1008905279691817012) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 16107044970) (lf 16040845519) (lf 16040845519)) (node (lf 3277079) (lf 7453277320681902964756) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 8855419040162426601526) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 855766396733407240) (lf 52232909840411) (lf 52232909840411)) (node (lf 774704900767711243) (lf 972878684917268506) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 15100813469) (lf 7379517379178834346028) (lf 15100813469) (lf 15100813469)) (node (lf 12953575609) (lf 8265060184905422045248) (lf 12953575609) (lf 12953575609)) (node (lf 61029808136231) (lf 891809487940616200) (lf 61029808136231) (lf 61029808136231)) (node (lf 1026919677798285323) (lf 7305766428382346068006) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 548899) (lf 1008906378532012039) (lf 855785095679164458) (lf 548899)) (node (lf 55528894275619) (lf 7822320301741961707564) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 909834881834975240) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136196747268) (lf 981896878281670732) (lf 8781650082664010203198) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829174317131) (lf 9150611993433217990732) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528373178456) (lf 8781442889593360089100) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10182981046450943836164) (lf 1117024658312331376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 9150422830154240180278) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069697327248) (lf 8855473108646722584676) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863))) (node (node (lf 17594132414476) (lf 9150503880653881835548) (lf 17594132414476) (lf 17594132414476)) (node (lf 12819325083) (lf 8265006138411358617658) (lf 12819325083) (lf 12819325083)) (node (lf 123160269373646) (lf 738678302235164680) (lf 123160269373646) (lf 123160269373646)) (node (lf 1035913685262712860) (lf 792721502327144480) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 7158066364012550996100) (lf 12482723851) (lf 1071950177185366058) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 8412670155297269645356) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 116561655005256) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960527) (lf 122052770775048) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187975) (lf 116557561544788) (lf 8781650087062056714310) (lf 1187975)) (node (lf 3288719403) (lf 7822338320538517733428) (lf 3288719403) (lf 3288719403)) (node (lf 981897982089117834) (lf 8855446078252865290324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3187075) (lf 972854492306014220) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 7379508363183486566428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148056213) (lf 8486403093894271664182) (lf 12148056213) (lf 12148056213)) (node (lf 48384216547396) (lf 101164465094664) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 981870487788011548) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 8855392020763685584954) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 855774093314916360) (lf 123709958062240) (lf 123709958062240)) (node (lf 11543863340) (lf 828755800930730020) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 882795696851353733) (lf 918839886428602432) (lf 1071961177267748926) (lf 882795696851353733)) (node (lf 127005875298467) (lf 8486511174787770613804) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 8412724213885960978504) (lf 1630279) (lf 1630279)) (node (lf 62129789796400) (lf 666609717644263436) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 2214731789) (lf 16643981319) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 125359358771296) (lf 6375989319) (lf 6375989319)) (node (lf 3162383) (lf 7231844334202947633172) (lf 3162383) (lf 3162383))) (node (node (lf 101165808402580) (lf 100066027552796) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505322663) (lf 8855392018564662329398) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 909808493555515400) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309929) (lf 828753601236353050) (lf 3309929) (lf 3309929))) (node (node (lf 1318945) (lf 6715425585324827770924) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 1116994970223198266) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 55531914428452) (lf 792726996127137800) (lf 55531914428452) (lf 55531914428452)) (node (lf 837768496066019380) (lf 828755801064947750) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 221195) (lf 954873081225707592) (lf 122058139566174) (lf 221195)) (node (lf 58827831894059) (lf 8264961099116549947444) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259987013) (lf 8486457149184428113996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 7305631306099873546252) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 123154631311456) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1026919678201331764) (lf 16174686381) (lf 16174686381)) (node (lf 15101190345) (lf 8855446081551400173658) (lf 15101190345) (lf 15101190345)) (node (lf 3195163) (lf 101165002719252) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 8043645193033766928412) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 1008906379203444790) (lf 16711622839) (lf 16711622839)) (node (lf 50033282596890) (lf 972859988789870600) (lf 50033282596890) (lf 50033282596890)) (node (lf 819740897712504843) (lf 8191210137324945391642) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 1335331) (lf 8264961094718503436332) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 116561118134336) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 1071953475719790600) (lf 135805726941383) (lf 135805726941383)) (node (lf 98965375500340) (lf 8781505954281794551846) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 1204357) (lf 1026920779927552054) (lf 101166479114282) (lf 1204357)) (node (lf 10773348923200854310916) (lf 8412616112101741101100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336097181763) (lf 9150593972437638709312) (lf 42336097181763) (lf 42336097181763)) (node (lf 13282196222757368004680) (lf 1071964470836232200) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7527046280383705464964) (lf 1080976070084001868) (lf 891820485338775620) (lf 7527046280383705464964)) (node (lf 26391299260428) (lf 8486367063997741006900) (lf 26391299260428) (lf 26391299260428)) (node (lf 58829979607107) (lf 9150666036628746534988) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905775325369) (lf 972878683977744396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670547) (lf 7379472334386467536924) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 8043645207327418089526) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 9150666049822886068324) (lf 6107603027) (lf 6107603027)) (node (lf 3244331) (lf 720658410730946582) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397517) (lf 954848890023739420) (lf 88521223397517) (lf 88521223397517)) (node (lf 855786745484361882) (lf 7822320309438543102010) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269275294) (lf 101165807435784) (lf 123160269275294) (lf 123160269275294)) (node (lf 1080949681804935196) (lf 999900283084193824) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 2483101701) (lf 1026922976333217803) (lf 7305766433879904206896) (lf 2483101701)) (node (lf 30239724199971) (lf 9150539918246993887276) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 110620845065368920025317422) (lf 5903624713299868942348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 14630838362) (lf 1071975465952804952) (lf 1302667)) (node (lf 3154468903) (lf 918833287144243252) (lf 3154468903) (lf 3154468903)) (node (lf 5167988748) (lf 8855464092651374805076) (lf 5167988748) (lf 5167988748)) (node (lf 3260675) (lf 6272586620770541846548) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 8043591149838238384156) (lf 12282159251) (lf 12282159251)) (node (lf 65424633159703) (lf 7822338321638029361206) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 909804095508938760) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293511) (lf 999881587628425238) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 8486511165991677591580) (lf 6375858207) (lf 6375858207)) (node (lf 4362592311) (lf 125356808634426) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 972867685371379720) (lf 7181492323) (lf 7181492323)) (node (lf 1008900883859898412) (lf 855785095276511268) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 319495) (lf 12885426187) (lf 107764488405060) (lf 319495)) (node (lf 12416589991) (lf 8855464070661142249516) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106405347334) (lf 8486529204579442917448) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175186096) (lf 6272586616372495335436) (lf 16175186096) (lf 16175186096))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 136354475212896) (lf 1695943) (lf 1695943)) (node (lf 3293455) (lf 720657311219318804) (lf 3293455) (lf 3293455))) (node (node (lf 118759605141654) (lf 8486322014807327686684) (lf 118759605141654) (lf 118759605141654)) (node (lf 9076653869361651925142) (lf 125356540198966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 1071938082556772360) (lf 136903762026697) (lf 136903762026697)) (node (lf 3342703) (lf 828755800259641370) (lf 3342703) (lf 3342703))) (node (node (lf 10625612834976808796176) (lf 98967589650476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144030826654) (lf 8043681241621995257920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369781412) (lf 909820588183601160) (lf 15369781412) (lf 15369781412)) (node (lf 900818890849321012) (lf 855785095410728998) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 1269899) (lf 1008916276754251848) (lf 7969876249829001691198) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 9150404814656219037748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259986953) (lf 123158993305676) (lf 57729259986953) (lf 57729259986953)) (node (lf 991351) (lf 720652913172807692) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 125353654567012) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 8855473082258443518004) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174915785) (lf 9150612001129799385178) (lf 16174915785) (lf 16174915785)) (node (lf 3326235) (lf 855765300040679444) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581241) (lf 1026920777712959542) (lf 1581241) (lf 1581241)) (node (lf 122060489244874) (lf 720660604922314760) (lf 122060489244874) (lf 122060489244874)) (node (lf 864776894657298443) (lf 8781541976481743814682) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 11208532131) (lf 8855256905078282829868) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 954868681233039424) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 111063023042568) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1116991672963498036) (lf 891803992664358950) (lf 1116991672963498036) (lf 1116991672963498036)))))) (node (node (node (node (node (lf 286725) (lf 918834388870463542) (lf 972868785957175334) (lf 286725)) (node (lf 12013854883) (lf 7379562415175108132908) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 125357211287616) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 891817184522125320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143965709) (lf 109960223342664) (lf 891817186803892286) (lf 42333143965709)) (node (lf 837765199746654346) (lf 8264979113515059462196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490512069) (lf 8412724216084984234060) (lf 13490512069) (lf 13490512069)) (node (lf 7986798647) (lf 6494019602851450667020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 126453166194790) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 7822257256844736544822) (lf 3557187619) (lf 3557187619)) (node (lf 16175079625) (lf 1026943867457142880) (lf 16175079625) (lf 16175079625)) (node (lf 3293473) (lf 8191246162823429537812) (lf 3293473) (lf 3293473))) (node (node (lf 8043618172539877081226) (lf 8486403079600620503068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576115739) (lf 9150620988537844842550) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 101165404733448) (lf 1826911) (lf 1826911)) (node (lf 954848891969896476) (lf 7305649331493499338784) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 7969849217236121141290) (lf 1597575)) (node (lf 125906229436579) (lf 8265060173910305767468) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 8855473088855513284672) (lf 55531042086981) (lf 55531042086981)) (node (lf 60480320782378) (lf 1071965570347876360) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 647185) (lf 14228217940) (lf 7969903275824812474438) (lf 647185)) (node (lf 95119232770189) (lf 7822320306140008218676) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 14227947604) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711876792) (lf 7305766414088694906892) (lf 16711876792) (lf 16711876792))) (node (node (lf 12147925125) (lf 8412490002516081475612) (lf 12147925125) (lf 12147925125)) (node (lf 29140413874196) (lf 9150449851752004452406) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569923) (lf 675616911396012040) (lf 14698569923) (lf 14698569923)) (node (lf 3244337) (lf 999900282413105174) (lf 3244337) (lf 3244337))) (node (node (lf 720662262378037388) (lf 125354795368476) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581237) (lf 8855337977568157040698) (lf 1581237) (lf 1581237)) (node (lf 53332622901280) (lf 972865486348091400) (lf 53332622901280) (lf 53332622901280)) (node (lf 819749699241558060) (lf 7305793446681575456800) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 4630814725) (lf 102263910383674) (lf 972874283515314224) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 126457259802696) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080995317645164718) (lf 828743704692031500) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 15301927012) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8412670159695316156468) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1080980466318524500) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227913) (lf 7453178241490100633620) (lf 3227913) (lf 3227913))) (node (node (lf 12416458903) (lf 8855247889082935050268) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 675621309442588680) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293515) (lf 7305631313796454940698) (lf 3293515) (lf 3293515))) (node (node (lf 10671579287) (lf 1026906484061798428) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 8412724206189379584058) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 855775192826560520) (lf 15504007331) (lf 15504007331)) (node (lf 1080958477897957420) (lf 1071957877390688292) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1188959098322862084) (lf 1035933476740448320) (lf 108864000032838) (lf 1188959098322862084)) (node (lf 12349391012) (lf 9150666019036560490540) (lf 12349391012) (lf 12349391012)) (node (lf 927851487757353094) (lf 8855473093253559795784) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 7453178237092054122508) (lf 811059) (lf 811059))) (node (node (lf 1319057) (lf 1080983766665396314) (lf 1319057) (lf 1319057)) (node (lf 11215908654132681342992) (lf 9150566944242804670516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 15435907174) (lf 16040714443) (lf 16040714443)) (node (lf 3162391) (lf 7231889370199221420052) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 7379535384781250838556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 8265123229802647207990) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 765694402843820040) (lf 16711885001) (lf 16711885001)) (node (lf 1105931) (lf 855785094605422618) (lf 1105931) (lf 1105931))) (node (node (lf 15100813471) (lf 8855247897879028072492) (lf 15100813471) (lf 15100813471)) (node (lf 4362584096) (lf 8855337980866691924032) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616135) (lf 101166881308680) (lf 61029942616135) (lf 61029942616135)) (node (lf 981883684142137396) (lf 101166210678822) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 548875) (lf 12214919222) (lf 7010555475006696325162) (lf 548875)) (node (lf 8338730055520019054755) (lf 8412580083304722071596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 136352327729216) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 104460584468488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 1117002667811340360) (lf 972881980096708670) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 9150422829054728552500) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303684) (lf 8486529206778466173004) (lf 118760746303684) (lf 118760746303684)) (node (lf 136356019617974) (lf 7453250294686092181516) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 8412553067204515938358) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069697327304) (lf 1117015860944126048) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3211559) (lf 999880488116797460) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 7379562422871689527354) (lf 34088820228122) (lf 34088820228122)) (node (lf 12913153249393756454942) (lf 972862187813158920) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 981870490002604060) (lf 7305676353091263610912) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1335443) (lf 900822189384204346) (lf 891806191687614506) (lf 1335443)) (node (lf 12148056197) (lf 9150503889449974857772) (lf 12148056197) (lf 12148056197)) (node (lf 125907571876035) (lf 8412634141893413404744) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584211051) (lf 999917870841004040) (lf 7584211051) (lf 7584211051))) (node (node (lf 647215) (lf 1008922874092453972) (lf 972886378143219782) (lf 647215)) (node (lf 11611185293) (lf 8486403092794760036404) (lf 11611185293) (lf 11611185293)) (node (lf 927853687049044106) (lf 8412724220483030745172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7919616062) (lf 7969885229540465754124) (lf 7919616062) (lf 7919616062))) (node (node (lf 117110136283269) (lf 9150359765465805717532) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170901) (lf 8043681236124437119030) (lf 12148170901) (lf 12148170901)) (node (lf 48933972369429) (lf 747674506507681800) (lf 48933972369429) (lf 48933972369429)) (node (lf 3309887) (lf 7305793441184017317910) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 136349911810076) (lf 4228128799) (lf 4228128799)) (node (lf 1482909) (lf 8265096210403906191418) (lf 1482909) (lf 1482909)) (node (lf 123710025179297) (lf 765702099425329160) (lf 123710025179297) (lf 123710025179297)) (node (lf 900814492802809900) (lf 972865487422292000) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 972881985465417790) (lf 11074183301)) (node (lf 15503581351) (lf 8855419034664868462636) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 8265123239698251857992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 1138794) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 9150539922645040398388) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 126458467762266) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 6272613642368306118676) (lf 3178765) (lf 3178765))) (node (node (lf 14563942549) (lf 7379517370382741323804) (lf 14563942549) (lf 14563942549)) (node (lf 105015642841255) (lf 8412670160794827784246) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332425) (lf 101165002031112) (lf 53332287332425) (lf 53332287332425)) (node (lf 3342687) (lf 828752501724708890) (lf 3342687) (lf 3342687))) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 9150611983537613340730) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731139018789) (lf 972868784883023880) (lf 57731139018789) (lf 57731139018789)) (node (lf 1116987274916986924) (lf 7969885242734605287460) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1188989885118226438) (lf 1116998269764829248) (lf 999917876880851032) (lf 1188989885118226438)) (node (lf 58827026571307) (lf 7822239241346715402292) (lf 58827026571307) (lf 58827026571307)) (node (lf 1035941177349128326) (lf 9150666034429723279432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 828750301761896460) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1026943869671735392) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 8855446060660679245876) (lf 16174686383) (lf 16174686383)) (node (lf 13893214409) (lf 16643981418) (lf 13893214409) (lf 13893214409)) (node (lf 3293463) (lf 792714905257377812) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 7379562406379015110684) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184567) (lf 9150566945342316298294) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033349713947) (lf 882787994900283400) (lf 50033349713947) (lf 50033349713947)) (node (lf 774704907143184412) (lf 999900282681540634) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 12953329809) (lf 7822239236948668891180) (lf 12953329809) (lf 12953329809)) (node (lf 12953575585) (lf 8412634137495366893632) (lf 12953575585) (lf 12953575585)) (node (lf 131407143526599) (lf 909823886718533640) (lf 131407143526599) (lf 131407143526599)) (node (lf 1026919680415924276) (lf 7969849215037097885734) (lf 1026919680415924276) (lf 1026919680415924276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532012043) (lf 891813892698193962) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 109962706092076) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 972885277557686280) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552966797) (lf 1035940073541779532) (lf 1071961172301643838) (lf 112711552966797)) (node (lf 26391299309604) (lf 8043645206227906461748) (lf 26391299309604) (lf 26391299309604)) (node (lf 50032947060803) (lf 8855473095452583051340) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121139304) (lf 855785093665898508) (lf 8121139304) (lf 8121139304))) (node (node (lf 10537312403) (lf 6641602571436743295004) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069697294480) (lf 9150621013826612281444) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3326247) (lf 7305604289999667413014) (lf 3326247) (lf 3326247))) (node (node (lf 15944663597068) (lf 116558702215196) (lf 15944663597068) (lf 15944663597068)) (node (lf 12550824091) (lf 8412580091001303466042) (lf 12550824091) (lf 12550824091)) (node (lf 1008928926708908190) (lf 747685501624123400) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1035913685531148316) (lf 855785095008075808) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1089541) (lf 12483387450) (lf 972878686393663536) (lf 1089541)) (node (lf 125906229436549) (lf 8486457131592242069548) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747322053) (lf 8265096218100487585864) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960495) (lf 130849266532360) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302673) (lf 1080980468130512980) (lf 1071965570348154950) (lf 1302673)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 1071933684510949388) (lf 3195139) (lf 3195139))) (node (node (lf 1252017190627065862) (lf 7527082315773431414812) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 828761849185206420) (lf 900819988146356278) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48384216547348) (lf 855760899175186440) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211591) (lf 891795196571336726) (lf 3211591) (lf 3211591))) (node (node (lf 6375596059) (lf 8855419025868775440412) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 882795691481792520) (lf 1859683) (lf 1859683)) (node (lf 981879286095626284) (lf 7010528450110397169700) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1105927) (lf 954868679756480523) (lf 891820490707484740) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1008900881645305900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56629748359235) (lf 8486511190180933402696) (lf 56629748359235) (lf 56629748359235)) (node (lf 7584202800) (lf 8781316788803793485836) (lf 7584202800) (lf 7584202800))) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 126455917625396) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 126458870415456) (lf 7449731143) (lf 7449731143)) (node (lf 3211535) (lf 7305631310497920057364) (lf 3211535) (lf 3211535))) (node (node (lf 118757994446996) (lf 8043600157037493141532) (lf 118757994446996) (lf 118757994446996)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 972858889278226440) (lf 123709622493385) (lf 123709622493385)) (node (lf 3342697) (lf 7010510430214329516058) (lf 3342697) (lf 3342697))) (node (node (lf 35736342749213) (lf 7084360466799689891884) (lf 35736342749213) (lf 35736342749213)) (node (lf 864796144299327662) (lf 9150666026733141884986) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57181383196708) (lf 101166478606344) (lf 57181383196708) (lf 57181383196708)) (node (lf 864790088797028363) (lf 7305676356389798494246) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 352267) (lf 954873081494143048) (lf 130854232637544) (lf 352267)) (node (lf 58827831861283) (lf 8412535051706494795828) (lf 58827831861283) (lf 58827831861283)) (node (lf 40136939708425) (lf 954875278302806092) (lf 40136939708425) (lf 40136939708425)) (node (lf 1728691) (lf 7453205258689818394636) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1117015862219309152) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 8855464075059188760628) (lf 12953460881) (lf 12953460881)) (node (lf 16174932169) (lf 9150593986731289870426) (lf 16174932169) (lf 16174932169)) (node (lf 3244315) (lf 7231979442191768993812) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 8265006121918684200988) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 8855446061760190873654) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 999881586956746760) (lf 122610245066955) (lf 122610245066955)) (node (lf 819740903416971292) (lf 7305793443383040573466) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 2617548835) (lf 8412535047308448284716) (lf 2617548835) (lf 2617548835)) (node (lf 12953526449) (lf 8265096213702441074752) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941351) (lf 104465953177608) (lf 135805726941351) (lf 135805726941351)) (node (lf 1080962875944468532) (lf 7453376409769309945894) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 1335429) (lf 1035927976698888199) (lf 1071957877793341482) (lf 1335429)) (node (lf 11611185315) (lf 8486403088396713525292) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 8486529200181396406336) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282196226605860028488) (lf 909835981346619400) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7527046286980976582794) (lf 1117004865827602443) (lf 8781541999571487998020) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 864790091615698996) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 119860995244116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712122584) (lf 999900281742016524) (lf 16712122584) (lf 16712122584))) (node (node (lf 117110136283283) (lf 7527046286976412385308) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8265006136212335362102) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1117019159479009382) (lf 6107586627) (lf 6107586627)) (node (lf 3260715) (lf 7305658333195195957270) (lf 3260715) (lf 3260715))) (node (node (lf 10805813403) (lf 8855392004271011168284) (lf 10805813403) (lf 10805813403)) (node (lf 1581243) (lf 109963645616186) (lf 1581243) (lf 1581243)) (node (lf 122610177917086) (lf 855771894291628040) (lf 122610177917086) (lf 122610177917086)) (node (lf 1116978478555529244) (lf 101165808025632) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 4630585349) (lf 1026922978950807610) (lf 7969885249331675054128) (lf 4630585349)) (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 9150539933640156676168) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192058063) (lf 6051198665889813790732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433739) (lf 14630469643) (lf 1071978764487688286) (lf 1433739)) (node (lf 4228243499) (lf 8855355988668131672116) (lf 4228243499) (lf 4228243499)) (node (lf 42336164282380) (lf 9150611997831264501844) (lf 42336164282380) (lf 42336164282380)) (node (lf 3293443) (lf 828747003763834900) (lf 3293443) (lf 3293443))) (node (node (lf 12282224791) (lf 8264952078723155656732) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 8265060179407863906358) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 117112149942421) (lf 972854491231649800) (lf 117112149942421) (lf 117112149942421)) (node (lf 3342663) (lf 6272613645666841002010) (lf 3342663) (lf 3342663))) (node (node (lf 10805829787) (lf 1008892085552283676) (lf 10805829787) (lf 10805829787)) (node (lf 4362592303) (lf 126456320278586) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 90166933094408) (lf 15504023779) (lf 15504023779)) (node (lf 1026915282369413164) (lf 909828290805055524) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 581639) (lf 12886040640) (lf 1071964475802632260) (lf 581639)) (node (lf 12416589989) (lf 9150611975841031946284) (lf 12416589989) (lf 12416589989)) (node (lf 12027736546106338197510) (lf 1026930673317609544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 1026940570868416602) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 8265123228703135580212) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827023) (lf 126459138850916) (lf 1827023) (lf 1827023)) (node (lf 3326223) (lf 8781370836397368541204) (lf 3326223) (lf 3326223))) (node (node (lf 118759605141652) (lf 819740901202378780) (lf 118759605141652) (lf 118759605141652)) (node (lf 9076626847213796245654) (lf 126456051843126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 693636807732150280) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 7305676349792728727578) (lf 3252619) (lf 3252619))) (node (node (lf 10625756950164884652048) (lf 8264952087519248678956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 860289795624386718) (lf 8265042170506912530496) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 125909249589412) (lf 972870983906312200) (lf 125909249589412) (lf 125909249589412)) (node (lf 918833289358835764) (lf 891813892429758502) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 1400971) (lf 1008916277022687304) (lf 882809987549134910) (lf 1400971)) (node (lf 102815948431523) (lf 7379535397975390371892) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745221) (lf 125358016593996) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147495) (lf 7010501415318493364236) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1080989264223535204) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 9150620987438333214772) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13758963857) (lf 9150621008329054142554) (lf 13758963857) (lf 13758963857)) (node (lf 3178785) (lf 7305793440084505690132) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 7822320292945868685340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 8855464076158700388406) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244826) (lf 738675003700232200) (lf 122060489244826) (lf 122060489244826)) (node (lf 864776899690758172) (lf 8191327230915257237530) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 8855392024062220468288) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846502) (lf 118759604551688) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 837769595577647158) (lf 8781541983078813581350) (lf 837769595577647158) (lf 837769595577647158)))))) (node (node (node (node (node (lf 548869) (lf 954863182198259719) (lf 999890383721447462) (lf 548869)) (node (lf 15235080355) (lf 7822284272944942678060) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 126456722931776) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 909831583300042760) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42333143932933) (lf 109960491778120) (lf 8781541996272953114686) (lf 42333143932933)) (node (lf 837764100167843978) (lf 8412553066105004310580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502125765) (lf 8486511192379956658252) (lf 119310502125765) (lf 119310502125765)) (node (lf 16712130791) (lf 828755799320117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 1080990363466727526) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 102266795671606) (lf 3557187603) (lf 3557187603)) (node (lf 15101141137) (lf 8855464099248444571744) (lf 15101141137) (lf 15101141137)) (node (lf 3195173) (lf 891794097059708948) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 900805694495195164) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1080963973644107830) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338139) (lf 855768595756695560) (lf 6510338139) (lf 6510338139)) (node (lf 954848892238331932) (lf 738678306798600224) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1204363) (lf 1116992772475125814) (lf 855777394668585002) (lf 1204363)) (node (lf 12148121765) (lf 8412634126500250615852) (lf 12148121765) (lf 12148121765)) (node (lf 55530505150469) (lf 9150620994035402981440) (lf 55530505150469) (lf 55530505150469)) (node (lf 58830449360938) (lf 972888576092618760) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 253963) (lf 981901276059746388) (lf 909835983359918150) (lf 253963)) (node (lf 11611234445) (lf 109963242962996) (lf 11611234445) (lf 11611234445)) (node (lf 120410282221763) (lf 131955623329876) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449862207) (lf 7453340366678639755276) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295408773) (lf 8486276978811053899804) (lf 14295408773) (lf 14295408773)) (node (lf 3557064724) (lf 7527172402059630149686) (lf 3557064724) (lf 3557064724)) (node (lf 14698569875) (lf 693631310173929480) (lf 14698569875) (lf 14698569875)) (node (lf 3260721) (lf 101165136936982) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 1581229) (lf 9150485882748046737466) (lf 1581229) (lf 1581229)) (node (lf 6510329888) (lf 999887084514967560) (lf 6510329888) (lf 6510329888)) (node (lf 819749699509993516) (lf 882793494874718240) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 10000375941) (lf 1080966172666970123) (lf 882809992917844030) (lf 10000375941)) (node (lf 12282290339) (lf 136350985551916) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167502018) (lf 13422641224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131957436039342) (lf 7010429357724455305228) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433759) (lf 15301959780) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 8486457135990288580660) (lf 11879702699) (lf 11879702699)) (node (lf 13758931085) (lf 1117009263874359380) (lf 13758931085) (lf 13758931085)) (node (lf 3260681) (lf 7969687075554907602964) (lf 3260681) (lf 3260681))) (node (node (lf 14563942551) (lf 9150395794262824747036) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091735) (lf 116560447045686) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112082825364) (lf 693635708220506120) (lf 117112082825364) (lf 117112082825364)) (node (lf 3342667) (lf 7453205266386399789082) (lf 3342667) (lf 3342667))) (node (node (lf 12819095707) (lf 8855464061865049227292) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405495) (lf 8486511182484352008250) (lf 106115691405495) (lf 106115691405495)) (node (lf 1035953273856082082) (lf 882796790993436680) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1116987273641295879) (lf 7231979450987862016036) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 9740205138888510980100) (lf 105560230330379) (lf 1071965575314260038) (lf 9740205138888510980100)) (node (lf 12349472934) (lf 6863008549512073887796) (lf 12349472934) (lf 12349472934)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 7969687071156861091852) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 1117012563415990362) (lf 1450129) (lf 1450129)) (node (lf 11216124826914795126800) (lf 8412724202890844700724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 131956831289446) (lf 14966972615) (lf 14966972615)) (node (lf 3211543) (lf 765693307493105684) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 8264979100320919928860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 8412697182392592056374) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454554312) (lf 792716001010696200) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 126452897726475) (lf 882806692369694746) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10805813393) (lf 9150395803058917769260) (lf 10805813393) (lf 10805813393)) (node (lf 35738289045536) (lf 9150485886046581620800) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029942616103) (lf 855780690384781320) (lf 61029942616103) (lf 61029942616103)) (node (lf 1008905281637974068) (lf 1071957877524906022) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 286739) (lf 12214951990) (lf 7453277332776530870314) (lf 286739)) (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8265123235300205346880) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 1071961172301299720) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 1117002668079775816) (lf 8781623061066245931070) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 7010555458514021908492) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 131950724382826) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 8486340043499488362550) (lf 12148170899) (lf 12148170899)) (node (lf 1008919579920498832) (lf 9150666047623862812768) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3227943) (lf 1071938082557460500) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 8412634117704157593628) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 7822284280641524072506) (lf 32438948806682) (lf 32438948806682)) (node (lf 123710025195727) (lf 999883785980035080) (lf 123710025195727) (lf 123710025195727)) (node (lf 1026906483658555403) (lf 765699904562872352) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1597587) (lf 918836587893719098) (lf 8781541985277836836906) (lf 1597587)) (node (lf 15369412773) (lf 116559775957036) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 8486421118188385828936) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211047) (lf 118754235842568) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723245044590002182) (lf 1026937272601968724) (lf 8781623065464292442182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 8855337974269622157364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981897982156300426) (lf 8486511196778003169364) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7382745150) (lf 891789699013197836) (lf 7382745150) (lf 7382745150))) (node (node (lf 7822230220957683957892) (lf 6715425576528734748700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622757) (lf 8265042165009354391606) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 765688905285599240) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 882787997316579350) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 8265123215508996046876) (lf 6375612447) (lf 6375612447)) (node (lf 1417373) (lf 8412670162993851039802) (lf 1417373) (lf 1417373)) (node (lf 15101321377) (lf 792723697592205320) (lf 15101321377) (lf 15101321377)) (node (lf 954857688331354156) (lf 828753601907441700) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 13221666949) (lf 1116994971498381370) (lf 999903583229689918) (lf 13221666949)) (node (lf 15503646887) (lf 9150566939844758159404) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 8412697192288196706376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 7969660049559096819724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 16107233392) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 131956025983066) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 828750302298767380) (lf 3195149) (lf 3195149))) (node (node (lf 14564139157) (lf 7527091322972686172188) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 8486457137089800208438) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 882786895388639240) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211625) (lf 7305649328194964455450) (lf 3211625) (lf 3211625))) (node (node (lf 14966841503) (lf 1116978477548781596) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 8855473085556978401338) (lf 106115691372703) (lf 106115691372703)) (node (lf 57181383442500) (lf 91266444738568) (lf 57181383442500) (lf 57181383442500)) (node (lf 819754097556504628) (lf 891802893152731172) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1138699) (lf 1116998270033264704) (lf 118759604682840) (lf 1138699)) (node (lf 58826892337187) (lf 100067638165556) (lf 58826892337187) (lf 58826892337187)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 7010483400919983849484) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1035951068658057312) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607919) (lf 9150593965840568942644) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101190349) (lf 136355548954736) (lf 15101190349) (lf 15101190349)) (node (lf 3326231) (lf 8781442893991406600212) (lf 3326231) (lf 3326231))) (node (node (lf 120407194837147) (lf 7822284264148849655836) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515703) (lf 8412724203990356328502) (lf 1515703) (lf 1515703)) (node (lf 51683154083914) (lf 891795194289242120) (lf 51683154083914) (lf 51683154083914)) (node (lf 810733698323546123) (lf 1071957876719599642) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 15101075617) (lf 100067101294636) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 918839884214009920) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 972874282441244680) (lf 131407143526567) (lf 131407143526567)) (node (lf 1035926879402246196) (lf 8191210143922015158310) (lf 1035926879402246196) (lf 1035926879402246196))))) (node (node (node (node (lf 1106053) (lf 1026920777309929479) (lf 972878685991010346) (lf 1106053)) (node (lf 55528894341157) (lf 8043681230626878980140) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8486511185782886891584) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642313) (lf 999906875724562440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6346382602072256233604) (lf 1035940073810214988) (lf 7453376426261984362564) (lf 6346382602072256233604)) (node (lf 26391299309580) (lf 8265006135112823734324) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829040083011) (lf 9150621000632472748108) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121139288) (lf 891813890684928012) (lf 8121139288) (lf 8121139288))) (node (node (lf 12147925139) (lf 6715389547731715719196) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 7822284278442500816950) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069563076752) (lf 1080989262411546724) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3162411) (lf 8191048005539336503318) (lf 3162411) (lf 3162411))) (node (node (lf 17594132365324) (lf 8412670146501176623132) (lf 17594132365324) (lf 17594132365324)) (node (lf 12550758555) (lf 8486367067296275890234) (lf 12550758555) (lf 12550758555)) (node (lf 123160269373598) (lf 765699900402040840) (lf 123160269373598) (lf 123160269373598)) (node (lf 85769020735499) (lf 891813892027105312) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 872488965) (lf 981886982677020730) (lf 101166881767472) (lf 872488965)) (node (lf 8412526040113556504708) (lf 954857686116761644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8486457146985404858440) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927759) (lf 5534689831825006821388) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433745) (lf 1117009263874179083) (lf 972888577166475338) (lf 1433745)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 8486529211176512684116) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227907) (lf 7305586274501646270484) (lf 3227907) (lf 3227907))) (node (node (lf 1252030385236402182) (lf 7822230220953321111580) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1499191) (lf 8855337975369133785142) (lf 1499191) (lf 1499191)) (node (lf 46734747664404) (lf 882782497342062600) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227975) (lf 8191327228716233981974) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 4362592315) (lf 119859250413626) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 891802890870751240) (lf 6913040483) (lf 6913040483)) (node (lf 1008900880973791239) (lf 7305676355290286866468) (lf 1008900880973791239) (lf 1008900880973791239)))) (node (node (node (lf 73735) (lf 954868683447631936) (lf 909834889216999492) (lf 73735)) (node (lf 11879637157) (lf 9150593961442522431532) (lf 11879637157) (lf 11879637157)) (node (lf 12027628456416746422278) (lf 1008916274808094792) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584153648) (lf 7305586270103599759372) (lf 7584153648) (lf 7584153648))) (node (node (lf 2214731785) (lf 16643981323) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 12080463924) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 15033253984) (lf 7449862223) (lf 7449862223)) (node (lf 3244303) (lf 7453205263087864905748) (lf 3244303) (lf 3244303))) (node (node (lf 972878685320429716) (lf 8264961085922410414108) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7010591510958326464662) (lf 119858981978166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930389) (lf 999880487445102600) (lf 136904298930389) (lf 136904298930389)) (node (lf 3285391) (lf 7305658335394219212826) (lf 3285391) (lf 3285391))) (node (node (lf 35736342732817) (lf 7379508371979579588652) (lf 35736342732817) (lf 35736342732817)) (node (lf 864796144299327646) (lf 7822320312737077985344) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 125909316706469) (lf 855777391849848840) (lf 125909316706469) (lf 125909316706469)) (node (lf 864790093830291508) (lf 8781415882289246978086) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 614411) (lf 13422878792) (lf 7305793463174249873470) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8486322028001467220020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745223) (lf 8855392030659290234956) (lf 57730333745223) (lf 57730333745223)) (node (lf 135255098540210) (lf 7969714092754625363980) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 9150611980239078457396) (lf 16174817457) (lf 16174817457)) (node (lf 16175079631) (lf 8486529214475047567450) (lf 16175079631) (lf 16175079631)) (node (lf 3277083) (lf 7305766418486741418004) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 8412580074508629049372) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515701) (lf 9150593966940080570422) (lf 1515701) (lf 1515701)) (node (lf 122610245066907) (lf 82470351585288) (lf 122610245066907) (lf 122610245066907)) (node (lf 837755296490422283) (lf 7453376403172240179226) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 2885984291) (lf 8486322023603420708908) (lf 2885984291) (lf 2885984291)) (node (lf 12953526433) (lf 8412670166292385923136) (lf 12953526433) (lf 12953526433)) (node (lf 131407143297191) (lf 107764488110088) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116991672695062580) (lf 7969885243834116915238) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 1597573) (lf 1035927979182309430) (lf 7231979454286396899370) (lf 1597573)) (node (lf 12148056227) (lf 8855337969871575646252) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 1026926275271098432) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 972886377069330440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980775231620) (lf 1117004867103031372) (lf 972885278631592004) (lf 7527046286980775231620)) (node (lf 11879686315) (lf 8855301945472603127860) (lf 11879686315) (lf 11879686315)) (node (lf 99740291179273090748661770) (lf 123159530176596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712122552) (lf 101164465848332) (lf 16712122552) (lf 16712122552))) (node (node (lf 10537312389) (lf 7822194192156302082076) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 8412580088802280210486) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 9150666050922397696102) (lf 14698586323) (lf 14698586323)) (node (lf 3309867) (lf 8781442895090918227990) (lf 3309867) (lf 3309867))) (node (node (lf 10537361557) (lf 9150539909450900865052) (lf 10537361557) (lf 10537361557)) (node (lf 1532085) (lf 8265042167208377647162) (lf 1532085) (lf 1532085)) (node (lf 1843297) (lf 882793492458504200) (lf 1843297) (lf 1843297)) (node (lf 1116978477548142603) (lf 7305766425083811184672) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1409392645) (lf 1035930177937129530) (lf 891809490222497840) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 119860189937736) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058031) (lf 6124985642184786214924) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 14630871130) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 9150503893848021368884) (lf 7449468971) (lf 7449468971)) (node (lf 5167939596) (lf 1035944469642133588) (lf 5167939596) (lf 5167939596)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 8412526031313100505116) (lf 100615985488019) (lf 100615985488019)) (node (lf 531458844581576726) (lf 8412634131997808754742) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 119311307415701) (lf 999876089398525960) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162443) (lf 828750302701420570) (lf 3162443) (lf 3162443))) (node (node (lf 10805829783) (lf 8855446047466539712540) (lf 10805829783) (lf 10805829783)) (node (lf 4362592287) (lf 131953878499386) (lf 4362592287) (lf 4362592287)) (node (lf 15369789635) (lf 765703198936973320) (lf 15369789635) (lf 15369789635)) (node (lf 1035922481355735084) (lf 972878685588357156) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 1237127) (lf 1026926274868150283) (lf 909835988728627270) (lf 1237127)) (node (lf 101166882275492) (lf 9150620983040286703660) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007083520195) (lf 8855464086054305038408) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1026940571136852058) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 8412697181293080428596) (lf 35737416605713) (lf 35737416605713)) (node (lf 1958095) (lf 15301689444) (lf 1958095) (lf 1958095)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 8855256896282189807644) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 12214681654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 720658405899026440) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 828759098794573850) (lf 3187075) (lf 3187075))) (node (node (lf 10625756967207516225552) (lf 8412526040109193527340) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 999892582073188360) (lf 125909249589412) (lf 125909249589412)) (node (lf 954862086377865268) (lf 909828290939273254) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 1663115) (lf 1026930675532202056) (lf 8781532989073698357310) (lf 1663115)) (node (lf 102816082649251) (lf 7527109350565335220276) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166948361) (lf 131955086458956) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 7453223273088327909388) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1117018060974129252) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1116991671688314932) (lf 1466419) (lf 1466419)) (node (lf 16175079629) (lf 1117012562409242714) (lf 16175079629) (lf 16175079629)) (node (lf 3211553) (lf 882786897804951572) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 109961632350236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 9150611981338590085174) (lf 16711688377) (lf 16711688377)) (node (lf 122060489179290) (lf 747682203089190920) (lf 122060489179290) (lf 122060489179290)) (node (lf 900805696709787676) (lf 972862188887408666) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 12013838499) (lf 7379535393577343860780) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 9150539929242110165056) (lf 4765294659) (lf 4765294659)) (node (lf 1071983720075411622) (lf 122058139484168) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 864791193341919286) (lf 909818391173873702) (lf 864791193341919286) (lf 864791193341919286)))))))
set_option maxRecDepth 524288 in
private def p33822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad400a46b18d620052032c0d700ae0192892c05b2249450e0788059228545a60d49168a20f01f4883510380fa440a882c07d220943f603e90fc895701fc255409f80f2027a04dc0790135435603090d4895b01fc25644b180fe12c212ac06104a90a2603e8288850301f4140428380fa0a0a142c07d0509436603e90d8850f01f4143446780c6119a0a0c05f0281026603c8098812f01e404b409d80f20272866c07b219905fe03d817e82fb01ec0be418380f6060a234c06308d111ae031846aa3e71a1c34e50f1881a43c2861c0612185465e16c917280cb465c032516980e603b40c481649daf03648b44e759cea062c0c48e4c9ceb39d40c68ed6a32b0adc06d83e105c93f7e0d9805b06724652236c06308d916b62d681c30b351cb607285108e271d2c39646f98df21c4a791cfdf06723c8a3a3c72f0e8d1bc63af86f0a30f00548c38712a3e303ac09951ef805e113a8f6c07b039247828f5c0f5006547a61818668a3cf04ec08150db80fa436a36cc2d30c9515b62b686688483016c12040af8db202ba8cfc05b233d479607391e389b603328f0c0e72259477e4a483bb12c5477617580cca3b70bb406651d980ea45aa8ebc3392299475639986c0a3a71bcc39a51d189be191a8e7c003239b015c03251cb8d8201b28d7c403235d472607380cca38f0bdc323514fa29e02ba892c2bb224946ce07386d2a2a31cd43a0c7610e811b4e03e82c7019912be03f84ae80d3015c05786d30ebe1b040348005224d1cde057915102691b5e05786d30dae1d7c3ae86c10e6e46cc22b44b380fe12ca8e2c061059203328e1c4dd0b39470619c9136a37f0ce48b551bd806e023a8ddc6c50e3546e61a88266a36f036426691aca36b036426985e9235946ce00380668dbb1b7405751b180ae04d28d7c61f094546b623d86b980ae1ae28d5c6d3015d449e8938240a3430ce48d04b0787762c1a8d3c057234d46a6362872480db015c03651a7807601928d2c0d7056a44da8bcc05722f1468e1f082e8a3430b0489bc05722b61d2c389823f001e001489b515b80ae1b24376915aa29f453c121519f81e206c403a8387067205948ca919d8dd21bd289fc015015e44fc35a471f8e961c7a8cdc1cb06b1466606585148e7b1cbc39e46f98e961be236ac6d5015d1b8601c805701ae062403386e10221465e8b681daa32b03c40994277870e09da8c9c1c723230b2c1ec518f99ee1264646518d80ea09da8c5c3b707c5462602b80d70356076c09986e90e01459e03c80df0552459a8c3c74b0d79448e057912300cd461632c86468db71b6c057518386060c8a8c0c24b22ff0dbc1ac517d87760f8a8bdc1c707b945e6240803d00d145de18483c107151b8637087610d8545d6181838aa2e7137c066517185b6099a8b7c30306411c5e3af87168e1f1d74387516d8e021b163ae86c4a2d3016c8b4516b80b24532391c0c907b91c6638c872305cd45a601c80648d9f1d8436747218e420b9a8b3c049012d457e3b08718a29f453c387514b80b6457a385c1a9031602bc04686d30ebe1b3235fc9271282085c4e146b38e161c4c35986bf0d821cec8a551658dae02ba35cc0af0da61b5c35986b90d821cdc8a5d14b00d1458e3ae8736a2c31c4c3a5873aa2bf07e4120515d880611728adc065000604ca8acc08b05ca1b3c391c7610e45455e03f915589b203328a9d151015d45368a680ae8dd31d7437451518dd2453e3ae86d6a29b1b6487981328e531afc394514b800e1162372c75f0dc9452602c803b01ae451e03280af2247448c36046f78eae1bda8a2c485089544ce899870aa28706c409951418ebe1c2a379c7610de51cce3af8732a27f1d8436a513d87e60f6289dc6f70eae1d0a89cc6fd03b9060603d81808dd71bac3ab8710a26f04cc03291358dca44ce3af86c0a2631d84370512f86de0d72896c4dd019943be03f90eea2571afc38951298b721882893c713015e1afc36d512583f208fa390c0af0e42448e3af86d2a24302d488fc0b707b9447634086aa830b01ec0c243d78cf61a521eac3d7018e0f5288dc4df0c95446621a8540840f08141038676a22f156c34e5115820a0552889c67b0d59444616d83e2a21f03940f8437386e61a8a886c1ff0065442e0988154a21307641f242fb8d061ab2177c2fb05de0332883c20b05a60a0a882c2d10501440e16782828a2f155c34e450d8a1a02e428b51018d060eec19e50ff803600bc22450fd83fa0a8c14050fb80fe138420684b2992b43ec64a86050c22325a64acc9b0c0e325287dcc931922182c64650f985ce1c2c3af8720a1ef018c33b85f108d911960318464a1eb1ce4879c7570dd5080605f80c5006507fe0ff82010ced43c603184e108c943be27184b2a1db13ac06650eb8d0e1a8a874c5870b4d439e05980c103e1439626e8514a1c70fe407182fca1c308bc2f0423580fe101c11a459789b6018c242840508cd164e2cb80c90b25437e0e185af09ba166211ac4c109b212aa112c235044a00ca86ec4990add436e1698284a1b3080c14050d78932189286ac5f72185434e2798507019943461b990cf8ac61a82866c10102fd432e66c854f194d432633f8696a18f14842918032a18b1a5c3308320a1270c241da83889fdf424c84185eb1fdd430e10182cf04a943065ec8553180542fe595855316b1) (ReplayFast.packedGroup 6 0x12643134f3d8a3e160275dc07900fa01ec72d8f3d031e3aea98cc3c1104149761e088109e83133492e4ed186124c8a737c16111c5397e03c807b1cbe4c64768818d1cdd397e72f8f40a64705841c548db9152153c46d53218b0a4c7e1db9112a63b0ed41f2531b804e02ec0a04ebf8a9e432272fcebf031e397a98cc1890316391a73bc18d1ced4c5e89a8132a62b012c04d53138c624472988c27107114c3e104820b0ced4c3695b83af013145462cd80b50a25128e266840308ba4544251530b81ce144a358c05b03ea1ac2984c4d1080617ac22e530781e21cda982c077099e1d52981c2c103764592980c0d501b634a297fc1c7073205f2071c0e325fb070406652fb81c6070c06652f789d211aa81dcfa9210240f481d81c125ed40ee1fd83f12075493e30a861118c9317e305860f0c0e317a777c5b90ba53bae17083e29dc73bac777861f1dc5115e9278456a5f306c40788164a5ef0b2c1e9523181a200dc91485af0a1e061c91852f580fa0b4406652f381d603c471c52f18d6a1b0a39bc0590e6d4676075818d036205948ce8134a5df0a3c0fc918ca5db014401952eb83ee0a448c652e98b864b9e3458676a5cb13542f28458a5c70714970c0f902814aee27092baa2a706ac8a98136a5bf071c1cc82d107a544161cc9104a5bb022425f52db8cba1aa296cc0df01354b5e138862d2051162e2c586330d514b562b186a4a5a716dc2e852d186fa1a92967c6890d3d4b3607a817ca59718b435552c9883214ca963c6710bb14b1620c8538a587147c88c52c18cf21aaa95fc51f0a814af60708512a577103423352b9842e0a62228c6650ba5111e223801f08a14ade070809aa56b101c22452b38d3a19ac2ed52b18a3e150a957c51f0a8d4ab61db838ca55718a435452a9845e0cd2953c2f70cb54a962a78696a54708bc13452a18872152294fc67b24f14a762c286a8a5370c041dd833ea53319c42ed85d900a210242245297844200ca94ac30b06694a4e21f85dea52318b4312528f88321502946c1730af94a2e21c85d8a5130bfc19152878b8200ca942c67b0d2d4a0e29a865f0d2d4a060958546a4ff17042df8032a4fb147c2bd527b86f60ff293cc54b0d2d49de0918542a4eb04340ca527387660f92938c303071d49be0fe8282a4db01dc03a9262a4d719e434b526980e601c4933c1d90325499626e850b0199498e2dc86268ae7146c2b9517b85a20e648bd526180b61cec8b1912b22ca002c120525f80ee13443aa4f2b880a121c2324f1780960262789cf1303623caa789cf171e2606e47b94f17836e06cc0dd8f16a45303949144f2b836a06cc795525d880611ec928525b8386039489650f580b2457487a8132a4b3063c04543c5856e0f841e25257807a03642408066a4ab0adc1f086db0e260f12929c03d08ea494622c924fa3aa019a926c2cd0cb2492e26f8644a493071407c817ca48f02e405b8646a443022c91081dca48b19dc0ff80330b7e08da921c36f028149060db83390265066607a81bd033205f20c0c17d030204042bd4279851a07dc13c45f389ba166a2f6c5ed0be619da208c411081e19da899d133048148fe19c8fdf0dd608fa91ec33901d6449491dc6eb02653c8e791904aa47346d422452378cd61a7a91ac05f03960332919c3a307b148c625a808ca45f16dc2e9522d8196143a915c56902d548a62d781f0a44f0b2c0e791e0a1db073c876522587fe115a079c0f30281465e0e5805f232d488e0ee808d24431b3c37f521f89ce11b290ec2b50bce193c31d50ed85b243b290dc6e30da145b68b681dca43310142738464a41f136c907521789b6119290ac4db0a1d484e1818388a42302dc05a83d8a41f1014232520d880a1122905c03108954826184838aa1f30ad42f3864f21f20902903c1350dca1b7a89cc755227148161c183d2a40707fc11b520189b611b28ffc2d90e3313a4066427985661c6413c40dd8092037415681a3012d47f63759142a3f71b948a151f987060f7c1e951f7811647d68f286d0a3e31b1403651e58d8a47328dec0e1098e026a8ddd1bb239946de89a91cca36b102c20486768e370b641ed470986020c8210cc2190e121c6a8acc0d500820a4c8ac51b181ca143a1afc51b083e14ca1abc3570cde0d7a8b0c24322c211628acc07122b1449e02d9126a29f016c8a7470b81a61c2a8d7c077236d46ae15a91b48d67017435951498356452213bc07504ed468e15b91a2a34b01dc8d7515d899e4572370c0ed0dc11d868608c0c8ebf06ac8f8475d80c647923adc1ab23611d660d591a48eaf01c48de406b80ae01aa033c05700cd05960398164847f016c11f408f80e2023a049c071012509e603a827882cf01cc0b3416b80e605aa22cc05d08b1022e038808a893f01dc24f445780ba115a22ec05d08b9116e02e845a82d301cc0b4424580b60912121c05b048504d602c8134826f016409b413380b204ca24ec0770939128603b84a0811b01c4046409180e2024213dc07504f5128e03b84a28d6f1d7435b47518eba1d42384c75d0e111b8e3ae86e28eab1d7c8d546b18ebe1ac239fc75f0e7d1cbe397875a8ea71cbc3aa474d8e5e1d323a5c74b0eb11d263a587528e631d5c3a447038eae1c0a35ac7610d691c1e3b087308d7b1d8438340158d7a005235dc6bb00291ade35b80148d6b)) (q (ReplayFast.packedGroup 6 0x18402f836f07a64f248508d731b9a369469e8d8d1bba4f1c70448f79e0a4efc74e8e21096a1304263837b09fe16bc06180c101664c1c71993691f360bf414f80c30182018402a836f07a64f249e28dcd1b4a389c69e8dbb1b1a23dc70453c980c6018402f8d6f1b92368469c8d891bb238149e3c18b233d4f16030805508ee373c6d48e2b1a8236f46c88e0d11ef0b0447b4f9b80c63e6a719c0c301660e8417e8e32a60f01849c948f780ee133447b50a180c2017c23b8d771b9e36a47158d91056a06ac03b84cd260d3e6e6f88deb08ee37ba719c06300c2017c02a8deb1b8236646b38ded1a6206ac03b84cd01a6454c6f383930722360c6e982bb260d38860318e2d1c4211dc7194e9da77e3c1474e85ab029e37fa74ed3bf1d3a11d424080630b5642c274ed3bf1e0a16ac74e814f029a3e6a74ec0631d3a053c8314e9d88de11ec74e853f21413a7685080d7004a005c22484b5098e053c9d68f6d24363a726fbce0108e637da9e1c48121594f063308322a77f4ea44604f0d818a02cc2874f059e1a018c6a88f05018a030478384831e0616ac2cd4f0da77e11ec23c8f0b1e1a16ac859521b8316486a9dfcd5727524efc6a485af11814efe6ab805f03a605542d590b31aad4ef639c916321e645940048134921717a4436890aa753167c85e93a90b45386e71a84731c354eee2de85da91ef0104385486d8c1e185447b479d8f3a0764436460380ee45222ffc6030cd617fa9dcc037228d4ede778847b1de54ed603193b3a766120c23c9064a767418423d906ea7634ec4240847520c94ec682a847b20b54ebe006845ca75b03040108017033e4da41cf812ea43700dc8fa808c9e8b063c90d4e639cc63d140c68e729cc7063c0c48e62a75719ec354515386720b048a953a98aa623529d3c5790b314e960fa9388a74742f42b353a18a3614ca47fc0c301820fac1ed47c98f921fdc10b88fea73f35ec6a48d230316351a6bdd39f1a5206346bd539f831e0624693539d842e175290dc08d2436044a978d2f100cd4e6e1b892cea4a3004c002925086db1a241b6869ea4a70ffc92953999182153443b539780c638c42f58e1ea17b0e049cb90b3217948ee340862f0d5142f6031806120c63f8c3518687119217a483950b3818a03042cd5009a47609127fcd0b3200e3fe42f29008a16742f485885e7216542f62f485eb21794e5e2a585a311814e561dd82faa7270b6c131539180c2017c185835ca71f018c030938d8b7a18021e2c1ad07894e2e15a9260a7130ad489346b38d6609029c3c28907420a0a9c2c1f527070b0c12053818402119a9bfc4e908cd4df630f8844a6f702e405b864a8aef15dc0c25379893e18ec3a58744a6ef0e8c04b53758ad605aa9b9c4150ced4dc605980b1080e013c019536f857609129b6c20305054dae07e8140a6d3067c966536789ca1054256536580be4d8e0f78154a6c34804246535f8d120dca9aec55b22314d6e21193598b72173a9abc65f0a694d5628f85af0b6215f40cc92b0a6a74d243318620a6a319ec349452f8cc614bc2e9534f8b7a17629a6c609269716dc2e752b58bb6176402892b4a693161c2b7443d885a10f4019534786ee05628f7c01b23dd4d161dd83e4a687012c04f5341874e165299ac59500f201f41788227055d49763058694a26710e42464f5ba266019a788c5530d2d16562ca88349d0f18c442247758ac64b422cac37b101e16543ba8e870ac61a843e180bf017a02ec34387c10c960f7431883c120a53a1e1bd83a9017a02ec03e8e870f3209c41ee83c120253a1e1bd8e8702c23c4413888cc9e2301f403d8f5a9d0f0dec92e8e8704e201fc03d8f1111c5497692e807f00f63c42743c0bd017601f41ee90128eeb16541d4880f0eea0dec05f80bd017601f43e687a11d0e13fc48983dd0c8e4cd44884e87913e0224743933f84e22442743c07900fa3a1a2cac7750b2a1f3440790cf9cde24427a9c6850b7619a27a6c2931d0d16561d4878b1e9a0dec7a980bf017601ec45f8595219d3d361bd8f4d267b22fc2c388c2a67301fc03d857ea6331a1c34f50cf82c23db27afc37b0d3d3d4e1bd8f4d8d3e02fc05d807f00f619b42cd85829e23160433690ce8eeb203c3d9931b06f60ea43ba9319061201e403d933902c20e3c72e8f11051e0a441c58f5f1e9a0ce412b8f52a6731dd479e88bea6330e943b883090cfe45bc19184950d2e083c08287910a96150c33885da8eeb1ecc3ba8e6f86120f0498847758eea23cc45987b306f60ea43c5807f00f201ec99c889901123974737857f26324cea99cc67f0d2e154427c8886a66b0f0496b477587521ecc99a931b06f61dd499c933d0f2212543b881292192152c0ac533da67a0e943b8533d8cfe460c34b81050a96154c950877ea6730ea43ba8ebf0f0d1dd61d48774a66b203c99a933911494cee2c29112a6730c2479e83c10716058445f533781120b6c14b53358a9e432440753338c521aaa998c3c10d553b3e11785da9d7b3b3c75e818b1c894cbe2aa8540a65b19fc34a532b84560aba994c3010645125610b916e8923124424a913e9f730a441468e8e9cfb39f41478fb89d9b16e42e84ebb80fa3aec994818b031a3b32994cebb00f201f472081891cd139be7378798a64f153c9414f3d80fe01ec79e5325820a0c8a991c5b904e2) (ReplayFast.packedGroup 6 0x3b9a6a3c4b509a6018402a8d4b0982354c2018d590bd2457439a8741093a15a42b588e71a8d131603880771a4613146a94e2f829e0cea710c3b725ad3856138909291bb18bc1dd911c914f1ec419d82a308de229c0a780630b62009400b8ed511ba156422448e7818200840c283a302fd23760318d5100be3adc06b81b90b3e161406084b50982131c27f8f011c9601dc26780370c063b0c46e8181030e488a46ec0631aa2035c02f8eb700c23b7c06180b300aa0e0c1ce83a107260bf477b8ee906724952453c8c1067611bc15185850f620314059850f0982229c29d857b0abe10fc2a5858711ba239c6e6c6150d31229e1c085668f6311bc20c833b0a960a8c0318025002e1ec422484c11b9a3bc49d6806320be16147b4857f0ad614e44534dcd88de1ec41518dcd1a9a009400b8449098237ec25a8e01080601846e184d300aa17a48ae87350e8212742b593ad1b09373615184d308de009400b87b10892131c260833b018a02cc030805f00aa11ec8358f271fca3a7c03b81b901a2373428a8e151bde40da70ac0611fca017c7938025002e1124260906b00aa196483a82c3277a4c226e6c54b0ac61a6446a47b18676018c29f93b71a991d960ec85a88c07035c90d433b80be1ec419d847b08f23ce415186030f620cec23d84791b9a1d948224dcd80c2401219dc7b100c6018419d8ff709063fea19dc7b100c6017c19d8d559e62120c79a433b8c061ec4031833b11ff40f4241903e86770ad43d880d9054606e430188ff1b9a161489b833b1aaa120c1c0869511a935560318d551e051d96269805503721d946f7c0d9056a1d5439b86c1239d37366e6846f018a02cc287806100be015470a847b0e3641148028f390982131c06c82b5037242dc6f78eb29c2b373423780c50166143c031806100be015481e8f311fee11fc06c81b9056a130426390a51d5a37be98280371bbb1b048e64dcd80c6120c23c88c10b423c1c0a58faa91ff4ed43d8c0630f6223fc30182a31c6237340a58ddd00c638826e6c46f018a02cc287806300c2017c02a8def1c3e35cc6e684d3037238bc23985e91c2a13042638e271a7a457406a938a9c630a8c2c28d5511fd378623b847d1c2135560a585b291ff018c6aa460380c6180c47f8d559aa2355423b8d5891ff180c47f847b08f23c2a47fc0631e06120c78346038546018c47f93b30b0a11bc06280b300c6018412e814b0b66145428786590bfe180c23d8479200a42ec2f588c88c07018c030805f08fe13046f084831f9a3ea47988ff7215e180c8524de180c6018402f90b51f9e3fec79a8fab214e180e26b82c30c0523fe2c2846f018a02cc03188ff029616cc28a86591bc2387c710cda10b4223026f0c06100c617fc6ee8dcd272e23226eec477118216846d448ff80c61ec66fc8dfd08ee380223fc47f2132120c84d447f88fe4f0a38dc47508f611e484f42a3a7523c149df8e9d05461c6c47f847908f6018c3d893b301860304059806100be0fd412e8fd11f5a401479c803b01ae06ac8e686c10d8e450438181dd1bba0bf432c90bb0bd64e126eec3a105564da4759818b1efd241e0fc912691ff3c149df8e9d05461c6c23c87b108f6018c030805f27663eb48028f39208a035c0d58759056a470419b88ff21191ec62d7814b20d91e9610b83268e374efc74e82a30f4a0304031806100be16bc3d890611e623fdc7d480d7035642b46ee903d056a1d648e0833721020fac38d865b0bfe42bc2f3864f120d377603183f504ba3f3401d806300c23fdc06180b3239a1b0436191410d7a377417e8659215e179c9c24ddd83ea0a2c14f821b2056182444ac2bb22951ec674e82a300c64ecc1518483277e3a743d285af00c63eac1b787b111fe42123d8c05f00c63cd40d580d700c246847fd47a580c642ac24190b0866306dc8e042a3a77e3a74710805f0b5e056c9df8f051d3a38842d793a908de031406080b300c601840128021002e0a8c28883310f6211dc23e8dc91b42384447b8449089634e43d286590bfe38942f3889502461e4c044818b0f7e36ee6c48da5874205f23d2c0630b5e36840308dc900be35bc06080211f3636441bd822b1b4a36240cf817d072e0e4c6ec836f1c0a0a3c19c87a49b4b034c031805f1ade06ac0308dc9018603040c581dd0e021bfc37486f31fbe4be4702838307b1364603082628f631ec447b8d408f6301846e780631c4611bc05980c50a2201c42d7805f00aa35dc6d481ab01a61ec432c8e35058613542f58da48f6337c46c88dbb1bc20a3c3d84dbb8186008c1414d918b5e36a406083a1075e4da46c8818b0f1111c671184711c31369639b93bd00221172198c0631c3e38cc059846f018a144447b8d3d004a005c2258e2f066216bc6d280d300be35cc0d580c11bba0a2c1d093691b1a062c9108041045636ea6eec0611b9a018c70f85e90b5e3694069807100be35cc0d58ddd1f3619642ff8e3104ba1efc3f782c309aa36ec10891269bbb030c01187b1051e0a0c6ee48f78166005c98642a39d3a018c15188f72143387c719ce1508e638ba47bc2a300c623dc708847d1c4523de23884771c310a8e9df8f051d3a38842d780c10042005c01184c1098e0cc41bd88f704ba3e6c850812f087e08dc15183a126d238ca850c0c300460ebc0cf83a3050238ce98080c30182))) (q (q (ReplayFast.packedGroup 6 0x3446db441b80c623dc0a882ad898e11fa089c08b0546018c1568f971ade3e4408982ab00c602cc00b809b1b423eaa089c06300be3c6407580611f1200e42378055004a005c739807101a2369437f86d1011a12d412e8f85234e07d436186b52262106c0898fa50a56112237fc0631ce6034437f4da580c639cc068805f1e3201847c48039030e398c6d28f9f1b6f06dc8d04da5804203040be838300c64bfc7c68da5052209747c24da580c2018c7c481f9057603448dd918c9adf0a8c031805f055a3c6407580611f12022c06080211dae0ad436087170dca49047cf8d6f030e36947398e6325fe05f47c6838325dd3696151808b055a018c6b7818700be3c6407580611f123b5c36086e524821b2439482b501b202cc00b809705160f941724da18902131c7d24d6f80c6017c78c80eb00c23e2476b86c322621b3c06c803908de044c2958d6f1f4a12047d54d6f80c6009400b8449096a131c0468e728727030c060839307a534e6151810500be054a0d0c0c10166008400b81a11b4a025a156c2ad0356017c03181af1e66022c15181051a72356e2d581549a73017c03180d7007211bc06280b30a1e12d479a84811e5a473426386c31cae1b3c04946ff80724792371d1f501250ab6156846f018a02cc371850f096a022c15180d70072018c02f91cd0d821b0c37286cf0126352c72b42ad818a02cc23786e30a2a143c04582a301ae00e403180c300be005c01184c70986473436086c30dca1bfc1569377050234e47968d4b81d61d6a69cc03900c6018402f805509023fec79a90a7205a03ac6ad46ff81ae018c06180b300aa005c0118d9105e619649bb82810dfe34e46a5925f212e12048534d4ba13a120485a4d3985860aec81746ff80c6018402f8f1d1fea3f547d88ffd00ee0afc26891488dc7022c15180d700721b8c8f287008dc7167c04582a301ae0304031806100be00840ee8187031e1b8c7408e631cae05f41c983971d4a48f474546e3830e02cc00b8099098e130c0598187002e025c0c480d700720304031806100be015401082a7055a0e840be8f771e9e3d747ba8f571e2a10048d380eb0dbe1b0a045c0630546030c05980171bf2022c6d086e30dfe034c06d8d391bd60fd4155930d09fe0bf237fc59f0dfd1b8e031805f1ade0a8c6fc808b1b4206ac07581350dda1ca4373846f00c6368406280b30a1e145432686e31a9600fc0218d39098e38426a5c4b50d9e018c02f8d6f01d601846e48055012634e42638e110986352c70e8dd91ab7100436f4d4b8166005c04b828b00c2018c6e482a11bd60ad406d82e68127063c04946e3896a1b3c031805f1ade368407580611b92030c02a8023030e0ebc0888d39098e130c7088e1d0086100436f82831bb11b7e03a81f90d69044601f809381a60232045c0630116054470f408b80c611bc045852b0a62384436f86e300c6017c6b780eb00c2372406280c3018200841fb8d5b026a1b9c376915f2256024c6c4817d0ebe0e0c1cb8e051bb20b0419c81f904f6091431885e30c963892049c06300be35bc07581350dce44c43678025002e112425a8093098e34e2049c0eb007e46740c6809302220e0c145831d07611b7e237808b0a56018c2988e110a9a1b7c6a580631a72368406986fe9a9707ac9cc46df88de009400b84c70891022e031805f0a96041406080211b76022c69c86df1b1205fc0cd81548dbf018c0828dbb011634e405980170dbe025c3c488bb02c20e8441846e380be152c88a46df80c6017c0458d390a9604140d181548117018c02f8d6f01d6022c6c481b1240e36da045c03f00c6017c6b780eb00c23724060802102fe06140c381130dbe1b8c37286d1248204d470280a10732022c6a58dd89b77152c95888a09b6f00fc0c681128ebf0304010875e9ab7018c02f8d6f018200840db81b11c0a36243afc19d072605f237fc06300be35bc0d580eb00c2372406180c100aa356c0ee87010dfe1ba4379875f24820cdc70283eb07a60e0c1c991691b11356e031818f1a72030405980630042005c0c381891b76025a6acc18f2445354e02f81549aa3034c7a24d4f8ce2151a6a3c43f114f4b1c2a3433b8bd20ad406d926108ba003400993888547229c1518063067637dc6fc433b914e0cec0318d47029e35426a5c28f052237ac12e8db69a8f0a8c4538d47067535262398d769a8f351c239814f1a9d351e0a78d588eb30ce43ac4d45a2da4732453cd470902229c6a28e2f00c63c1a6a2c2a31a89351e03182a3114e415419d814f1df9351603193b0914f0a8c03193b106760a8c23a847b029e3bfa3d8c05f1e5d0a8e19d82a308de1d5e01280170892031405985590a1d0a8e3d8833b029e0a8a262c05f035e06e46af42a3896a0a8c45384d30f620cec2c280c3018202cc03080550eae35140dc84c508f63b8426084c709fe16c47848e531db601dc06886031bde454c7648eed1df60e4c1fa82fd075e0602262c1b909a60314061806100aa352c2628d590982131c27f85b10bd2354c6918d4922ba034c8b191650586191c6ad4d4580be351423d8eb88eaf0a8c453846f1a8e11ec6a384b509a60314059806100be01547708eb90982131c28a81b91e12394c03b875726123c3c32c8def1dd91d5e068807700c23b84061805500461cd48b186cf22ca1d5c15d828b0506) (ReplayFast.packedGroup 6 0xce436786df1b3a02346cb818725fe35ea1c9c03f01d606ac1f58092854b054411dc0eb00c20ab469d8d291a5a01dc266823b1a620ad43c0423b880613342378757096a01841568d2d02a234a4061806300460aac1fa8d410c9a196427f85e91a8617fc47782c326f2218c0ec861f0f2634bc1d18288822311bc14f80a909821d5a054c08f053e0a740a882a301d6022c23780c501661d7c15280a9035608ec28784b509860e4c69b818f02220fae367886c872711bc06280b30a1e130c25a81ab01d6010c239886d0d9e024c6a0423b82a223dc05480eb0b3e16ac1f583ff00860e4c0d584b5098608ec05284d31ab234fa11dc06100aa1d9c6e0823b1a611d9e0d580eb00c2036c6ac8d2d1a7234fa1f5c1ab00c2371c6f48e17056a036c26987368727031401284ac854b022c14f808f11ee1d7c14e8151054603ac0308055054a23fc26683931b8e367c6f48e03056a06ac06d91d6872711cc6d484731be211cc0308dcf01b606ac0758055056a453419c8e0c854b022c14f808f11ee1d7c14e8151054603ac061806100aa008c1c98da31b96384c6f681ab07fe010c06d886d0de61b3c35a86df03ea376c6dc82a5220a0a046c5838303124be2152c28b054a496469d4391872243f21c9c29d01160a7c047875f0546030c06084cd07d60e4c3b380b3002e0e849bb439391ee0544075846f018a02cc03084c90a1e15641c98dc71bd20ad46cf87818356036c39b439389920fac3c0836f07251e060828d7b034a1e1420f87809a7306e406d82b50e6d23fe70984731c5523de039807100ea030c0608021004623dc6938d2f072e0a041d7817c91ef01cc03b80b3002e068498684c31b1521b637381348f930cdc96f476786de0f4a3afc08f053e0a7404582a30556196470d806100c617fc1c080eb00c20154179825d06ee17843af8dcf1c3236f42f583ff008607d43b3918727091d7e239886d0f9236d2155c15101860304059802107ea0bf41d782ab074205f46bd87888153367c2398da8811f0a7c14e8151011611d423d875f011e0ab47d3408f8ebe022c23d829f053a05440308f8b0ebe022c1518039053e0a74075808f08f6054473d80a904ba3e1a047c75f053e0a740a8808b054623dc04780d101b239aa047c46f0eae12d40a880eb018a02cc69e8ed70d821b94089808f1a7239e432685ab0a29023e76b86c30d9e00e447f808e9a7b11ec7c94d3988f63b5c15a86c90e520b9c73d88ff851603ac76b86c10dca490436186cf08f600e4011808d051e06347a58fa3220a3e3a47bc75f011611ec23a829f053a05447d3475f8546035c01c91b71a951bfe0498f45099a100c366873f27421272358c4d5099a400222ac6c10dca1d6a054c1f500e203448d386c10dca4504358813508aa02a412045298a5219da198c18f0312399a14fc29d0dde022c14f847908f61a6214fc2a3053e0a74082806100be0cc40e986ff26ca21641c088d50aa222842a1866d0cea0f941d983610e9b0eec40646ff9182154c377c38111a90cc60828d52853f0a8c082805f02aa0a741fb808b018202cc151829f03e211bc062850f066234f40c384b503a61bbc2cd8e2c8ddf0a8c01f80eb0226216437386cf011a03541f44331855a38ca14fc0eb018202cc01080170b3e16bc71681b909a6044c37781eb0e9a1e242c6856902fe36340c6856b1a7a389c2618098853b0a7c0458df70546017c14f8d6901d601846e1808b00aa0ab4699803f066212d42608dfb099a100c11d8d9b053a1b9c92086ff1bea06c43af8d84853b01c40308dc30186015401186cf0d6a1b7c0fa8dd51b620a0c145829d011e03546f246ff853e0a8c02f8d6901d604d211dc03f00e203ac0d5809301a61b4436686e90d6e1d5411d813286630a8c082846f018a02cc02f850f1a7216c40ac42ad8166005c263930c853f022c23780c50166018c23d829f01a2035c9d893b31d3e3e7426385b10a1d0a7e1518039239a022c23d82a3007211bc06280c30166018c030805f00aa008c36186cf27624ecc7f28f271a7216c4075850f096a1304263906b1d3e100c04786df05160a0c80d4113837204d2045c06301160a7c9d882ad01160a8c031829f022600e423780c5018202cc01085b10a1e12d42638e9701a2473436186cf011a061c0c690e71ed20e740be42ad8116018c9d9829f8226022c1518063053e23dc47f88f70dfe044c151808b0662018c0598017055a4c32198cd5501d60364082846f018a0304059806300c201546d08da50662120c7fd90a7056a3b5c36086c30dca1b3c920908507e248c46b790b08663036406280c10166018c03080551fee0cc485282b51dae0fc436086c30d9e48c46b790aa9b4b009400b84c1046a4ac42244da19d5e120c7564d6f83724c126aac06300be355247bc15102251bfe089808b00c6054423f441b85c20fa2198c0d900c6018402f8f311fee420415a8330853f018c082846f004a005c14f815108fe112422585430ce20fee12e85da853f0fec20d82db03a6018c06180c10166018402f802102a223dc0f8922909fe438c14f83a106de05f41e986ff1e26120c7fd8f35205a48f484248f7875e061c03183fb08360b6c0e980c30182018402f8023033a0e8c1b7828107a61bfc2418ffb1e6a40b47bc919f21091bfe031806100be3cc4756903b1fee)) (q (ReplayFast.packedGroup 6 0xc8276ececb1dba062c72a4f778a4e05ec2be4f75a6522dea7afc425097135866b085369ebb4a144e74f4f821a4a0a7a5c31125d13d2620684e109593d164bb842312d93cee1dd8b489e730eec3564f358c5244a23f5d2630fd53cce26084d90a82148428f84b29e63136428a4f2f86f60982796c36f04c13c762908f0a9e37046c0194f198b0e444a78ac4d909653c3e08c91e69e1713c42594f0981920f6a783c07f0a82150c20391ea9e0b13042a04f038c22184c6354ee9880e3ba2780c44125013bfe28f84c11dd13bf62af85429df715642a04ef78ab216ca776c5532191223601c888c910b00e44424ee98abe1502773c55d22313b860e383d89dbf04148c14ea59d4a2bfa76dc67b25493b5e1db83889d93153c6694eb986020c9275bc4fd01993ace0e983e49d5b1a0c1dd86aa9d4b498c57b4e9f83c2033274ec24f0bfd39ee20a8e7a9b1b0b1c6c64e978c160f5a62bc54f0aa2315a745c437269d3a060e280f902fd39f69528ad09cf7101c2ec4e7987661aaa73bc5bd1cad39ce0ec81969cd716dc30285ce9ccf043472cc51b0a6d38ce7198cc49caf1a1c2fd4e338c5e32fa632c62d0c623192718c62d0c623302717c587193938b6316863115f538ae2a98c329c4f146c9a44e1f821a065a70dc54f0a711cfe39f815a9c330edc5df4e178c5a4eaa24fc49f18d11a862a586a09c2304349934df7821a4ca26f8c10d0a6908ce11985de9bd719941914de98cc614ca6e3c62f2239370e0de80cc9b83083c1934dbd821a0c8a6ddc6290cb536de3078d029b6b16d43134db18c5e4eaa6d5c10d064d36a60ec8da5876e0f923ecc0390fb1368e11585e09b4315342a78c6a9b3f108c7774d9d86f6099a439c03910e5366e309935a9b3307640c84d958a9a2a9a6c6c2d30cb535de10182cf051135ce2a6854f189535be08685389ad3152c29c4d67837a07c26b1c5351ac3199c1914d5f8a9a153c558408d8c0e02326accfb91cf9355602d93029aa713748a84d51837243d23b3c2c1247d1c6e33987668dbf016c36f447f8e3611fa6a5c62d26a535260da93749a8b181c92740e38596038a13bc2bd04ed350e06d91a29a8313348d24d3d80ba45720d0c1c9034134e630292d29a6f03849864d29838648a219dc1c906750e46168839098bf0b3c86c490b895e12b428f84070a8d23fe2f586b291ef136425648ef80e601d493848e78b76189a436c4e71e55218e0918546907f07bc2d9417382e60a9a3f7c31106b11efe1c086a48f631a1c3c9c3810d3d1e163438f5e8daf1b5c000800d08ad1d9e1cd83a1220d1d7e33986008eaf0364359473f81e60572385c0e101391bfe14691948dc7139416986448d67494435946d183f24dba366c04d025d1ade83590750c3e406a358c4251ddd190e5318c991a32190621292dc86630cc473b8f488aef184c30686171a29131606f82a905f9127e317862d18c50fd66618425192d0fae30286130c22319a1c9cc6118be316a140c03705010cee0808576855b24744928425123d0aae528842514610a9e28f857c854b19dc8da82a38b8a00ca14fc3dd073a0f6a14ec20322050a0606891f68477071c1a392e08343138c9d3416583960f6a088c1fb04a903b632080cb0c8502a631786aa812701cc07881b1227d023633e8694811722842a788c080ab0c04334403f8bd64e0a01cc05f0116023401c803f08f211ec79c403f80be35cc23b8d7680730234045805f007211d46a44039853a04440a8805f011a022c151846f018a030c059806100aa008c01c8d631abe02a46b6850f055a12d42608d251ae200fc0c784cd0806024c36686f10e7e12742b488e71aba03b40d4870b02ca0aec1c182891ac900e623d805f02a21ec478d846f00be0ab406280b30a1e12d423d803901ae1b8c72c4111811a022c151811108f616ac2d8805f034208ec0d78f3a8477017c78d41a188f616c402f8f1b08f611d402f81a11e5e017c1568e588343035c01c859f031e3512088c5ab0b62017c046808b0546357c6ba84c5034223dc0888d248343134c02f80b3002e0ab498681a11ada12d42618d5d07fe35c407681890ad6127489d81668223017c04685b10b5635d42628d5f0b3e0a8c01f80d3031e35dc088828b24410446046805f00c2358c04585e909a60a7406180b3022235840fa93a5224e359c16183f505fa19646bc4111811a017c0308d630116134c14e825d0676359a054c0c300be008c03a807100e635946928d5d054e0e5c140408f8e1a0902046c08b05460a7414f808f015204442378151054a009400b844d0ab2157c11d801708de009422584b5089a14ac0758061007e02346a88d94811b020400b846f004a112c25a80c5018202cc1c98da30a2a133420182ab07d63664980808d0372166c6d343eb80c6018432c8da90bfe242a155c2b50586366432c8daa854b0a94237841902a2152c03180610eae12d421f83eb0556196427f85ff093e0e4c6d485e90b5223ba24fc06100c617fc25a803f00e203ac02a8d951b96373c3588dd10356063c0698093080617943c986d10d9a0ebc1d683a30d6e1cfc3aa87bf0fde20fc182849f058a4c421f5c03f0a9603ac03083eb1b2a372c06986fe87d7020423783931b32368c98082b5099a100c04681b91b4e16ac9d1408d80aa0e4c01f808100e203ac010914d10da) (q (ReplayFast.packedGroup 6 0x3bbc23e84fb1879286e33d869509f638ac6568615186924de9428765196907fe0ec83e881d7086427f893701d607fc50d83a3091e4e6c4d48fcf12a6269c60cc2ab0e11286e10c83a309f607fc4d692850aa225062a78980926f03ac0ff82190746250c2478fcf126e25020ffc21909fe07fa4fcc24b06ad249e1fd869e8fcf1a2c1ae41ff81d60e74247892703fe04343f389f91832306c7e78c1723e64d3c2a592c493f30864075839d09f6249c0ff810d0fce123c4fc839d091e04349cd8b19060230241928fcf041e4eec60349f998522f9c2a685351f9e199c61382ab06491f9e0ff810d0432249c07587e713f24ca49cd8b5893f3123c6868fcf1a1624de2de84c10bb11f9e08683a1043213ec2479329130e1f9c49b854b0a9a1a7433786891ffa2cd23f3cd7303b21f9a4c3ca47273627ba49bc1d9021a1f9e0c88a1b0a6907fe1ce8a930432249c03f8f7701d613ec253848f126e2bbc57587e71f9e2ba49dd91f30d0e4d3c2a58419088614cc019851903fd24de6ca8764924f249c086821909f6384494189318aa23102493c07f04323ddc07584fb094e3b6c3f38aab0aa24d443078ae9277608c494b49258b7a24763458f9281d724dc48e8219074203ac49389250746249c4988987042e0e7427d8f451ddd261e1ce891892630e74498492787460e744bb40eb926e247410c83a101d6249c492c3a3128624a44e78217124a108c27d8986924f0e8c4e240eb926e247410c83a101d60e8c24786338c66249c10b87091dde108c27d898b27362532493c92d225218c43d889268c67251c89486310f622502075c3a3127e27243c7939b12b20c0434183bb268a3ab419f832307c618d431980eb0f0124de48e821909fe0e8c942854f1345247610c83a1126e24747af8f87021a3dd480d932913f13e1e7c38ffb2037085c6d54ffba736298a7c3d39b1a313d7e70884ff19ad24761d08219126e04342478f5f1ff63e1c3d2810d200a13ec99489eb1f9e108c4fb891d0a713e1e7fd810d091e4ca45bf8fcf1f0e2de27fdc10d091e3fec1ce901b0f4a4e6c508501b862204347fe939b200b13ec51084230a72153427f8a569ff73fec1ce939b18453fee188848f1ff63ff6086832706461994313826b05220a3493a83e302be0ecc1cd4ffba73629727fbc4ff1fed3d7e10c8937021a289410c893709fe3d7a7fbc10d2506153c9948b6e9ebf3844669493795ae123c49b8f5f073a2a4a7e6d0c914ed3d7e7af912909fe263a7c6c6750735263e314865b05b60fa41f181d9131d3d7e1ef8a75077613fc7e64c8d85f2476a4c7c3bb14e524de2478937191a3d7c894839d15662a84345898e9ebf0e7427d8a8f191f18549ad4c8d873a2a624cdc36b0fdd24de2478937133644a4559868b09f613fc4c78c8595622bbc0ec854d0b512ace318939b15f9266e7e884ff15a124de2478fcf15e21a2c49b8af7131f0dc434f49378d1e13fc57b8edb15cd0ab610b922e84330e8c10c82ad126e263c7ef8996931f123c4cd8fcf13323d2489486290bfe08e4953824f12de263c4a842ad874208641568a3718ea022424784ba855b3f7c10c83a10559272e024809e855b123c7a482ac93230afc89442ad855a3f3c4c88fad18e231cc10b9129064218a418085ff049e2cea4c8cfcf146628d489486290bfe26449538a06932308e412789ed131f0c0488042ad93b23eb455942198746086415689a8924b174c33185b70a66272c48ec54b23e50ab67ef82ac922b3f3c4e642ad87420e8c10c8915091e2494156839d1e92123c48e89e312ee27247e784d9138612b43438413082a3d2c2fd8959126b18a4756491d9e92123c4c9898f09b244a47e784ad0c52264420a8e56855b123c48e82ad097124961d18935124930b610b8708926b24d44f189a4926b263c10b87a5250a14c47774925874624747af8924922b24547ef848f128624d449f89e3884a498c25e82910d6108667ef83a10432278c514c48f145129662099372945304345218a29011212f42128cde94531e9464749e3891e3f7c4f142199fbe0862513cfcf14bd0aae10793ba843308641d082aa943714640af857c85570aac50d810d091e3eb42478fcf0f4a324c7c38c8c943704342478a1b1ebe29747e78f8714b1286e7a4848f144e28b48948fcf0c5228a472b841511ed0aae155848f0cf63eb40868a1b0d2e0c9c2a882170a0a30b250dc10d1c220c9c10b8c84855719ec08682ab1f1a1a5c19185510cce14dc282842514353e365138a2587ae0c9c19185cd1f190aae1558e1114490aae0868e1106460aac7c6421984323f7e73d88f69f9f16ec31886209f9b2a648848ae69f17096c32d42198742086215fc629254d08662478fcf07063f347c5842522520afc25e86b10112021c0fb821925d53e2e7e6848f1e9201fc7c591290c5217fc32d84d901ce12b48e2841302f215f27e8c54f0ec93f362478fcc9f9f498c7e6cab71f5a277a7d8c68b0fdd3eb604484ba9f57085c3584d8d8a3214da579cd8d05052aee044829893c7278c5798abb1f5310947d3c08909793e964f18abb0112064a7d1c04901313e7e1808f789f3b07649a24f9b8cfa1a5a7cbd32916ed3e4e12786009f2318c454d4f8f821a35827c6c6670a6d3e2e55b8ab91f1318c48944f87a3e63e162a58d629eff10542e34f79841e) (ReplayFast.packedGroup 6 0x2245074251991226f47a28a54840f03ac28f8191073a05cc77384c11e66152c103934f144e3d743b28c29183e37345f1420781d6147c2608547032215f4773888500fe12940bc8503019a3ccc2538f77024e053c0a18033062e0e84128868d248a081c752c2ed04bd094612883d106ad289e9428d0c832306440758a271451395e2c38cca9453136425984131dd1289e075851f0322289c77488f6944f03ac77f8191832228a40c88a271ff5245610b8914944f395c56d8a2701d606447524c3596da0eec6094a498d16171433b4a2781d6395c0c88a4907423c7451384c10a82151c0828c351f2e152c2c385a2986b4ca45b64a27891e44a431490fb186a106477782171d3a289a61ac311073a15042a5848f09b212cc9748f05186a1d944d64fa98b0e336a524ce57032229246714f4b8b821762752c4d9046a12cc20988629caf064472b8ffa914f048c4534e5781d63ec49424993898215042a3854b020a264a0c8c39d032124561928e570ba518ce0829328832306447ef80eb0c66064421f934f02e6123c7a58ea512293d2e21f934f1e0b3f3c6134ea5887e147c2a384ff020a15f40af848f1b324d3c61a4c598b8208842ed4633832203ac319843f0a3e4a7c2a04993a7821a5a319cfdf032116962e082230bb5064607581730742147c2be8f050322123c75285a51dce18cc496898b042e3d2c89486090c5227343848961049e43c42ff4633981a147c2be84ff02be18cc52b82170a3e3ea22d2cea501d605cc1d0851f0afa3c140c885a5132624b410b8eef083210842a0855d13151696075851f1d4a0e84782848f0b4a2fc45088089097a106421085410aba2f9a2d2c0eb0a3e15f47af8ea507423c1424785a514ae322c04484bd083210842a0855d18b1169628f857d02be1692752cf0519c506460af848f13ce40ac27f894715ee2a845778ea503b206440c981050522151c20c8eeea057251c550815f1ebe2afc57790058112499a7fbc36f19e13ea67778e57064d3c160758f051f513f4612485c504193ec62a58f329e0b147c942854b1e093ea6075929f0a3e15047c4c40711ed3d7e26c84ad0062009400f85591e0d3d1604484bd032a395e20c81050a8d389e55b808913bd16960ec8d99020a150c2a585a519c644a435383e4986b3f3c6854ac98aba150a562d3292192292e082854b0a8526c628f8051132301342a3463383b2366408289910a8503ae0758a490c66292c56480eb197226c41d08a37042e13642598413082a3ea47a24ab385b645f2525c0eb14960e7456283a11566389c31987b10746123c27f8f5f1f9e2fe461a8998958b18cc71380eb158a43ec24784d9096610547c48f351cad3e263198ac5158e123c7c44fa986221a2433b4f918cde1802713c0eb149226c24d9ce7b096126c631980eb13623fec4d98ca895bb0c441cd49b389f60f5c30a8c32936318cc650498f8a363342319c0eb145203ac319898f091e0e8c4d8445188a20c824d8c9bd1c4e26ca319cadd131e03ac1d08a4b14521a3c2478ffb074618cc4dc8e2713613d2e4968c8f13912b7656e80eb14513c2e028844c95bb03ac5258adc99fb18c434086a899f3107c67bc54d274133c61278fb095bb0e844c780eb091e2b746788cf71c4e0e8c4e04cf78a3619ec67c85b9144a33dc9424cf99d924a12678d0fb091e33c45278f4b042e44a4314863119fa1c242ff824f16d933c633d8cf10b722894942852d19ef19a4298831f1ddd33c676d8cf095bb2b7471383a312792b7656e8edb15c9321610b90c4931f03ac4c78a4b9cf612cc27884b09453136427f84ae931f263c07583a115ae04342478a2909fe32143d28a4b1c4e2952642ccf91c4e3412524ce7b1e29263e55980eb1e16321455983a1131e03ac27f810d091e33dc89486290c621e9487d848f200a136425984151cae294c7138a4899ef43ec2478f4b09b212cc20a8fcf19ee18a46f5862099ef395c67b8e271a053d2e6848e2719f5323e10b8ecc990b03ac4c7810d15662894785848f09b213fc7fb84b308263f3c7a58e111a052ace0758ffa931f03ac6478ffb073a43ec2478f0b15a644a431484d909fe13ec2598415131e395c6428a92931f2acc4c78f90991f0e740758fa91ff6323c7e884fb151d3f467e884fb09fe2aaa7fec66f0ce617ea7fdc4d9095d3ea60758fa915a63c2e73d8f0a9f5312c473d8ad29f273ea45314f878cce0c9249bc56525a108662a78ae881d703ac10c83a3132908660758219126e0e847bb84fb094e01fc4398f750982176433886730cd608c49224d9587d2365414d4f758bc2176c22192869e230ecc8884a1b8cf63c4249bc21909fe03ac10c83a1091e24dc1ce8a1b15222fec5fb8a0717ea085c76691290c523bbc27d865b17ae0b6c23e829b0b5236560c783269437286c61a854b23e636547afcf5f1f9e32dc10b8ecd1dde13ec23e8c369ebf28cc7c48a349b2b28dc65c82170e124e6c5a84c35986a365410b87090eca4e6c5a54d958eca32b261ac7651461286e5648ac5158607648948631158e47cc4c8c54b0b5124de1d0821901d624dc50d848f1322365461a8ca49e8b1c245a84c359942085c766861509f630d26cac39d17fd30d61ce8bd6932328cc51b8991140d286e1d0821901d624dc1ce8a90926f2b046528937145e286c65e82171d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d368058f4d1f653ed682390590d4e41726accd59201a3a241498fb4a4b301fc92c53d7a5324f567ef857a87170edc1c5530182e24c029e9c2c705094f4673d84aca27702d489d53cda7264d269bd865aa33f4f345da503180a21762801c01b023e4d227bec1fd050d3cde8458f3720063df48cf9030852b09c414a53b184e249c292cc40700652ffe5ff8b9f0aa22eb25ffc54f27612f265e4858724b21ab43308681262234725e4ca2d149e2ffc51d4aff95fe279a577caef22de2f229e7c32122de0c0458953bd9f523342928cae51c5745bc5e14cf99c56154c9de4bff99f228825f3c0b524a10d7e5f88c1317ce0d7c5ff53cda49e4dd429953cb89fe4ada9e4c2d90c954a6e341929aa78f09c414c4b25964a28429e2d04d20da1a9c83853c38a4e05c49e090b50b014f062bd857d095a05c4100524fa49e33429dfc16f0af94ef65948b2f0a9e2ce29c9d3930cb54ede5da916f15994ed6345938b0ced4e0e9a99382a7670edc5814b25964a2e647378c28a763154c5cd53ad97fe0edc5da53a986ba03f433b4aff951a09c457f53a79432153c50953a3861a0c3c019538b86264e2a981c06101864c0a8dec04b23794e660e6815aa72f164c28f8f6ea727137c287538b862a00ca80cc4dd0a1d3db680c8fe31e4a3db48cf904e9edf164c2c0816f0be53ca67b7901d1fce414c8cf8f28a7131aa4357868117a20edc6134def80b637ba9c1cb9907822c92717c35d27060d6264fce2f193d2c8e1ac8b2306b94e0e1688b2383960f620f0cb230c622c820b6c16d022a07840d253778d564ddc3545381a18e00cc08d8542a6f32afc5778acd15ca33e4558530da61a306a9bad37517694dde75683b71616161c58453759752107c5d353739bfa0a0474d536f8cea0d62583c3b7160d2dde5bb8b54a6d3153c582503fa07e2f9c5ff854d183540fe81f85510a9e2f7281ac68117093e66826903507c23e6236bc05d0dad4d965c783c1162d4d4e1dd83b7162549665da8bc317522f2467c8ba69d3f19ec92c41e783ce3a7a9a8c1c107b14d260c281a4a61b2fc46098bff19f22f9a983c3b71b8d4c0e02f80c107b20d5a980c5270af94bbe024809aa5d332742a88c3ea5cf181c3088afaa5c319b42a052db8b021672969c68119d14b1605b80b507b54a5e3369276a51f101423452878c12347a940c51b199d499e16583da98631094618525f94ca085c58052598d062d8a928c0b90b3930c62118c30a49f146c65446538c0a18ac32944ef8a0213bc066523f847204c41a0523d8b76188a918cec9194148be0828542a453106425c4a8f8c2a2a3a911c54b21913cd624c8f34a3ef47dc94252218ce214846ca42a38b860a8a90dc2170ba142be2e290aea40f10bc2a351f78a96085c1938eef23eb04148eb51eb8a9e28ba8f2c36f04c9476e10b915d864e0c84082866522ba151a8ebc4190a91473e10f822d006546ee345824f0b86117c30051b7891e15ba8d2c33d07c608e49c951a38a9e43149d085cd0d31194e7668653051a4532398c6290c45163605787310b1946762c286aca30f4b6c31149e38932278a8b6c3790d4545a61c086a2a2bb10642e9515387762dea8a8c587180145362dc86229d6f10d478e44ed89da3ada38cc0630e31452e208846ca29310642ec5037a06e160289dc0c90a1d44c60648512911300e444451198cf6432c34b44af89c612ba88ac22f0bb9441e33c86a8a20710f42ec50fd8c5a3ab287ac6811889438e31590d985c2194a85dc2df05ba02ba85bc2e10c5a195285ac4e3095942c68648a78a15f092430050ad86f60572855c62d0ca1429600e80310891427e34b865f0a6542762de92e6a13724c494250998462178284bc553195d2dde5bb854d16714156180867f067940fe81f8bf4a08b331c9898cc29abf357c5588aef0a9a2b326afd0451abe154c552504595561544561503f8aa62f5a715cb4b0aa22cba6b9c0b1017e1452498c9311ae638ac6544931993e24c466d503d88ca17fa81dd0c9101940de271859aa05b18042fd824d0c8d40ae2c38ace9ff7185c5564fb1862e0c640194f159e2a13227d2c4c901c214527cbc2c705053d7e11885dc9ebb18b434186a89a9712646a54f4584b21a7a78ec1230aba1522782c68b049e16f42fe4bef8a32199c5f74eff89323f3a4cdc3c713353ba62e085bd27013b9e24c84b89b2b18042fe8c8989d211925f7d3250a8d2f8e1d9865c95d710fc9a7465d8c5a188432e86aa953b0b846ca4a558ce217f20ffc2e103fd28a61708654944f083c507c5bd0bb9271621f84390a19264e14983269287085c2e94929880e12c2442c8850c22185c62e48859a2e18546344207808e025a0b9c43f0bb103ae0b980eb1ff506462c386ac81d7064456b819101d605cc5148ced1e3a264a0b9c0eb02e6147c2be84ff1ebd05ce075820702e609462af92d082e703ac10383a10a3e283c2be815f02e606442478fdf04a22a744a18aeb03b23e92128c51f0afa057c1288885138a24a410b870927362572507c20701d6157c7994885944e147c60f8885141e085c19286650ba6157c9474a279b322216082855f2561081e1ce83a101d606440b9851f0afa057c103848f04a2221464c89cf185240145314885891e03ac0c8851f02e615f40af820704a24a142a592b1020a26a46cc819517de) (ReplayFast.packedGroup 6 0x2fc1ec864b0b32159c498880f06de4f12407c80f0f6620d473788cc8baf24c40a186fb0bae10c47ba866b0ce60e8c1d484c709e2140c0b680cd164a0dbc1258f3782760d7267cc10302762c962c9856707aa4a1459246fb8746176c37d820f19f2083c9428d5f22de2ffa592d3bd164a4d4c84546fb82863db462c84310066176c1d1828707521bec2938171191313042c046fb81d212d40c384c10ace24c42c98f951e6e405c83690691ed6133c0da856b02ce1bec3a3849d0942100c30f9061191241c279bc5931262159c08a818706de09641ea84c71e6e06927cac11501f206740aa4f6f8cda19bc0814f6d888642620a1c3af02853d2e2de8f0d8d16093c6ca4ee98b7e10cc2ec41478bc2176c2df844882870e8c0a1835f1e96051a67cc7fb22de213a0a3cee92776083c0a1934f086616f41af814718b23c347b6938100c2018c9b98cf89edb02c49c94f0d82863ba49a7843306be316429d8f6d0c7a4f44786939727813c361d18ee91eda18f4314934f028614fc29d854b028e0ea421985bd06be31649c98f0d256e46c40588033034a03fc33b909d0cf21a5c9bb8c0c9edb051c32d4ee99dd2050c1af83a31e974f2c9864ee9828e4f321afc4452131051e0a1835f269e4eec2de843304ae051c94b8d94828f0d7c17c934f262a050c1d1930d06be4d3c0a1853f0a764eec12e82570442083c17c9315088a10cc2de83a327a60bdc0c38d950cde1a2c1ea8cf91ede06740a38103040200cc2d68f3d267a3db2301cee106ad0d7e17c83a305ee0bb41af8ee9262a050c98686029e530f641ac4ee98bc2176412b825d27b5180e1af83a327a60be40a1850f088a10cc17682f7017e0314064938b07b2180c219844504020dbc09d8dfd86ae095c2ed8b238ce619ac1ad46038b820884123820c86bf0e8c17c814306be08c404d930d0c0526ce432860f10a1180e0a188a7028610cc1af820f19f2097411082310246180c2a5938126360562301c143086611a417c835f0462026c12e825707464f4c301851f0a7626cc6fe460385f2050c17b835f0462088412e84330bae1a3480c825707460f549e981870cee4f0418d80ff01f64f747b6435f85f2050c1d185e10bb64c5433881230a86152c98682f70bb6170433882f90bc2050c2228433074640649e09285277a4b4c60693530d5905be0a8826482870e8c94c816f1e9642649a785e10bb219cc33585bf02860d7c301865b09ee192c9e491808c0705bc9a7814327990d7e1d4866b0ce6083c1af865b09ee4f2c32580bd018649149e181eb022a180c0d2854b01f20552301cfbf250a4dd48b78ada828705bc2f0825d04ae0bb417b85d90cd619cc1d18b2302de426417c809b0bc2097412b82ed05ee17642df820f07463d2c143934f2532061c1ea835f03d64ad408a819f1dd208049e8864b0286152c0ad85b300be4c6c0e691e0828737f40a185ab1e523db47da86a71f2a3a546fa904b1eca12dc301435fa7be0d7a95ac1eb1edf0694971815286bf33e41af93c3278208040198aef8176166a1afd3cf0cf62bba0b7cf6f06be13dc32d816f1fc2192c125836f04cd46f633d92d2a20f17d433b416f9ede0d7c8de865b0c520e8c87f929903d605bc2a585b30b0a4ad40278449006216fc18d91070ced4ad60f585b321fe06940e4919e82df3dbc1af83a303d6196c87f929902de013c22480310b7e0c6c33b868d0cf218a42fa86a9256a16142d952b5829e099a0b7cf6f06be46f41d181eb0a1613dc32d930321fe10640d2816f018e06149eb85ab233f05040aa416f83d6192c0b793bb041e3efa1afcf6f07460be41af919f262a152c95a5303802e009422452b585da0be417b90ff06de4c0c9db844900564ad20b7c1a500f605bc0d2519f87463dbc17b82f9262a0d7c17690ff08320dbc98193b7089200ac2df8e7b0bb6083c9bc919f1f7d4de60f59378a76f07ac00c804f26f3054c0d2813d02de06121afd0ff07464a641af82310bae088412b8449063610149f18676a56b07ac0ad85b3039a49921afc2f9262a0bb417b82db1ede0e8c2ed86730cd648e400c8017009e07ac0d292e302aa05bc2a5928527c20d7a0b7c16f09ee03327dfd285276e493c2994f6f9ede3f847df93cca0df092c325500386de09a27dfcf6f07460be498a93d31f7d3f869dd85bd049e4dcc118920c9f7f3efc11885d704ae097422492b5080a159c4988dfc9d37073c1ec4dfda0de418480b8e9b1bfa41a47f084cd08f617a406882bb0d653efe0c38fbe9edf4a641d1900327ca083c2eb92b512623dbc9eb9378a7cb4eec9e65003a1fe0e8c80182310442095c224831b080a46d49f1c68d0cb217fa9e7c69715dd400e1d182f9262a0bdc17690ff25324eec2ed86730cd6170491c825504ca24c49e993cf20054f869a983e2a79f40642bd84d90a1d400e1ea8187203244ec0c2900302a23cde0a28f36a6e71a2c3004fbf8ace0dbc4988e9b26e6405c1488fbea6f34a149e79378a7bf357c3848b769e6f3cdc9eed285277933e63ec80390e1220025bbccf916ed4f6e339866b16454f6631f8288a45b02dc916530d824607ac2ac85b3034a0cec2a1487ba62233b2439c8730072153c43d525184e24ab28cfc04f033e11242048580a0172fcc2a88bd89f770a341f14bc98d4e3eea577d30d233e494457783b71791)) (q (ReplayFast.packedGroup 6 0x208e03f807b070e35fc6c58d5d099a100c19c881b1046184c85c540d80fa01ec6c08ddf23a734f48e98d489ba71f144878271109136b66978dad0526374a6fccdf90f622362a05c3871c0937e66fc88d907021a7c05f80bd00521a243258255281338942f38dc89bf324341c08df89cef02fc05e91f30c95387603e8dd900fe3874712861f122239dc4824f2d849e0bcc7964d4f887e353c9495407805e14949c7c581271e15ea119c445046550162e082232525500e183810706455006a008acca5cf4b9c578860b15e950062128abea7ff199419053fd8986038426c8510a3ab475403553fb891a3c5e07084c71e2d4fe616c865aa34b0c0434183bb0e12083c8d253f783d242b29fac20f22dd4fce4df854f13394fc6176824b04cd4fbe31f8cf8a7db18fc32d53318d064cc2793cfe51e4e0ce482845758c524532209c4130aea12ca905c01d24154fae11585daa7d310fc2a04af9860a0c8a544c9e1151209c457c42e585ca469a787c51f062205ec78753e78b0e4eaa9f0c04f0a813cfe31686229cbb4f8479f8e5ca7cb03d407b857ca7c701f41698cf8a7c3063c72e53dfa09217a47ed536f8582090a8b0c66d26dd42e62f482c122c12e5e5cb83c1164123fe26a88fea153034403350a785a60a22235c4db08d540061b48ff5849e09827a1c57d0955386670c8c0a9db30da41fe4ec79ce23ffc85385eb217139c67388ff50bca4002738c5e90bce42a2730ce61031a06247384e619cc2063c7a14e6d9cda392a761ce4f1d8e062c76c4e6d9daa062c7614e5d9cda062472e4f3f831a3cfa9eec9030f9a085c3fd4db19116220c6d8888ea7b70b6432353cf8e061c9a8d4c02b08953e262608f8885cb46a417253cd890a483a9e5c67f16554f1605a80c90a214f062ac815d0b6605542a1836b276f07349b5539782fa4e1600d9384a71f07240be5385805e112a9bcc031005e0c6c8da4d9981e23662150d167054208329bbcd03196e153c68a537589c2103423652bd8bce4e1438a87530c314a5e9308459001b0034946c013224d4a0e20390b48dbf016402d8340811f1b7c047523586d20d641ae8267079a0bd491a526b80a208da91bc379045e48dc2ed52458cde1a7a205c37708150d9e1b392ce881708bc62c90e10bb60cd4205804f022e00ca90cc6710afa160420a90b4a2ab431c2a0513d83c60f3c1fe4fc392ea0e9c4919155227a26fc7e189c107ae3a5c30889bb277626e27e1c78506fa1a7c4dd866b074a176c49e89b9042e18147e1513da2aa3cbc4dc83a7124644f410b83a512793cbe17b93bb0cb6137c32582d71e5d4556107913d873a0e944b3916f1279448e1b581e907f9439e0289258a17b130c95e50b38bd6179c8324757856a1d5a840c1bd00f603948aa46cf837a05f2048c403099a017403b81b10dba1b543a3915f0d9e12748c6816101211aee20080450d753fb60e0913c9fc7015c8914f25890a48626ccc1b1026923160dc8132917708dc1314831841e0992045c08b253e235404580c58aca4ad2045c05f018a0564377808b25091e2639c90f30269022e37788c1018a017c04592b1117605540e985a6818b0314460810510ee2284993916911a90d8694188d4818b0314060859b10ee01843c488bb217a23541b0880d222620c47928fe290630d841bd874c86c3018402f88c522260ecc1b0831110620edc1b58858918b018c03090631fc649141eb86010bd223223c4c51f018a03042cd857d02be230408288770fc21e246cc8859118a0c8a3c4c51f23061e224cdd329101923160308301060620344cd883090ef231485e88bb0cda42cc43b857d02be4a34344880d22ee20c243bd29721ce231443b854b00be0e040ad48c5a52e3fb4873887711aa152c02f87e102aa2314082932911921a2c4064fed90ee2354336854b24ee022a43bd29724d6216406180c100c6018446a86890d0e0f6c40688c9077600e443b856521023fb42f4908c8f131e249468830a6a7083c131530386de0d5a3a6c74d10b14a5e98187e1252e152c46288c90d162034180932500be0dec0ac5303a50a4a5a969c1231591231601c887700c6152c045848d007221dc21c808d11894ade2ae92b09e4b017c19c8f24a52f235485e90b3117619b494b857c917723042c388baa56b00e443b5297818200841ce83a902f949561bd815aa48b018402f86730cd60d728c0c309076a0cf287bc68b2721434621c934e812b025426450a18d124342838c41121ed124603b8490a0d306b492a506189fe12b24c9c99307d13efe1f18fb5851e3a527cac22b27753d7e2ec8c5908793b3e027844899f303948b94c578ab2150a41fc559107d2c962de8ece914f0c54189868b271e16f48dd843d1ebe4e2a446cc571872154c65848738b0e0bea0cdc0c70192191a0a1c3ad075e050c27f819a901f0edc35545d780f201fc264459980f601fc2c0420188fe42820cdc143033610fc453419b8336223443992848337050c7b68c590b32176433886730b7e066c2eb803304021bee05d859b2671066e2cc85d90b7e19cc33883a318b2050c1d48f6d1e2a01e40198115126233e408a85d90b7e3c5407c819b0ace05522ccc1431eda316421886fb0ce219cc2cc85d724b200cc03d85808baf045498081710206160409c84a50b35166637d85bd07460ea42eb80bb017a) (q (ReplayFast.packedGroup 6 0xdc4014807b04aa09941078275104609de1db827690473dc42f48f5484eb09d43f843718fc64e6c05e80bb00ba0e040b483d9017e01fc03e80290d3e1a1c3a282550c961674132820f04ea020c73883710e123fbc2b5881084eb1c2440f4169817a02ec03e807b259e0f6c922839a80bb0db485c404180ba4e6c02040d59ae610dc2eb4087906e09c4471408382d2179c2f28fd4808301040418d25010e017403e8911121a1f34411886f01aa349c427827106de09d2693c087121a2444041805d017e01f403d8add279218c44938aef05c2244a06ac82310de01040418d250f9a021c4868911017e02f406a8645122618ac1708df281ab01040418d250f9a2444043805d124e213c13880d504b2503a67bc84f10de02f405d807d07b218c41db9028924f02fc03e807b15ba4f2432d48238082020c69287cd1222017403e839d06d2213c1388dd482d305a48174083810e017405f80bd00fa020c1b6839d05ee0bc4488890d109e191448987cd04e218ac6f141698bd23f5a041c823008201749cd8087053e0bcc3e6890d122202fc03f807d00f6095c0418271109e2b749e48e710c6205a4492c5e91c49208e020805d2736021c14f82f30f9a244448685db0bc219c42cc88e9124a227c24c882304e2213c1cf876987461da2492c41909fe10dc21f88f5111e33dc45c482380fe01f46ed476980fa01ec1d8871b95ba0ecc989429fa736243448880bf017a02c4013801900f6191417e891307564fac1d0822b0c1a18ac3fd884f0bc2223c1d78437087248643d0812f117223a408681611d9509d67e985e92029021e02e892500810176020808700ba1c6c1ce829f04e91c6e2de871b27d6165238dc0bd01760f4c13ad3bb04ba34fc413934110dd020e6ec85e91b7d017613a871b1046010405f80bd0c96020c02e8e1c8e37010404390b900fa01ec14f8d6d073619bc339892684eb021c05e80bb074e0bcc1d083d30106356443242739cc639b2078cd27104d021e14f808681ab01e403e80919b5a0244695828d1a61024614782911b5d021e020807f00f201bc03e807b217235743b48827122221bc6b6871b2636213c6ab83b51b0e375c69a8e071bce35ac139827104ea03542668403036203c404880af227e126437b808702cd1c6e03c807d07421c6c3e693bb04b23754699828f1bc935b6020886f104e02f403e802900f6243412a8d6d109e0e7c1cd87fb0ce635c67cf85da9adb355c1da85e91b89357602090b91aba34fc04188649acb01f403d8839073e0e6c94487e89abb010405f80bd1a7e192c041865b1ab1020e05e80bf0c9600a412a80832811356605e80bf0c96242440f89050c5a0eec707405d80ba020c4824d5780fa01ec6ec940b1b11020e2f480829a7f16f434386011e8a4eea69dc07900fa3562693c7090ff5349603c807d26552bbe7ec85e92081208e05e80bb0b2a0f4a14fc0bd01760a7a3afc66f0ebd1c6e2ff807d00f60e6c38d8f908e8f38f42e68e488e8b01fc03d866d0b011d0e31890288a2f0bcc15744b7874a21ba020c4b70082145c3a184b71bf2006401485e50e8a18149cd89130e8e0bdc1b483a704d21e261d282368e8f213c43783b722391d0e25b8041017a02ec03e807b15ba0e7c1ce92330742145c3a18745a736240a3a1c019005208dc25b80bb016201e403d860927361e8441193dd111e35f46958505031607c46c94517a736243225bc0411bf2020c2f488f9103e241425b839f0fe20e8461687c0896f02f405d83dd00b9127605e80bf0c95020e05e80bf0c96020a1b8c387105609de1dd87fc810702f4014825500fe372c03e81691ba21794482405da63602f40148255017e01f4325805d010605a42f4881f078221020b4cdbf0c3e3742041cdd70c3e383a02ec0bd0052095403f8e071ae2372c7388339103d010602080bd01760a7c9cd88d8808337e402e807f00f201bc015801900fa01ec0208371263650445778f130a2e35746928d651aea35c42b584d30806020c6a0849d1af212d425b8e771ada122c2254083857a15ac1c387450e861d1c38f86f70dba35240b48083001e09da28bc37126324c6ca0881b70bc6017403f807900de01f403d85171c5234fc6c78ddf099a0e1c15e87890e6a458c379916525f2034c0c68da70296355a3c4c07f1c52100c266845c8a2f06dc34385e300fe00ac00c807d00f6134c3c48d8b1bb60e1c15e8d2708ba116c1ff846f1c26113479e85172679349e03f807d1bb601e469d84d300ba01bc39a916322be459497580d51b7209746f647898bc601e403d8d3d0e6a1bcc6c087891a4e0e1c0788d489b0334f439c90f300fa01ec6c080f122860f04a0647898bc634f48b184d3036e017405f80bd00de01ec15e878922ca03546c1825b230a17faa08c5e300fe01ec7038d8715de35ac3c48e0a95df1a1c57785ab0d392bbe05f8aee8f1306c407887891a79503e03e8dd486e31a1c1b88d7e8083503c1b7940f0bc637e4413837b10de0eec1bb87fb06023de41bb807d1bae01e46d993dd07420abc179884f2636096c020540fa81e1a2c6bf540f904e4d0485c886ea6830eec6fa50b9873a4d026bfc24f0c0219cc1ac482390de244c05e80b1003200a417e87cd046e4f741708dae808301fc03c807b104634d47038d871ad637146d9840301e20aec0fc8041011d) (ReplayFast.packedGroup 6 0x1e403d81a5008202fc05e806f11fa059c30887ed0f22043c47d416780f201ec0d280bf017a1fd4487810f0f3501be79e807900f6069405f80bd00de1fd4487879b116a043e75d8927021a187c3b1406f9e7a01e403d81a5008202fc05e860b00de19143ca890511621fc475d89270c3e043476e406f8082185c2de806f021e211444380d327d60b141d987c31dd621a2087cf3d0082185c03c807b034a01bc3c589271d76187c0878167092602fc05e807900f6215c08687638c8e3b72249cf3d017e01e403d82c510ea20b408680d327b63b72162c37b017e02c4745815d0ac2144a0b3c7d3073a1f5a087c07900f606942de878b1d76249c30f93eb14521eca069c07f00fa01ec1cd86750b0101be2de80410c2e3cf403c807b034a01fc037807d1a621e643b887630f0e1dfc18193eb1d161db43c18271262249c40d98323021e04240b386f50dee1bc436286fd00d6365c6ed8d2f0926034c05781db058a28a2698c5bd1d7634c41818ebb1e7a4fac69a82711b7a22ca69acf3d1b7a1eba698c7f327d609c43d14d2b8872283a476c7c51ba623b444d48fd808222d430888ae8ed301043b488fd0c1623e23b4c7690081349e3f980410c2a4c8c3ed8cf789f61f72478c27111db01fc03c807d00f602247468e5b09320584422433186623b0a43ec04110fa183c30a88f1164a23b2493c07f00f201ec73a89271e8e063c7324517841e145a577c9271d7602fc05e807900f6187c76e8327041e4eec325492780fe01e403d8e751d8923d621c92c7265d238e21f85d6855704141d1832306060c9c42082ab0f7922ee02087f50c22185c30587ed0fb63a2c3f848618082239430888de907b155495044b7803200a425b48278aaa150a411c04110c2184443547bd808220f430888488ed3181c30889088e87010430a860711051cc602087950c0e1e4237dc0410f8a18443de462b83b23d1a25bc2f3046d010602088d886f302fc37d4277a592175a020c041017e00ac2368041017e00ac0498464844f089c17e40938d0e15948b44083821a393202ec2f30cb50106020939b010612dc02e408380ba0e7c05e80bb07be0f6402e80410756024c9cd87cd121a0e7c42780bf017a01f41db89110c9609c43a14041812601741cf80bd017600a412a816907a60104427882b10820de413b93de808301740b48093008221bc041886482d30e7c99a4041812602f4014825500ba0e7c05d807b07be0f4c0208083104e0c241da882306ee209c34280bd017601741cf83df07a6024c0148255263601fc03d82651e4608bc48185b70ada23a433485190b01020e05e80bb073e0f4c0148255017e01fc03e807b06f20994136822710461a7c3a2859d0c963b1c0418fef0ad6021c3da4041817a02ec02e839f07be0f4c049802904aa0104486881f06f20ed41328169044e1f04138890481270174049829f86f24c62136c27707821ffa0b4c07900fa3a2401b80d100fe01f48118f412041024e02e8093073e0eac413884f219e1f32049c39f109e0d8c12783ab04ce09943e682db041e0a54488405d817e02f402e8169012621bc136862b049e0a7c8e385fe8c57017413687cd012621bc1ce884f121a18ac95389110c521c6e2dd83708c570174486826d0f9a024c437839d109e244c488861d8b7618ac1b8c2710c4509b602e8093074e21ba049c05d0ff601e403e809304da0e8417988e3109d09b60b48019005209b4345824f271a08dc8f2426d80ba1f34049816900fa243438d826d06e2244430e884f04e21964041471b80ba0064014890327ba08dc488805d0f9a05a403e861d109e09c47db85e52299187603e807b0e350dc602e890d0f9a0f7c0b485c9122209b416d825b06e209c43b4884e86e3024c326804100fa0a5c13a847b202909d601b861d21521d4c365426d80ba243448885bb01260f7c0b48927109e09c43988cf681270f7c0b4804100ba015c05f80bd016201fc03c807d00f6244c13a87cd05fa0b8414f890d122219143159043208240447b18e9315de1334201827104da09bc06880370126213c78f835115b90a7e00c80290d16093c9c688ba84eb0174489816907be0a7c4818605121a093c345875f04ea0ecc8bf427580ba0e8413a884e853f08ac69293bb053d09d63fd807900fa0f8c8b782db041e0aba0b4c27500ba42e4437816912261fec413807900fa0dc41dd83e305c21f347cf82ae86e302f405883a105f909d602e90b910de05a44898827017a02ec42783d3076a09d488883b50ff601ec47a83711ec123d603c807d05c2238c3e642758082017485c886f104e213c1da80bd01760f4c0b489130ff61e8413a88f505c20ebc3e648f580f201f480687091d1e3ee4140427590de0ed4888416980ba42e4437827502d2213c41382f30f9a4cfc84943718ff605844748f3d1bee22e20b4c05d04ea0bcc85c886f017a02ec1d187a106e20f6c3e6807f00f201f403d839b0cea1664474891102d213fc44f808909323a9a1b8c3bb104d09d602e90b910de209c1dd805d21720dc41d08827017a02ec1ed827486e31fec413886f017a02ec03c807d109e0f4c1b888e3a7ea0aba1b8c3b504eb1fec3e68f9f1a7505a647a83a322121e8202ec38127360dc402e80bd017601ec0b483db04ea20ac3ff83c11ec909d698c805d017a02ec9cd83db02d2)))) (q (q (ReplayFast.packedGroup 6 0x193c80742ab817e02f42ca86471e09084e02082ab121e226410986171d16221a155c06f0ad201e401582ab1136106c44584371e29106e04388b500de0104307855112124e842de91488557034c02086170c16106c15587830efa0e744168e8b10811df602086170c161df4107806f070609c42ca829505b6193c31185b50cca1764988838f086e0ecc0b091230efd1e0e155804101a6106c305889706f61e0c107839d0b2a20bc127917105291e0e020837b0c16225c1328779849e42e2155c0410c2e034c20d860b017a02c417e877905c221fc155477d8bc24eec21b888288370104305861708361f023bcc85310ca3a2c42842ab91220104037877d07d2074c3058617010e01e403d8779055606923bcc0bf017a01fc013801900fa04bc3bc864511621e540868ee28ef316f43bc8e8b0bb221d420c8e668efb22ec3ee47798efe3a2c3c1441b94463a2c3d642c58f821e543f8884104ef05849d840d380820b1411593bb0bc2106421b821301a6226c305889684270104487860b1209034e773806e810f084c13b808711c601bc06988530f5621a4428849908723c747d6877c81a709dc47180bf01620dec06983a9110e01bc471887109321eb420d877e84ef021c471806f0082185c13b886b06f61de41d4879a8ef3243c44d84990f8a106e03f807901123a62043c8e3017e02c4109808708de1442109c8e3017e02c416280d391ea144a043c0d3024604141ef808711c601bc05e80b100fe01e403e82fd04261fd444d890f0f8a1e6c24c80891d223a34146832684270104037860b04261e8c3d687c1064e10e4513421391c60b8406a807d00f60c8c19391831dd60bfc10783b3073620b4695884081ab01fc03c87f30fba1dc424c80891d21034e03c807b021e0b1406980d5034a074c109841b1115084e109804081ab043c162804101aa1e6c30b877e858b010413b888b0c163e5444142778082183c30b8f9512110356037810f0082238c06980d50427185c46840d591160b8406a410f8aba4a8206ac871110e0fa424c81d3124d034e4718041017e02c43e28617021e1eb2043c0bd01622292037c0d51e7a1f8c037839f01aa3cf409480410426224c13b87b506ee034c46f86150c0e21e4470855d268e021c98d83ad049e1e3499b826681a70354037822f01a509de1d5806e81ab01bc1d5806f073e010442b80d50f521eaa06ac85700de035416283ad04ee0b6c3bc885d11221e2c044839f00820ddc05e80bb00fe01ec14b883707b215fc2c0917d0b0a19b433a881122264eac1ac83b7049e3a1c41e85050e8520de14d820f052e0e7c05d80b100fe01ec0f88837252a04142c081970f2214640ec8535115920de05e80bb00f201ec1e9881107c60fa472e83b503b23592408c82104e21ff23bcc06f01aa0e7c1d6827705b6224c3c68089010e0a5a13bc85700de0e7c020807f00f621743d488110f1a09dc3bc47a980fe01ec3da82770f51204642b80d500de0e7c02080bd017601fc03d881107b215fc2c28861011220dc88993ab076e4df425d483780f201f47448e8507c220da430d31f105d20de03c807d1a5239a2408c0d511260224037839f106e01e403e808721260a64408820f06ca3d323b1c089278d0b160378041058a2184472860b0ec50b1605e80b1058a22961d583a505fa21fe1bb92a2908b0ed4988483d873e2c9442042c5874a0e7c3de82c510451f962c285a2858b010403f807b04ef4c842bf40d580fe01ec42282c50fc6160428c80d504ee23f206ac83d01a91f8e0378861045e1f92162c4b70fc60b1446f4857874a01ba422c041108a215c3c8883d80f601fc2bf85851079215e42280411152218447285510c1621e474588e0908b010425b84ff11b51f8e25b806f008213ec43c860f0ec72c94470406f804e006403781050ec604bc1d187e2907b01ec03f85810ce219b4020868f017e02f401584f908ca191c2fd8db10c1e185c48447e38fc6460c41a480b8a0a1e423a1c0410e8621fc30788f88fcb010443088e52776182c470476380de04140208f3d0fca1d8c46f860711c20c8c18083271022083c3ccc36f049e09923b1cf3d00de04143f28dc101a73cf402093bb0bc2238421c80d280df01bc45f80411e7a1d8c3c881d30b52230a3c8c8a50a9e230a3b1c07f00f616bc2bf44b789fe0de2162c0410c2a13ec43c42138082238c27d88df0c2a21e20b3c0891c3d043e41e851280df01bc45f40d38c1e21e2037c07900f60694020806f021e084c3b887f31d76249c30f867b02ce1f5c1d387a304e21f4c73c80d2842701e403d81a504260b143c5449385e63492162c04100f201ec79e80bb004e0b1445988b115de3e6c72e854b07730dbc8cf42c5821a2bbc466421380f201ec0d293bb041e084c0208f3d0f3222cc7088f4f11e615442828886842701e403d81a51e7a1e2c577810d1cba0dbc384880a821f01e403d81a50f1601e403d8f3d00de010475d8927021e124c086810b115e185430388b1058a35ec42b806b0d82397438b914106de2254405867f0e1230b482a83b92302084c8c6449380821fb430387f30fe2187c16281670fad0b1600c8029074e0bdc11b90012171059e33d86ab07660edc06987d2821f1f8c0378f3d0082043c45793290c0e202c458836f049e099c25b8264821f2894463406f9e7a) (ReplayFast.packedGroup 6 0xfa3c5cf891c911e1e87687838082394a3bec5e70efa01d4039800b1c8238e487c839905a20a2c142477d856a449c9d281f91c7a0e4472042c58bce1db4162477989c2018c2f392f51c8222548a086c11e92130472492571a451dc60dd81b31ca215e471c476d8002002c7ad4769a282472a3a1c5af0b351cc60368d228df7470471b462b84b23912313ce4508f3052469184791c9d17d626a8e5521da4d9c28192468b2b16540a28e3a8b2b06a49718e388adb00fc72543ff8bd60ffc26a845c897b0be4134449b9cba3af2249c493163e0f045ca449387760edc586441b972e0eec1db8b0e87eb4e0c06ac3f5076e03541dd936887eb4d942a78b1d07822e4a0edc0d703b50ee62a7810d12e90d065038a0b0a9e284218dc3f51a290c1e027812e858b0b0c03442ab838e040a149c139020503561db83bb1615021e1dd93b28107473c19a406f8ac6164a021c01d00621132020c0430106010434780d50286021c0378019055608bc1bb90e12776176c20c82930ce60cd40828129028e13fc43e90e91c3607643c342ab81aa0aac020804301061a3c47184ff21350aae041804101aa021c05f80bd05560b1432582930cb60b6c1f183bb1006183c40f42c585560104043804301061a3c06a814309264d3c20c82c508361e8c3b892dd0fb90b1600c802b269e11249dd820f017e009c014931b06361194162866d060e40f43148341064e292c86243418f9e4cc43e9430784ae17d432d42c58b7a4e3433b82590a7a14ec0ac42ab81aa010c0158f4b0082021c02180830d1e03540a1849300de02fc05e807d00f6192c32d82db05260f8c1d98add0556183c162890485570edc4164293936601020b4c4850bb103560418043005602fc06a80410a0a1e4494240d5887215749a7846d0919021e85c8083254e0bdc1bd80bf017a1dfc32540438106010400c8029118e181c043804301aa1eac3e0837b05ee099c134824f02d208da06ac0190052021c06a831d046e231c10b80430082181c149886505560dbc61687fe8557099412787090ffd0a4e00c8029010e035418e823704da020a06ac043010e020c00c802901aa08dc3eb826d86f6089e17b826881ab010c02088c70c0e02f405d839f06ee0e944328869055620ac3ff830904da4c42021c0410106231c043806f044e010c06a82930f5e1e8c8d185050f750a4e02180d5044e01040378083118e0a4c3f987df13c633da149c80b1909010e00c8029010e089c11b804100de231c30a860700fe01f43a187ad0fb630b410b888710060c841938eef06de093c182830700863ebc7d98fbd0576126c04740d5803200a40438227046e01bc04184fb052603543d1876d14461f0c24c834100fe01e403d83271cfe06347a8434180de021c46387c30932173425c40d580de020c4638087044e0a4c03f84fb003200a411b80bb016201e401380d50fba1fcc3b88089093212f42e68e7e81ab15741ef8217064e041428280d48527021c1d187b3106a01bc04188c7092a349a113c377073e01041ef88c70c0e02f405d822710820a4c155c30b05550a4e3fe931b2192152c0ad81d32689089e1138377073e01041ef8087118e020c03780bd017601fc14983d3068216e41dc87a70cfe0c241da92090ada412a1dcd32304e2424c27d8804868301e43e18821076a3efc8494293873e01041ef8377118e181c05e80bb06160a4c48282ab849e1a2c7944293875a0c2c020806f06ee021c463860705261f04398816124a10a4e127868b06b23c441334227873e010404388c70c2a02fc01587430f5a20b44438271229a424c3148803049e40f2043c041118e1854043822707561f6a113c227010e020c1d3806f017602c403f807b07560ebc1d087710fa61fcc27d81610a0a1f743f481f1093218aa113c083074e0104463861500de214443482f309f6214c79a865a810f01044638615010601e403e808705e60abc1d0820f22de20b2043c041010601bc03c807d05e60abc28283a1041e196c314916f27ce20e2041c04101061da44688611010e0e7c1bb87bd0526208c1138239049e206c33f9180844f02f40588265044e099a149c3a5010f020c3b4829310460dec3bc80190052021a149c0830082234430887ed0ed202f4058801900520f7c14986fb046e0bf417082630472093c40d83010cfe43241f483230a96074c082910b06810a4e041804111a218443b4807900fa0a4c10782af05b60f8c1d087bd076a1e6440d4293810645bc1d087bc8427172c33440d583e2034e1dc815c810f099c13282f1046d020e03780bd016201fc03c807d010e034c10984b501aa243c3e28499010623b46e9879b1d1a0eb43fa82ab0526403c1d482fc8557034c06a8087042601bc4878499010645bc42440838f8a22d403f8079004e00641cf83a30fea04bc3cd808901050356037821301a6021c05e80b100fa01ec466849905560e7417e80d517c62b7206ac06f096a0e7c1d180d50082182c20d88b1103e37dc3ca40d58f461f5c17080d4883702f405d807d00f60f6c1cd82ff1ef24eea155c06f0082034c10988cd0932182c41a877d0b2a0dac20d82db055609c414a8627041e16d491485dc85570aac3e0441b8082182c20d82710f821dfe12782668efb034c10988cd106a02f405882fd083609c43d9441b80de126403f807d21ae)) (q (ReplayFast.packedGroup 6 0x178c2f68e4b0e3a1f3e0d9821b01d200bc1c387910f8305ac26687b38ad212cc72647af8c96003a3d1c5690b391c9e7268d49070e1c72324c7e31c950ba601780fb01fa003c36380f91c7206cc039821b0d7238fc02d8479015e009c0108005099603343d18e510e4e1c4401680e523c238ec72183e105d2193432485e3112a1c723d1c4d31c9617b43e0937e88f300840138005019e45ca007c021004e001472a800f019e033426e84788e3b4e1c720400f9caa1c74007479ba51a1172007c00f08f31a9c728400f8ece00bc90f8e4b1c8a1ae471f85eb00b603e471c8073043606cc8b286c522c611e40078d228ecf135426887ce8e3b178c72a80f91c7206cc35c8e3f00b6086c01693871c8207e41c3871d04f6187c72687910eb700bc0108027000a132c26a84ad1c9613b490b471d80e6086c074871d22be1bdc36a816b09aa13442b48e4b21f6393235cc7a30d711cd62f28e528d7303f407d802d04aa1ae472585f18be217e433b46b981fa03ec01682550bde39542f180f91c721ae469184d501d200b426c84dd1c9a394472984030ad611ec22c879b0e6a390437987479a920e0c14446b99a46009c0108005019a033c07e80fb005a09542f78e5509aa178c07c8e3900e6086c3a387c30d711d1e0138021000a0334383c1a90d87039471d46459a4611ec036421b8d86086c72a82b910050ac67288d491c99086e26f86c305620084013802d000a033438382891c820acc721864504361ef2322c2f90c891c1e01382b100421b0c017801b1f621c1c32585ef8bde441a383c02f07061b0c15880e9000a149c08084b31c72393432585e30bee392c8e986f18b3a3942361ce3f0042186e1618e55000a137c3d94429837206bc71b81f38f6a38ea032c1ab01d2000c97987af00c9072e1669172838f18a422985fe800f1c548a0873d0d821164003806a837b44ac368400f80ce001c22c40059a46394c3fe8e3f001e035c71d81bf037a070471b8e391c8e0ce43ff87670dda43cc002912b0d8e206c2f1936e838b196428a400f801e1ff471f81a7038a392c2f4847b252e0b04723882d226a01b20e2c429038a393403b87fd1c7e1d6c728800f034e03243f88e5503e6393c0e391790fe5071e03b87fd1c7e016c0d380c9016a1b0436386c50dca1bc498287031aaa0aec15a8e471c8607040e581c71022196471d8e371c721454979856b0b3e05ac84981de83e71ff471f875b1ca2120c0f94429838a393403b87fd1c7e1d6c728800f08de07ce03686c10d8a1b946aa882d1c8d07163fe8e3f001e069c878846f090a3924036803d0d861b243838749058a39540e282bb056a39047218429249907163fe8e3f00b6069c8a380731c7207140e381f2858b0b0c16244298bc6121472484891c9e11bc7a484b509f23a2c40f81fd0e8e186c7648428903f031c9c3400f819202d4052875b1ca2134c2678e4b1c9a1034007846f09023924260913b20c21442007c0a50eb639442698e4b001e472a3adc7fd1c7e069c0e681cf1c6e468472341f38df6391a007d1410de21b9405687fd1c7e207c2f188950482090c72081f3001e20bc71b83391c8e07043ad8e3a905f069c06480c7038a073471c8e51099e39342068289104712cc1c1922a903f02943fe8e3f034e208c723881f1ca207348d08e369047073c728881f899e4dd472647fd8ffa200a402c0d91a451ff60638e4504b2348c71e881f0d921ca44178e470ffa38dc0df8e3b0dfe4654720828b26d91ff641788051ca2208c37287fd1c7606f49798112905f208c372882d834e072c0e38e3725e604d2411c6c1103e348a3fac2b90fe9207e72988030192036492b806d1c92120c23d8e4f1e56392a40dc06b090211ec72485971c951ffe0df81bd0ffd20460e581c70fff1ffc71b4805839e070c402480b89aa13447258e4d091243c2402c7fd1c75200e12d8e428ffb096c3fe47ffa28638e23fec0c705cb390c6918e4707c20adc06b862b1c7a0b94145828d26da390212dc25b1c891fd632782e88fe73cac72447f180ae0b0c2f387eda24e1f5e3aa80051bb91de60318041019a4bd415882d50596390471f8e4303f21f5c12087150e5e487430f87791c991fa62fb87e389d211b23efc0e71c85115e23d80ad01460ac420187df0bc6044471e803b08ad1f7e0518f4100761ef23eece3d0e8e4af23edc46f0902119c2028e488faf01042f485e71c9647fc72a4245836e016419c87d722ca45ac387800f04891f5e004800b20111f4e15882c9059638fc72381f9067247f412246bd835606b471b83511c8d086e69181f7041e17dc7258e530bc6033c05c803b08f6019c7a086c31c9a039c35e8e43051a086c3a38407098212b23e7ce4d26ea392a3e2c2b3051a0b948fc918c8f8711ec72947c188de033c398435387320cec0e782d107ba139c1a6835320e11ef672282591c79004e0088013026a1bac120473b8e721cec879912b026a003c12047bb87061ebe0c3817c857b01d415e9164829305243d787b5828a39120a4c1491c891ece15a82bb1c8646cc72047af827604f406947ada36a4bb23d5c061234e473471e803503f600f401991b51c911ea62f48e528f4f0a3417347a3869239123cdc5e50c3e128a209c4e308250d161a28e448f2b43c4725479180ea241a3c6c5eb09aa458c38784590026) (q (ReplayFast.packedGroup 6 0xce426e84d91c8e39147288e4d07de48148e9403f80d2392c26a80af1c7e003c71b81b100e6016410d86db225600fc3eb8d22820701a472584d5001e38dc0d8821b00e602bc71f85eb229d03fe0348e4b09aa02bc71f85eb001e38dc0d8807304360cdc8a780fd80d2392c0078e3701d200840138005019e033426e84d91ca2354472640af80d2392c0078e3701d20084013802d000a03f405780cf100a390c16491c50396478412a84d91caa394419b8e4d1ca617946a840af82be03f407f800f1c6e06c403980691c96086c0578e551ca6348c2f291ac815f01cc0078e370362086c02c815f01fa03fc05790f301d200b416b8255066e04ca07fc0691c96003c0108027005a001426584d509a6395472882d704aa033418a81030a4e2f9a07ec15f01fe0b5407e800f1c6e06c40348e4b01d2394c09a864481fb01a4007847901f903fe07f8e528203003c71b8073036203a410d916a81ff057c034800f0042009c00280fd05ae03fc26580cd01ca039c1728e3a81ff003c034815f01fa0b5c23c85e3001e38dc0d8807300d2392c10d91ad1a4503f67b78ffd0bf619c40814069801e38dc02c821b038e15b432480691c7e17dc72a8e5301fe38e403981b102021b6c39480fd1c8e096c72183bb0fe903f60078e3700b219242b680691c7e03fc71c81b1043601cc08086d50de609340e3833701d200bc00d8021004e00141ee83831f6217c4293816b01fa43ec2ce82b0820315b40348e3f049a00840138005019e478a07fc0ff020217c2034cd230ada178c0e38337001e38dc017833900d2391c72280a1037206ac0d88e511c7638e427383f125be390444a91410d82189a034c00f1c6e071c19c8e47043615b42f186490d720cdc0028e4500d2390c1f783da80d3348c324856d0bc6086c0178805036a13a4232846f0eda01a20dac8050c92003c71b81c70672391c0da8e548d730b2c1688e431c8220143c846499a46192405284cb005e189a324c0e90156003c71b81358d821b9409a44e1801e38dc0108027000a13822b6c02f2401138691380e71c8e471419c8e3e868f086c8618e4100ea3f8a0e3c4db005e119423781c721e61b1c69183471c862014036446d890a394c8bc8e48838f003c71b802f000a1384723856d015606ac0d88e3b1c7203fc080846d0bda03940e38e548adb003c71b80e9026513860078e3701d206dc0994347801e38dc0748347059a0b2416582c71caa38fc7238e411ca6179c368912b0dda49021a3c027051700143ae423f84b638fa0d9c6a71ca903f627384e11ca215ac72640fb8dea1c3c0fc805b867208fa007c02f0516395407d8649001e0a2c72a82d71c7e0b4c72081f90436016c3d4824080b7003c1458e5505ae38fc02d80f91c720b6472382d31c820e1c1668e43100a06cc0658073043603a4017870d0e1e1bcc3e0916481f7003c1458e5505ae38fc1698e4103f20b34721880505b2391c06580f91c7203f407d821b0bc617b472587cf0df20902145c00f0516390c16382c91c8238fc1a3870d0ada178c44a456d868e1c34007828b1c860b2471f82c71c8207e42b6800f019600bc236434781f238e4007828b1c860b2c72382c71c820e1c1648e3f03f206cc065821b01d200bc8af86f304f605ac30f87b285170d1c725828b1c7e003c065802f049a11b21a3c28b1c7e348c02b80f91c72003c16a8e47100a06cc039821b09aa1b6c394834707c207ca1a3c8050fea394a145c8050516394426b8346858b0b14729462780da11bc232428b900a086c017801b005a189c26a87671c96178c90b8f2508de39246918e530c9e495c3ee86c90e521d241738619051617247228377046d189e40283479a4606cc02d80f91c7201cc10d9165001e032c01783471c96189c3c6434788da11942f1846f00d106d63be8e528367003c06580b701f238e410d8021004e028405581b50366394472390ed05aa39546918e3f05d2392c3e188fe85d300140e3c7791ca5003e0108027000a071c06686c305d2393438e8e550eb603e471c81a9068e392c1748e4d001e178c9ba400f8d7238fc02d80f91c7201cc10d8027004200140e380cd019e02bc37b82e91c9a003c72380e9005e453c19b882307b90d1e38e8e55004e008400281c7019a033c35c8e3f01f238e410d85eb09aa0d1a174c7071c961c7472a84d1091e009c0108005038e0334067800f1c8e1ae471f80f91c7203f410d80e9005e11b42f182e925b63942383c71d1caa1ae471f85eb0e0d1c760138021000a071c066800f1c8e03f407d802f2792191c2f185ed1c961c1c726850309591c1e0138021000a071c06680cf0d7238fc07c8e39043613341a3c7070c4e4a5a174c05b00e606d48a780af066e1bdc1ee83831a91071e0e382e91c82132c05c800f1c8e1ae471f80f91c72086c01384db232e13747258e551ca217ac0da8790838f1ae471f80f91c7203f423c8e5509b6137426c8e4b1ca2160c72685eb0ad6071c66642e9801e391c1748e45068e1652174c4d901f238e4039821b09961ae471f805b015e1bdc1748e5522ca458c074802d1c9a0a241c18d491ca2139c72585eb0806189c22c42e981d200b427584e51ca21d1c726400f81f238e4074802d001e0ba437b871d09d613943938e508e3b0ba437b800f08f203e471c86b91c7e03f407d802d0f5e) (ReplayFast.packedGroup 6 0x28c0818e5123c2018471f85e900261cec22c41039c6e01044028e43000a001c3ae8e4b08f60294098810308b601842f48e3e826311ec39c873d21e61b2c089800300d5001e69188051c86029416682c9058e395471f8e410bce22540988e4b08f6001a098cd2301ae38ec3da8e37100a390c1648e3f0596391c19c82cd1caa179c1638e41112a4504360871121e60284099800300d611bc240920f1c91040e00280cf0082201472181cb1caa1d740668e4b09b203ec2018e4c81fb061471c40fb88f64b92057ce53008212147248d2300ae018c0028e3f0c3602bc72680fb1caa0164721826724ae1b048a080fd1c8e040c71d93e31c82449419c81451c6d040e402800d000a06b492186fa81fb0014729804100c60164721880509b60b6467c80cd09da434c71d850901fa354c72840fd835e4c1207dc0af1c9a018c71f861b1a4612147248e53008211bc26d800509a203ec066875d019e039413382c51c7606b40d581a91c8e38dc11d8e3881f7394c71f85e709a2348c01e8005016e1de472381031c820b1c7218267100a495c16286c1036e450471b8243066e1652057c0631c7e186c69184851c9200f4729846f01f639542f380af01fa390c1638e41020722548a086c100d503f67298e3f0bce348c16d880524ae193c13186c10d92083c8a08729112a0a6417340af9ca601040318005015d03ee20680631ca6010400280af1a46394c2428e49000a010403180591c86495c360914105a6390444a85e30fc501a669180a5090a392401e846f00ce1b1c38180ab015a394c02084891c9e018c00284d7099e395472680591c8601a43158e3f04ce03ec16c8e470df6051471d85a107c2077a07dc0051ca6010403184cf1c9a02be2768f4880d3103403180590fd2098a02cc0e7039500fe8d08e3e801f132c002859b0262356a006c005004e0084017800f1c6e01a4725803f1c72003426584d509a6133472a8e511c9a15e425590df034238ec27782d7059a0b6471f8e431c8e1d64691400d807e38e40078e37043603a40108027000a01647288103001a395405784eb019a03948f68e3b0f02390a006c0691c9603f471f85eb00b2394408180fb001e38dc10d8021004e00340d5925b1c75040e07e8e3f00d2392c0078e370436040c0d881351caa17ac1228e4705a2390444a87150e7a4c241ff8e4d046a39220d8c0cb01fa38fc02c8e5100d2392c0078e3701d202844028e4309c20b3416381331caa390437685eb037904d607e8e3f001e38dc10d80e905b20b4c7238e41036e0ce48ec410381fa38fc02c8e51007e38e40078e37043603a42bc8e4d00ee040c09a8e5505b2391c0db91be826b040c01f8e3900b239442bc8e4d0ad203f471f80691c96003c71b821b0bd609142518e470c3e0b44720410381960164728800f1c6e03a405088051c86138416682c70266395472086e70e8200fc71c80691c9615a42bc8d411c9903f607e82c91c8620140078e3705aa391c0db82cf1c8201d408140fd80b2394407d800f1c6e0084013925b1c7606ac69180591ca200fc71c80691c96003c71b821b01d21cdc36b807708ea39347248579046903ee0108027000a033c896405981f638fc02c88051005016601f8e3900b203f419b917b1c8201d40078e370372040e10d80e90e6d03f607d8e3f00b20b540078e37037200fc71c821b01d203f48b580751c8204061cc8d7681fb01a4725847901f9016607d8e3f00d2392c0108027000a040402c80cf100a390c0e582c901fb395439a80fc80b3391c074800f1c6e040446286e901f638fc0dc8059043645ac15e8e41059e02bc0d9410181f638fc0078e37037201a4725821b066e096c7218e45100a09640808d231c7a00ec03386cb068e3f8c39e85e3275d0406729847b1a4503ee07d8e3b00d2392c0808e550bd6003c71b821b0206035c69141038372003207dc1011caa03ec721810305961a9c723410380d2392c0808e550bd6003c71b81b9007e38e410d80212102393439d8d3c820303ec721800f1c6e06e410d80e9059a11e439b80af807e38e4017802d00ea01dc72080af1c9903fe2f5800c81f720140078e37037201a4725821b0f520032057c4e5051205ec259400da4c2003422e403f80d2392c0078e3700b2086c03981b1015e38fc01f8e43020220142f180fb1ca2134c36e873d0f3503ee07f8e47004e00fc0108101015e003c0af8f6f00d2392c07d84cd1c9a17d430040fb81fe391c013803f1c8603ec0108005100a040c066800f1c6e06c40398059043603a436a86f3026a0cdc1ee838302d615a45f3413580e602bc71f800f1c6e06c401f8e43100a04042f1821b229d03fe01f8e43015e38fc0078e37067203fa01fc03f1caa00840138005059a4724081c03f09be3952080c03f1caa137c002803f1caa390c07d802700424dec06640ff81f620140578e3f0202003c71b8021004e001426580cd01ca348c3ac8e3a81f7201401f8e55015e38fc0078e37036201a4725821b01d2001406582d905a6391c7208339070e03ec080816b09a615a4378403f815e38fc0078e37036201a4725821b0bd6135401f80ff1c86201408183390d72391a07fc03f00d2392c0578e3f0bd6003c71b82c70fa6390201fc0691c9602bc71f85eb001e38dc0748021004e001407f803f019e201407e80cd1c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x400380b30c35000e00082b71c8e0acc72082b91caa0ad471f834521a9000600380e5000200147268e3b0016392c00180af21e100160338e37099e0022001c7bd1a460094721800f000e033c05b8005234e1b0436487170e5200d472086ff0006391a01ac6c90e520094721800f0002002c7258007019e435472a8e530c9e1fd46a183df258a391a007c0010156019c71b8007019e348c19b800f226e38fa007c3370016392c05580671c6e001c0678d230c5638f407280e71c76028c8ad806525e61ca472980351caa17dc00792f700d2394201ac00701ce390c0728e3b0016392c32784d71a8639441a98e468017019c71b800709a60394004c00f1ca100060508000800707dc3e240018012000471f800b004a390c0338e37000e033c6918057228e00d4001803d007645ac7248e3d066e0292005c07500e639040808e38800300240338e37000e033c691805700160f7c00086c10d8e016c3818e3b0356076c3aa80730329000600380cf1a4647340508001007d016e1f88e44801700240338e37000e002c02d803e8143001c0338e3700b706ac361403f804a390c0338e371bde348a005c0671c6e001c0678d2300ea01cc0538e411c721f2489b400980ce38dc00380cf1a46391c0db803f1006001c0678d2300ce38dc72381b7007e02840338e371c8e06dc6918057000e033c00487550d82002c724805b006a00ec71e80a583f6001c05b80b30162348c00682550bc600cc92c84051c9a392c8d78e5280b7019c71b8e47036e348c02b8007019e00248a3400b9a4600f405240099c8e019c71b80010016002471e80a50d82450402d862b1c7d029600380cf239a348a004c0070d86348c00480671c6e001c0678455234d02860508e46814704cc89a91a68143001c3ef80a100e638e4004833700ce38dc0db80071a46003400280e51c760f8409991890dda061c389813081430cdc0338e37036e001c0678d2300ae1d548b286fd0dd2019c71b81b7000e033c6918057001a001407280e71c76390c8a183e120d238e43dd81da804b039c00340138a9e2fca003c0a1004a392c0318007002638fc15a8d23100a015c00284db0146394c02080cd05a6390403a80a522ca1e4436285e324ae165c72440a581460094725806309b600147298041019a0b6407d40a3814a009472581350146393472a80251c96136c0028063014a03fc07d92f51c82187c0098e3f03f2028400382b5001a2254386871522be1d04397827b0c760e0c3268511096a12842b4816301f903fe0518e4d00ee03fc0128e4b014a04d62f1846a81ff028400380131c7e0ad4691880500ae1fb207dce4709b600140dd81ad1ca21d0c71d40a59caa009472584db0142001c0098e3f1a462014002846f014a0b1472987250ef21fd41df8e468147004c0128e4b000e39540518e47014238fc691880501f611bc162877121f503ee01287948147009472584db05d202860128e4b00c6001c0098e3f056a348c40280050996019c0518e4725ea390405080fb1caa165c724803d239a1b0472991410bce225207dc005004a392c03180a11caa134472684cb000e004c71f82b5100a348c03380a31c8e4bd472085e3112a43c48a086c108d902860508e51000e004c71f82b5100a348c03380a31c8e009472580630f0d028600380131c7e0ad44028d2300ce028c72380251c96018c00284d7099e395472682d922ad019e006800501410096006800500ce02ac01280a182920502033cd23000e20140098e3f056a1ea40a28e52804b001c0098e3f056a348c40280051c6e00942f180671caa394c26f814509a639443a1800e80cf001c0098e3f056a201426a80fe804b001c0098e3f056a348c4028057004a39542f584d511961fb2012ce37000e004c71f82b51a4620140028e530bd211ec4658757235e46ac7268e51001e00947208769112900969f186e3004a220427d90b48027019c1678e4105ae395400388051a46394c327862b1c7a09e4009861f0e4a39343628f8924ae3922033c061000a455c72680a100ce392a050c061000a136c050406780c200140338e5109ba02863c180cc80cf018472980071a46001402080cd09be39542f282b9085246ba009c2b30f4d001e7218e53047e001c02080050bce17a472a8e4b059a1c62003cd23000e017c0308063002638fc725847b1c8a097471e81f50076019c360873322820904056845a800f04d472a80411a4600140c280fb1c7e17fc05086d3019a390400382cb00ea2254723870f22821b040368d230902120c7248e4f10da202c6aa8e5081f704d472a80411a4600148e281a11c9611ec26c8e4d080603ec39e86cb04ae38f401d806a83430b24020828a830b08fc09a8e550082348c00282c301421b4c0668e41000e22548a086c1030a392c26a8144830b348c3ed873081430b0c0208d23000a032c26580a1028a1d74725414588f61aca050cd230142004a09ac041000a0162098c17d07060f12032c6bd03a60cdc7218805001a00141a28e4707c204d40988e4506920d2c1a18e370f56019498b41359c8e390403d8e3915ba0e1c76c882a82631af419b8805001a0e0c18883c50e561c4c362915b0f560d5471b4103840a0d3c12a40a5900a47c2051ce37036e1bea050c0d703e5004e71b8041100a390c00280070eba392c23d80a50142) (ReplayFast.packedGroup 6 0xdf400b80c50d4a005e010801106f601841328017045e1fdc1078023020a06b41ce884c804700441bd806104ca005c11785450115005e2bb801105e20dec0308265002e008c3c440218aee004402f929f00420dd40ad83f90021008601085770022018400b802305e20dec11b826480434a7c2bb80b30022018c030805f0042005c17b837b24aa13b41e983f303d204bc43b835702424e3401c8889100222043058f26816700440308375016515de00880611b391516008805f03de054a1e9c01100be07bc0ad43618c6245321a2d0951fe617a484340c3876a3eec84940c19a6e0692008c01106de00440608345018200e440080c3018200e44008ab310b10d161bb87d88243018c2ae913281873e7c6c840c18182141400883770115030606086ef00210306406867f10b2233c06088c90776018c03093330bfd0306406867f24b902ce11782648023004406188a1256a0304059805f0aba13b40ad812303e1030e42c92b500c2017c2b0815b03a616540618121256a158427681051335048695a856109da04a43f040c39142004695a857710b2017c00880c302421584759815a824321642bb801106c21fdc061805f068a04847598152868b15dc46088590022030c3ce83e48187018402f83b306ae0eec41240118a8a2304295859d256a158427683450242017c0ad874d256a018c030805f01863c848248fdb1bea4fec74a8d290022413a061c0c301820e7c1e9459d80be4ad42a288c10ac214ac1a2806106ae43dc1d988c91b8e141446745458a8a0d843f093910cf24a921b0d2b500be0c741b081050ba221dc0ac854b0b3a40ec030805f06ba0bfc41883208a8b151495245d1820a15842764361863a14ac2bb83610b3a4c9c460834580be0d122cec57711a90d161a2815a86c3152c1b04595a4e60d5a1a2c1eb068915de96785770b1b15943524577818603041ed885900c6018401c8801077615dc34f868727be22022bbc06100be3c9a2b6c51f2199151633f880c89df044c84a44ed80be05620fdc68903f513ae34e866b0bb9139e335928a89cb4254844861f204d13868f58a3c89a72f543098ba6899b221468c8f031a4112d603d8dc2896740ac56844b1a7761132255c0bb073e0f62251c5550a911286863854688f3117c7fe446d851e1512234c67708bb149c292803288b707040f84459817202d42cd4457816a032428a445581d649f2214c115034910562a88a2e880741d48598fe487ff06fc0a0403d88ea00f21f8c0e70a2900f6912803d23a90fbe33786730bf90fae2ae81b887c30ebc4d643dda7ea4eea1e2c5591dbe150a1ccc31523cd0e4e2ae803a87131574961434f85e6196c1d7822b069e368a1b9c01923510d960b0917686a708ac17985e10cb60d3e2d28f1703610d2e72f87a0868b005c010834486931694881434794ce25240868b0485d30ba48ef4345825e05621a1c0730ad6133c2c64339843a08a401942e9876e0ba2189d0ff060d0ba61e0894a85cb2fe43188bfa85ab342c67e8d0c85a748642ef42d183b24c72167d385271d0b1e6d08d0c858b06246d242bd876e45d215bca87175e2f144b48e1117990ad690483891b321bac44a42b18ce619bc33a930f1aee429c2fe428f8232049c019400781ca001a057c37b015d0366253940680db0364036428b83de4f02121c02d048507b62ae81ec806f039c01b400581ce0012144c2cb1fd909ee26c90bc84f30dac89e425ba7564e22122c3152751090e00d93c284830c4c524423f809a44320f1c1e307f908f61aa8410847715e487740ab8cd619cc05542358256046c151421b880a4512102c60718c5080e21f8ee90bb219c42e085471e023c6a0fdc55f06e507e634393bb04b24e320fbc51f25a507ce2b287be83db049c21d854483bf42840a040f3a6d603cc2a141db885615020e5c55924ed071e2de9292838b1a1c2de93bb1e8a36520dec62f0ca106e695f8f8924f9001e26f8006836f158c3df41b59fc24d3a09bd01d1d420a3c81c41138226347c3188d20822718b43178d1c80af01c402b80d1277100de26f81c48023034401b91cd0d821b94399807100ae06e42698113228e004409b823d08b906ce044829a83630abc1d090a680cb18bc03241ad86060c920d5c2d504a9068612b865a830b444c94281638b420f920a4d3ff0ba105162118538826b18c491e4133801217f2098c673062a0c4c8814101886e178207fc17d030607242bd40fd8822119207dc02d006242947ba844c819f02c405d81f0815f07b40ad408386ee04a42a186750a42148c04140ad81ea05fa055c41108d102965838b188007000c2bb80a50c2a183c68940a58aee029468d40a78b224efa052c5c90aee4a1a051c415096102862908f0c812b3d7c62c927f087a4262034c4410a8d019e1858365024a0cd2032c6050ca1016e15d8790807f039c872403b886a152201ac419091e0252012c1cf0b35003e264800d81c2025a005d3bd0d510026339866b06b1001e16c92fc800b0b3432c82fc80070e4c6a283eb18d900060028e3f04b6002419b80051c7e348c00080ad000e033c72182b3000639047258e532186115c2f18e4d24a61e2a004c0051c7e019c71b8d230002001c067800d004a390c15982b7000639047238e4b1ca6080c23d806d00121b048fd8e3880134bfc1d79104800b)) (q (ReplayFast.packedGroup 6 0x459c94283ef12ea2fd450581b317d610461c484351e290fbe33d8013032230041e3c51f078d0a26144805887a3154c30a8cd285130a2417840fd89b603f211ec05906de08f415bc2f70efd08f611e805905e20adc30a828917b10bc61b7824f0d1601048bf8d7f06ae0fbc274813d0d661dfa15bc23d026614ac60282b715a504ce1b7824f0d160c540208132856f1a3c2b3893106de0164345824f063a0a248bf835719e2413417882b124920adc80b83871ed50a261b783b305110bc61b7824f0d1601048bf8d7f06ae0fbc274813d0c7e079c3598f98847b08f402c4289a2221dfa11ec52b2376093c345804106de0c549f8877f04ca0be42a2823d0766047c36682890a96116c0ae428985b60a248888a9285130f8c7a78970823f1a2c02083a305120f6409e835d02a6047c2bb423d86de093c34580411afe0d5c23086ea8307181c67341338616019c151841080c303d40c1405980c2181c308805919cd040e020824b048e040c019842b047a123202cc0610c221854624868b0082093c8dd836f062a1dfc13281330672016407382fc80b30104345836f049e1dfc1788673001248d41e7846100b23a72030c06119c1047608e803280c3182c0308cdc82430da402081ef0ac2056c09e8121079a0bac36842cb84ce3c443f740618c2e01841658c430d16093c1b4831503de01048dd82f10ac219c4132823f02b90b2e30b8061188646ec127868b00820dbc18a877f04ca0ce4099850705f904ce34582cb059a04ca18ac3151e6d01860308cd284a7094c9b941ed824615749fb406199c207b41d48060878f26c490142f186d61dfc175824f0ddd07b63058cdd06de093c0f6806105e24584942854b0a9e49dc65042f18c2e0184621824f008246ec3bf826524220b2c144919305fa1314214833883db0e8c030c06103da341c371860b1a060bc41e3836919e10bc63058d0306de3054127868b23760c44678835d0766010409d826506723bac52841ed99c22694030860b03da0f1c1b48cf119b907b63058cdd06de018467883b30c2e0a5467883d10d160c44127835d027607b214ad10917bd07b612780410dde19c415181ed0d8101864d286b919c20a54347861705e21b8c0308da917bd0bc6127868b23760bc45e286c915ce0c2c1b186e906b90bc6369829586d20a543768bca852b185c62183a517760da412786f10efe099456b82db05e2083c14a89de8dd3010403386e88de30c0c127868b0efe099417882eb041e0c9408686ef0ce2002490183b303da484c519827119711bbe34585fd0dde4dca208d37308223c32377c4610c8d1bb61278d170efe099416d82f1041e0a5452d46e98dd204ec01946eb827a0332374c247043e0992033c22d00cd1b9e2a282648dc7314c30b8d068da72eec6d48c048d9345bc10791e48d833b6c65046b999c2182c66e403980724cb435c8c42867f31ac7378a2085f70f0443942b5989605860b086c1056a1b2419f86d30dc60bec1b283a5155230b41d38a168dc70f046298f1905f6313a369cba1074a29f461683a713fd0cfe0b086c1056a0cfc5ce46c98d9205843608983074a24cc1d38c2d12350cfe1e0867f233a20fa15ac6c102c21b244bf86d318860c241e0867f067e0cf404682b48da72e6c6fb83a514f91b460f7927a8d8305845988b03074a29a41d386c082c31b2404386d30dc61b4494286e7218219fc374919d07ca07648bb815f02c20a9c62646e98cfe260498e85a10d591b9e5c6896522122e7a368c6e30cfe021c864854b0dce1b444b6919d0b664d541b28bda8da3152c33f86d126391b9e5c686e58da20f92371c0871606253458a86e322122cba371d2850a9619ec6d286d183a61b42369d2850da624c236dc94112f91b4e043900b0a961b1e1f281d30d8d1b261d4808716561b4c364867f2192152c09192b10daf1ab436acc3f0b0e3102369cb2b0d9224c486446c9810e1b2459546d1a33a16ca364d0c90a9607ac363d33b0b650bee1e082fb0b0a48240af82a680732cc401c83d6810f021c58a808707822e322bac575254d1b0e5568c2d14391b0624a89ea8107156404143298652193a35ec55903e11ae63088c488c4f03141248d9480c301845d340a18ce2028219dd30d0396048c2ac81eb0a9216cc02584c70676030217ac2f50c4d128606f809c8023004425044b5802212d2234c01108d11176008845c88db0044236423f802208fa19cc01106710a3e008828e869300441a44235802208d2003c011000d080e00882028d67004464640838022020a098c011026103ee00880fa85470044151469d8022455a327c0110f59192600890e680b3004402c464580224ed2315c01124fd189e00891dc8c3700448aa460180224fba2fac01127c517c60088cf8881700442054095802202520f3c01103cd174600892588b3b00449c0459580224e8a2bbc0112715151600891ce89db00447d8443d80223dd21fcc0111e0d0a9600882a487e7004421e43d380224bea071c01101c50dd6008926485df004487642258022489a0f4c01105dd06b60088224819b004406641218022434a019c0110065031600890c6816706042bf408b97fe2e9a031c217029101865d086111749017e18483b50cfe460415a833e80732cdc3088b38804710947354021987a30c46304017885e1502008c011002e) (ReplayFast.packedGroup 6 0x16f49c684051b29155656b870f0c162ae424c8ae0859b10e42aa846c8337066c3058ffa83372abc3078afa81ef083c2f04059859a03dc02c819b0e261ca20cdc19b0c2e182c16680590e2a10cc7a58c448e2b01640cd860b0c2e4d3c622419b83360b3402c87150e5310e42ae93610e4f16fc2ec471581ee1c543078c488e2b03dc0cd8ce6859b0164381871503360b343058ad48e4b0ecc96547158e2a0b34305819b19451c56166819b0e2a1c94305805919ca0dbc09085610c5a301c39384191ac23e3c08289a703d60572393d3610b7e4fac5148a408e4b0b340cd867b0c164a9466a47158c16185c62247139e0a1a2c127938d09d24f6c02088a722fd0b360cd82cd01ee016402087130c1e312467584f9024218c463f8eff199e447467e8e190b0a3ddc04a471381ee339a166c0f72231066e07b805900821a2c1278f05271a491c0cd84e9019a0b34345824f271a16f4020836f062a0984388c6ed080a1762387cabd15ae126457146fd80824eec376cc59046200ca35cc0c50be1144e2df85c1023906d605b80cb0a2503de07b8505036917c61478c56847f006c222823f0df906d602c81b50b073ba41af804118b2031433d858324f2150a2c1c041051d116e4eb8aa325ba24ca11fcee900821764338866b047d06d602c80f70d1e050c0da84ff0b06116c32d84f70c964f24063824b0be243fc981924304cd17c62ec86730cd645fa22dc4f700b208c4389804104ae097435985f10bb20c4c22d45f18ce619ac315813f06b9160e02c80f7036a160c32d826309ee41ba2c1c05905da0be42f080f70d1e050c27f87130626010427b80cd06de116e09e8136836b1a2c9a785bd049e06d42188d94826f07940a941318236151a07bc0f70e1e01640208095005e434421c929f26c103de07b80590e1e010404a836f0276045438840f780b20dbc07b82f3045609a207bc70f00b2010409880950e4a17c438186b906de4fc4937820f003613ec04f813b005e13d41fc88f70c964a7c9b0815902b6106408280f501ee074c22d81c11a520e6c2c186ed0026138438a83e5026e2eac353931e8ddb16a429c8caf193e33f465846b980b21c3c2f8836f0082025409d85db16464a7c37645f180824a9c35c85f08e4b1c3c02c81698d1616f4127816927191c7621c8f1c8e3310e42ae846c879f0dac1e7813d06ad1c5e2a78bb922de2b4238ac54f134636ac56840138026300a389cc5900820d8c185822f21c2176c19a85bf023a3b3a387c05918b201041b7870f1dd20d7c147803302761c4694f81588e1f1a3c84d470d98aa261461b8e1115591c1e2a890968e070104185840a8dff44ec887446d9dd201042ec86710b8211b237ec0410bc2176c37dc4450c551be602086f08deb10fc96393e88de300cc31586ef8862176222dc45b1bf91bb6134815b08b70be422d46eb80821b8e774843f1a8e176433ec5c1051d0cee28184f1019909e69a785bd08623c3208fc3a3067502be713893e80b30164057850504f2047c3078c42823f047c13c8cdc8c9316ec181867d1f3619a4191854b0a3248ba1e6c6151b6d0b2e8c78d108207153c65140af8206334c32483cd0c1e040c020836f0dc602bc37581230dda152c93b8549188619b4290843b0596091c2ce46ed8c921bac1b783cd0c1e040c621855d03ee164c72b906c8dd702bc324839f0dc6040c02c89a503b2169c2c284551cad02be371836f0c92040c05780590dd6048c942854b25622eec2c98e57076e413c9f8935102b91bae3718103134a36a45dd46e3820602bc602464982060f349188f9a879b040c08f8cdc856f10ac2ce4103823e02bc0818607250a301c66a854b0a9e328c15b83a3134d0ade0ec836f0b4e0fa42c2858705b633341338269257e3c3c93e82470c91040e05782790c0e047c9428c0719aa0dbc2a5805927e2181c057811f0a9e2ef465183b72212269c0918f1d25a605640ae843b0cda19d4291810326a20d6213cc11f0c0e185462240af80b202bc13c83cd079e010495384df056d02be371805906d602bc1d28279079a0f3c1d382f70082137c00380cd097a099c1a8824702a6049c11b40af80b2010405786b904f31b8c2f88058815f1b8c02c868f05ee159c2f883cd04f20dac02084df019a46e405745f185ee09e41b593f1008217c41fe46e78dce334a374c2a709c61b22373ce570d591b8e95380588da7143c8d880e707f91b3e9579397054d1b2628f86c1a71e03d42c041e9808207a49f680cc8d730f3c1e683f88a57157421d848c81af035c92943f989ea142406642898a4a149c25686cf0afd04b614483f8823b04b408e44c58822150c2a0842f051d104629080c5051e11042a442f18b8a0bc21f7c59b03921602178c6710b860a3c2a142b78a160332144d3e10a8508fe11f8546847b01441314133951e2a6208fd28500b2047c348824f0d160bc41d986ab0c5217f42ff85c3242d047e02c81330a0a047a099c369056d047e08f828902662a9c30a8ad2823f047c8dd824f0d1601041b783150dce0fba08fd1bb051208f402c868b049e01041b7831505e20ecc9f8877f04ca0b6c179820f0a8a047c8b384c5127a2b0c4ee81b308222ad2262c3e703b224e2144c31d05120fbc602861517b10fbe02c82f107660dbc11e868b049e46ec9f8877f04ca0b6c179820f023e))) (q (q (ReplayFast.packedGroup 6 0x3ba430780590082256c5c089f706be316401981190dd62d0404492dd0976106424c92af16d105ce09186150c1e3372045c123011605cc15f819b08b60c7c1d78476863f048c6fb81ca857f022c1d7817301160d4c099c059026505ce09186170c1e339c0458123075e183c30a82bf02e60d4c65b42bf8c1e18541a98af082e70d4c2a8860f0c2a3d3c4e1408b81160e8c0b9429596661b0c62d417382e62a9c0b992850d22022c02c829516520e748d28bd6852b0c7c39887351bee260a0b9c08b0246185c30781730aa211f42a98715198232bc27f83a318e64b744cc41738c1e048c02c8fcd0c1e022c091805902e643245a74173a1920e8c0b9408b81160afc553812307a2072c14a830108b636f423b83a90a5a182c3958c690c4e2f92296cc63143a189c5f04477930a182c4c443d18d220164347816102860c7c5098b9b165239bc61c431f8e52083c2f085db083216d46b0852d063e19a215fc08b07a10a56397860b1745072e02c8b330c162cda045c08b0246016430b860f0396154423e8ac70e2a2ec45a78cc1197e13fc63992dd1332189c1d48bf88117048c02c868f052a11dc9d38d5f16ee022c44682bf0c4e0ea481f46278602211215fc2710d1e357c02c8b7706021b6c38693111b7a182c2dd83b51876188c15f903e88ef0a541e8d0c907a1116e61b860b18750f4609180591f362cca14ac1230c1e1c1c0e5c60f024601640e58fcd0c1e048c02c90c9169e431484f8277841e10642f041cb8c1e185402c90c916f105ce7a7895a8247048c7ca805902e6048c099c68f07420582091c295075a048c0b98277052a04cc02c868f039600e2091c1730d1e016413b8295026600e42de93cb154e1a5c2a590bf158a048c2908549088a11da14ac27708b60f4422d862702e604cc347827700b200e457582950cfe1a5c2a5876102524ac41dd86d5222506b629181ac8c4f0ea41d2845b82e604cc13b86270cfe016434780390d2e152c2368173026609dc02c868f00722bac20c845b04ee05cc02c868f026600e421984450b7a11dc562462784ee05cc02c868f026600e45758295966a27ac4a68b27011212ec96e848f0932106459692af0a3e1604082815f032904ce09993bb045e05cc13b813315d64eec107934f08321a3c0a1862700b20a5231ec6c92561189e3848aa6852b27ac4a692dd164d04ce14a827702660f46020808282670f440b98295250a152c3488059165604cc3728bde826701640b9829507a24a142a5869116561b9409943d180b205cc347839d02c10a560b980590d1e05841d1928507a2189c14a839f0c790a565ef83bb052918f60b981330c7a058e9ca83bb02c518f650c8c2d155504ce5028c2d02650a564c1829518a5189e02c90be87a309dc0b992850a961ccc1d991130b0a06e436a41738c2a185c0b983d11f2a33821e8c3d102e6185c30a827719c2072c0b982770c2a185c9428ce115d611f463f8a4525ba26aa0e5c1cb1dd2148c37e4477808219b431343d182e6185c942855319b105ce0b98f9504ee05cc1e883a100820e9c33d863d043a08a406280590c2a124c1ea80410ab217c42a084050d2e120c23b8e048c7b09dc179850b0cb618f427f8559023e1d04018801f013206c23a0c04108ca1d04857920b25c11d060d8828f1e2e15221e8c1731f2a0f4220ac0e11f4505ce13b8173082a4d3c22282939dd2010462c86b882e7105413b85bd02e64a142a9868f269e10640a18a3d13464b7463d417582ea0a4a39ccb1f12b244245b743d187a2016430a90c914362dba20ac277082a1ce408f83d08e73185420a847d07a228fc27f861518fa4b744d24415a192185402c8b5a84ef1ce420a827700b22ca45528f9f0e8109de13b84150c2e329a20ac4150e731ce41178741a7761ce220ac415154e1ce420a805918322caa20ac41500b209dc30b8551216110562a88739218a083c20a473d8832283a394cdab0e122532363c10d1f0e37c220ac729141d09de39c8f950e724eec11792850d1e1ce413b93bb041e4d3c20c814300b224c427f873d082a265496e8c6e84ef1ce459282770e724eec107868f028601643a085510d8e154434786db1b56357a3a0c7410e711d0e29c810d14dd1d069a787298832427a1a3c65b04ae0d1a13bc7392776083c02c82770e5208bc39ecb290e122a92394c7390d1e050c9dd822f04ee01644bf8aa71bee2caa1a3d3cd0bfd09de39c8f95073a0d1c39c934f0d1e050c02c8f8904ee1ca45a3899517560d9497442778e724d3c02c93bb068e3e24117868f02861ca413b473ba6622a0213bd0c904ed1ca69dd8c59269e0144347804102861174394427796922c1453689ed12a209dc5a843478e723e541ce92a70c520d1a394d2a70c7e4eec9a780510e5243fc9c7472998b2010437c81770e510d1e39c868f02864d3c20c8551277608bc02c90c9068d05de22e81770b010d1e1a38ad71ade25721a3c3470e76274c6b789168e7709c429986630c450d1e1a385388e73016494287390c2a154465047398d1e24c40b0839d0d8f1b1c80546e587761b92363c54b0d8e2caa39bce6f17951cd63988c2d142637dc48d46c787761b1a399c37b00820bdc32d83fd03c61802398ca69129a2cc4594901b13d51cbe5e7860f17491cae307860b143d1ca6020833a8e2b284c3078a348e27) (ReplayFast.packedGroup 6 0x16416e808b04320c048d2832307722fe2172d28503aa0a6c02c806b05ca181c15c8cfd073e0ba44dc8cad16de37dc57342e98a9e16845a6934517ed0ae615c9153183d0b96347937705ba0b941cf821885cb1a3c61691a50681086610c8ac685bb2dc42a78b4e85374a1434781d500b201ac33d803900820fd4355829b0c0e18c42f382b9012a0b7482a808b15ad0b760fa895d22122dca15cc7391a0a058c60f429b8d1e19ec1fa86ab052a0a6c8848b7100be2f1a14acc170a9e0b920eac06b00b20dec099c2f700db09a4133811105ae196a035c03900da13ec020806b21a23c74969843b0cda031410d90ae812317fc7a4809080db064c03683ad00d501b602c806b07464a1409983d50c9a0a5434883a3030e178c01c846f00b21a3c1fa91130d560f941f184d70b4206bc15c80db09c2077438087050d8a1d443a5806d0c3218ec93681d52272083c38b88aa83ab0b6c131829d1b660a346eb4133875201aa048c57b0cda2952035c06b164a00e428281d5012204cc03580590cf64a141cf829b85d20f9435685a112ae248c4de8e6f12cd0756048813300d601644bc8919129639bc1cf8962826704cc0c9c505007104ce035839f026602440358193007104ce14d809100d600e402c82dd21920f548be867f0c9a4e541dd81630d564d1426b82b901b6075427d870b02661ee43db872082670ddc16d81331f6a404a16ec05905ba4a1434880d507ca442439c80db03aa2c2c5b989f310261ab435592510c6a09c41a1926285bb016494280d507c50a6e048806b0072016414a819386ee064a0b9c37702e50a560fa867f00261a5a0facb1d1db62c5a0c9c50902e704a42ae815d02b206fc0f8416b82524ada099d0db0cb5041e31f85fe81230e94035408f9db62cf2035c059007201ac745934f0832023c04881070a0a19fc8688697039605ca083c06b011e00e41ce90d100b23a2c9a7841901224a9c31485050e7619fc73e409194d624bc96e89d2811f01ac9dd820f00b2023c3848952811f00e403593bb041e4d3c20c8e8b21a21c2410780591b5627b496e8b3a80d700e40358107011e05ac282867f0d2e02444ea816313b9024656b8091152e39bc9ca8a850b0a03ac93e84b2812319fc34b81631525023e0838939020e00e40358ad702c205ac4ed80911cde1ccc0478a86812305ac28281331cde024454241338cfe1a5c0c980890a9608147778abb083204cc95f902b2755064e7378733011e29fa0b5c05914dd041e08389a5020e05ac616892082d7041c02c8952820f05ac035816103260c042f1864d007211bc14986190e9e4324191854b020a041c08583212562141414a81f5042241541dd8a0c852b0c0433f86df234a307c42f8bed1822305435a84990b0e14742b74293860219fc86483230a96041419085cb079a19a20c9c2f702d60c04149832082d70a540b085e30c9a00e423780590536186459f89f516f6206440b8b1f0e9e1d4c33d940301121bcc18f83e91b4a0f940c982dd05be0efc0b5858b0db90c7e0ec850516dd0a6e02c89ef00d6085c86283270642152c082866523ae174a14ac06b00b22d6c02c8039052a08148b7809113d10a5602c821723ee45bc1ce8b108337157495f41338c3e12ea048c08f0e6501ae099806b13b22b5c02c8a6d007239bc540839d250a14140b9408f80820f2c1e483f880d704cc02c806b12a2265c616891e80d704cc0b085e30c9a00e42378059011e18646388a33169a1d4c04483010d960c8c085870b00d64694699837b17ed023e09981610bc600e402c8295011e1c248d2819a811f500c23789ed16762c5c5a88809100e085c04492b905360b7416f8eef04d609bc16d8427083a1c2c978808f1a5a34cc12c8090852b04cc0b082f705261c2402c89ed16762d4455d8271073a2c12149c20f04050816107826c84070dec13441cb8a9e2b42099c1cb250a153c09980388397072c0b0805904061c2402c81610396080c942854f040a0a4c10b91a512ed0a4e8d28918840b00e41ef85051f85080e4a7895912ba3eac48b41cb9bee043402c8a2516b5066e503821717ed05ce54881631585058627d8038826714145684039807204cc0208122826704cc01c80590d1e0e7c0b04133807201040b98123845e176c339840a81170c3c20540398116080c09981230336072c02c868f0072010456286710a42148c37685da826704cc1018aa6826704cc1d7820300b204cc04582050746048c1e88b351666192458142058116080c0918059040a0a54303831e82670a4c1a78293040604ca102c123040a3172149c29301160d4c1e8cac50ce235c21e6c5190a850d4e02c820316550a4e14986070406022c02c8c5d063f2cc415fc3011ea6146456242938406022c09180591666318c50e898506020a541498c2f057e152c191810525623144236849908323e9a15fc203024601648648b32852701640918203063e0a52101c60f0c2e048c673808b0526047c04582930246010415f8ee9047e080c1a9854b18b216721a9c23f1dd2183c02c804118b200cc08d8243002210648648b8116823b9c5b442bf8c1e185409182be85270a4c1a98172857f01645bc8eed07990a4e0458173057e08fc14942bf82e6183c091831f057e11f42a989bb14a64b7464342bf811605cc09190c9057d0c7e375808a857f)) (q (ReplayFast.packedGroup 6 0x1645ad8c0500be0e7c5dd41e180760e942f1806b00b22d84605805f073e2efa0d8c06b2231065e13e820c832710647c7416396b2153c5a340af820a4aba04cd0cb219100ee01d8099015e4a7c37a40af807600e404c84370bb216d4080820f00d613e4745819700b202bc305816315ae27847168f3f14522a241ce8a9a82c71c244ad8b4f05ba1b1a057c20f015e2b5c53c8acb128a38b457693310a9e1d94545839d153d02be057899d137e3afc4af40af8e122dd45a9854f0d8d0266035803b007202640c98163007210e40d880af15ae385c16684b2836300e4166805900722d7c3058e1721a203a20b1c03900d600ec04c8193032e058c4f28abd128a1c3c7d641938872147c1f5932f1aa5058e0358039087201645b080af860203dc19040998132058c057805914de2b5c316865505b62b5c33d92cb076618b475686d11525058e05780990c16065c01d867b02c6064c86493290e1226a4107862d2596195475683c305b645640d8820312dd06c629884bf1319064e1808dbd0e12083c0c98cbf18ea28dc39e92dc832718b496586551d5a0ecc16d86d117e5058e02c80af0132065c4a980590cf62d7c02c862d259619541d982db032627b45148162832736f46d5866513de0a3479f41638da22c5a057c0af02c619fc73e8ac082c70c0433f90c90e124ca42a5820f020a4694009837b04ca48fc0ac40af80b229bc04c860b007601645a38953015e153c5ac40af8e861b1c20c820f141e2d7204cc03900b201ac0cb803b013213cc5b08ad921921c2410789ab0a961a3c6fb8a3918ee4b7420c8a0f0bba123434686732295026638581b523a202640578acb1d7e2bb2057d0c927e61c2410790c91bee28e46628c7719664b74044816308322ff4507837b1c623a8204cca7916ea07dc5a9403b807201640c98611013202bc5ad8ad32192152c01d40af8132065c0c98611007201640d88ad714ea2adc0578f5d0976161424c83eb15bd06c604c8213007213cc0c9861100d601645ad8ac52652147c08284a30832121414581e10361084e04c81930c2201ac01c8d5307d608546694099832e064c30880590132084c4ef8ad714ea19fc31692cb145219541d98a9905b61b42109c0990326184402c8b5b2652041401c856100d603540f790ac832708640c9806b007210d402c867b16c22b6467083010e122fbc1094219832601ac33d8197007208644f28ad7157a2bd44a292dd0112173425d8abb0e1e187c94e83ea843301ac0cb819300b219ec01c821921924ca4384854b020a4ac411485cd19c108a61148c2d14c228ac7738a4c8453324411f89c6843327ec5be895f16862e1c10b8089157612ec30f84990d522dac2c283ea832701ac0cb8039032613e404c4193832608644f28abd15ea08a4565421986021c2410c82170b9a24ac7c78a38832701645be805913f6064c4af8641168508fe96e8a5a807718cc01d42298c82251210cccbb1b7a271a0cbc3a7032d085666f8c7d1a96332a0fbce1112bd02660358099250907d621c8da2836301ac3478c95097201ac0d880590aaa0b2c3088c25234a2e0a0eac61119b906c602c86070c16075457a4197836201640cb822b1b463c5c1d0821105b601ac0fb81f484230abc861826283ef016420d860b1c3107d603583e3180e182c60541e18cda19c481641db808219b485780c483af09240b341d5984246945be41b19f2a065e03580d4832701645a986111699035602c80d50c22302c5b091a515b103565698c05234a2d6a04cd0cb0c2248c2035c03909f601ac179809901aa016402081970326098c86182d7055e095400e8d36832f01740354099807213ec03583af00d600e428480d5008202640c9c229030b08740b3c0c502c32b242ae81db051d0266179826300ba09242fb81b10a560262098ce5719a5035603583a101a9040e0bc858081ab01ac1d3803900d6141402c867b00ba18a434b80d50d55023e075857e8117040c66a406b8072022c047806b00824a2c21c823f0ce204c4315406b8072141404583ad00d503a6666858719a901ae04583a300b201ac33d81d5250a035435581670c62179c56b905503c206145b9408f8072141404580e900d64a140ea83a302c219ec01c81f7011e1b9c3038c07075a065a047c059011e06460c88b56811f016404740e981160eb404580390a0a0e8c035867b0752058494280590d56059c30386310bce03a45bd416785ba065c14a416180b2124c085c6070835022e0c9803901161c6401c8509011607540b981d50072022c27d92850216058402c860702ce0ae415f8a9882c300e4035808b09f64a140ea810b032e058460e419782c64694574416180d60a4c54d410b80d601640858607057225644fa8b6f167e1ce440c881714ea2c7c7e78cfd1b52076480283bf2806133c6a483e90dee42ea085c8cb16f229dc5908b41170227dc5b8881d12b60614a018089042e06cc0ec83bf077a0a640cb8eef05be169c137810b083a162489f408f96e2181c5b7408b85360e7c01c806b03aa4a140b082e501160a6c020809500b2023c009816787763ab431885e701d3415456b408f81d207d40478b4b16a22cec0c28cfd1dfe16147bb8f3a811f153c047881516e629cc4ab881313e633f47e78dab2626085410881670376133c24b83bd03ae44fa045c041012a) (q (ReplayFast.packedGroup 6 0x3bf210cc3ab028a08bc1cf83a50076083c15a84a3077211c4309841d1d9a0862251c3ab028a08bc1cf821f074a35cc1168333041e004420c84308927273c4b5897b24a224b2218c03b19c610762ea81ad09990b1e5e6827114b906b67778308810f021c249847d084610c20a2c50d1ae6051419a8673035a051419a82ff0a1a35cc02f82c701da19bc1cf83a500760f5420e869f094510760439383083a1a842e142c7873e0e9401d83ab053e4eec15a83b908e24e0c309844326b60b1c149448da706124c2468dcc828b0e941cf83d5028a04a401d80ed0a3648dc498856702264e0c847451b828a0e7c09481050a1a0e941d6841b0b96106417280d90a3a14dc28d9281199a39ac66545dd9e6213222e5c3ad07560494286800d099213641f882688b87021c249829308f905161d2839f053e04a41ea89310ace4eec15a81050289116e9c780ff08b502564949283012a242a2a9c5531751168620f90468b3b407c7e382911d45160e3238582828b0514826458b81963c222c1c07d07aa24443e6884f12264e0c96b455599ba4c4c66f455397e22d145168e15193114d629a8bd08aa34254843847b1c1d153e498856720f614c4812453594be34747378b848a67331c3188cc28a63108c14d452fa6964d6468e429b998e0a6c5da451d8a3a0a567188e328433108c663406b852a078403590fd043114b62f385e51fd50c362e1830d0bf514ae83f85cd1f9511c65e68b7f08e22972291c5390a5e14ca28ecc9f0d5d144e2ea8496814b02941e08b07172114262ff800504cd13ce2b2916c8837124c23e808708361074211934a89df108c23644e18006044c07690a2895700ec23b44a3800613ba23bc5671262164c9de908a828b124c23e848d0289107e23b841f1979127e30a860908ee3a8c64b8a5f0112273214ac29519890d4e9888352892f2f3468d8c23260e3452184c49300760c22246d3830aa211f223fc2b5007611dc67693590c26134c1a98c2b1c2a2e2a23ed365076e0eec582446d931e14da0eac26903aa09921f5c03b27060fac1dc4309979a2dfc68c830908d90aae15582c51b3e32d45aa8cab05f62ed220fc41f0846324a23bc421084631e219fcb39067e2e9a238ce6f1a3111be5e0887b148d11b65e6931114b9110e2218a3a88b74ef42c98f731df23aa40c689ac8697033c1a542fd9d3e1aaa085c49302164e0a164c2c905f9110e6639311176910f683d8e090902423221bc0ed00764e0c08990528863124c2ea841d883618242494417818e02d417e440b931e14d21f5ce9f07d50fce7cb829d04cd0fae9658cec87a303641bc803287974ef41e543cd971627446808ed117a90f2e74f86ac879340dc2be43c3884a33221dcca651a422f547378b8a86c3296c5be87371a2d0d4e52e861314c90c7e2698bcc85bb09c44b542c5939233ec5e6836516fd0aae16e8b8884e70c7c5c442018cb6140c27882d9232e0aac066418b840211fc6f082c4800309cc9cf84751cc200041a9818b1d810d4e76984751da90d0e017844c86830a14106431f939e2f4c1b28cfe8633319424f430d8cda105a174c2e90bce17a483342e99fba17947f342c3858637242f28dd085cb013c22642c38bce2492160c2bb05860b0481442dd939e2f4c7688cfe85330a6422b911f0a290b36345917e8597136c1f842c588fe11c215fc4dd0b650ae612c8d948553000c83a429b84e228ea14cc0cb0e450a566e38cbe8527108c145cde90b9d09f69ab869284df0af4162918282eb238c094817484870f046e3423f86ee4aa20d6c30f061a177c2188443006505d621f817502e606b42a342298256046c315421996a62d3c9838b04842b09c41b042139a2e237468841e1940e2ff45fc861d171d07561648254839710fc2f04175a526238c2898d4e81f70c640ba4029805203ea0d8c1830879065e0178242830716fc37741738a42481a0b1c38102ad03ee00e80fa823b01dc35d4115a10a383423a907c81ab1b2425680c9259a1ba2060d0a70bfd02668da804f089d025606486ce811719d429185210a8a0cd2035c21516a501a605e84aa80bf19d4903830d023a01a42ca403b80260f5a01cc249032d004e02c80990c16004c5ae803900be00ec04a81e080bf016402f801302c64a1202fc5830077016404c861116b6004e02f803b002601ac06a405f8116004c02f809881170264009860b03a9004e00981150071004e060808b1f2a084c01d83a3219213840098bab1cde3292009c54f0a960e8c27081cb19ae2ee49948e15020a4fdc009408b8072022c08ac439244611b2045c0990c16030404590c8818300e4109803b02e6025674580590082030408a809482e7016410980990c1600e401d84f900820304082932915a90266035805916c2060c0d881730cfe01ac01c809925a6146456c830119c219a42e58320836300e40b9871d01330864035809882e7086401c803b0362157409483a506ee05cc072815c843301640358b6100d608640c1803b01ab0ea406a4219807213e401c805900d6060c01d804115b20c0499280c183d615840aa92e3012a006c0604215998a28e47378bb283070eb410981e100d6060a109c0390082080e117820306ee0cd408b8094840719cc186830f07e644520fbc2a925b1060e0c18ce083c300ec592803b03c2017e1d285e30c22) (ReplayFast.packedGroup 6 0x832059cf7f0d81025631790d8812307845fd4087852a436450093071469020e68c8c931a2a3bfc67d406f98d618c4633406d86ee0062035cc290ca6284202fcd770181016e124826280a7150c3369220805302541674019803208bc9dd82e4803300640358505003201ac27d80290032021c1d283ad075616341cf80530076411409b85350c62190c4e7405380d60064014858d0076014c17e83cb1d3e18a4356865b0b0a095c0484053873e00641d6858d010e00a401d82650492014c8f7805b066a19d417e83cb0c524e3c23c88f680b747bc1d6839f024a113c2e884090d820f2a029c01900d6099412483ab073e0e941d6858d043200ec2a982fd07963a7c31483790d5a161402d833500a611e42ca405b86f200ec08b81250066117422f830d0afa123c0af84bb092602245234029874a00642c6839f013d0066035805f0052016c1178123003213fc0a3405b80d600a496a805b074a0e7c02f8309056a0f54235806e80b70e941cf83d500d6017c01492d5075a0eac184803b0bc60ad4041832b035a3df405f90f1242e01b427f802b081e118c133841f043217b43598ea31c06407c83c8fe920fe069c06884d100b5020e1d2839f07aa01ac02f802925aa0ad41d683ab0612020c19a82b109fe09a416d803b056a0f5420f844704323a8c701859d1dea0a04508818f07d1020e196833304ca01b4037c145017d01b62fc80fc8053020c91b806f075a017c1d2839f053e106c1ea806b0d3e19bc0148335045a19e433686a50a960c7403682db05da0be48b380b301ae113406c86d681af132434e80d703a60f9c2d48bdc81af054c92481cd0afa035a059c50f2276406437f84d90166060406bc6d5021501be1cf806b01061a7c3378029066a0eac7be822d074a0eb414f923700be106c35283d5058a01b417682f904ae459c06b8115251e113406c806f0cb20cec2a881a7037e0aac29680e88557420c23d8e0a837f42148138e0d1d563fc426a82bb00ad045605f92bb0991035e2239215017f06fc08a4029874a0e7c1d683ab01060a7c91b805f083601ac34f86790d4a0f541998125029a12f40ea8265012e00c401490c3242e41440df8a150b3a4ccc2aa85cd0a563f247c18db30bca135406b4083874a0e7c1d5805f075a00ec05f827d07aa0c2423882b501060c3c107822d1efa0aac06c844d0a9d0c3e1d5839f066a0bfc2374309891a0ad205fc05f074a0e7c1ea809f017e048c1bc84aa817f0c241d2839f0756017c04f80bf05690c261d583ad074a0e7c035805f0666027c092808307aa2c9401d8471061212c406c847686130cfc17e854f0c524f4c32d42e598b2075205fc03b08e2411429a84232699027e01d938281070e7c041827d074a017c15a844707aa00ec9c1841f1c0641f424185670879020e02f8333024a051c04183ad0756049404f810500be0e941cf83d5088e0ad405f803b0612107c24f852e81070ccc082805f074a0e7c1ea83ab164a099401d833f088e317c9c1841f1c0641f480f84830a720a6a02fc06b0106084c27f805e8427157c352405f874a04a413e808302e60eb4109868d058a022c02f83350cee087c2e342c5a636033c0a942138252020c058817300d60e941cf83d507560eb490b803b27060d2c045805f066a0d1c2f785088163175c1094083825209f41d583ad073e0e9405883730116020c2a1855f270a4d0c1ea803b012a4e0c22d40b182520e941098549016202ec98d86bd02a509f611785db0ce60cd210cc9cb097a02720dfc1bf1c0611ec83b41bf890211cc70241ad845e051627f8446810f04a42ae815d02b206fc079406b80d61634043413780764e0c88e853482173be47d08f730dc2382a05fc3f508fa042c13e9382810f0e941d5839f07d501ae03592d5010d02f69cc873e810f021c1d2839f07aa10da043c39f053e021c59282b4810f0e9401d829f07560eb41cf8087041e08bc1168219017e02f420c844d01b206b413940bd874a0e7c1d683ab053e021c107822f043202fc11680bd001d02fe01d841f086102f604383a5073e0eac035829f017a0eb4107822f0432123c05f84d90666051487880d90a02151409b8508817f00ec13982c5017e14c49314219874a0e7c1d5806b053e02f404140bf80764e0c20e8d190cba346a05ec03b017a02fc2c14087874a0a7c1cf803b27060eac1d693bb0432021c20c8f8905ca0cd433a82ff061e4e3c13982c526b20d4c18f42e5888e10641d6839f05ca036413982c526b2184c1e64087a7760a7c10c83a5073e00ec9c183ab075a0c641b083350cea0bfc187938f04e60b14221935b1b36021c4e8436186320a7c10c83a5073e00ec9c183d527760a7c1d583ad024a003426485a0863301fc18c83350cde19cc9fe84d900a61654206902c863301fc247821927760e9414f839f00760eac1d68105065a045c09282a306320d8406c8033049208349e9825e86c309cc162926309de0a6a18cc47f061108660358129066a19d462b42138116151a09bc24d019a04e409b4145a78a1364396815302ba49240a0936b0b5600bc7a140878c2a134c3098b8b06ca3402035c3a5073e0eac0a2820f0666087c117822d1ae6086414f83b9010e084c18c806b0a46152c352421387aa03b41b090530c5a2d6c1098c1e8633021c03584230d3e0c6496043b9818a))))) (q (q (q (ReplayFast.packedGroup 6 0x474474e400d8092003209ec13d03ca056a0bbc55f21d505d606380c90c9505ce7668ad682d70adc30d415d9d0617ac7574145a10a17ac7f8413b8aba10440b0413782f600ca094c51923d1049604484991d61048e2db921a822f0bdc800408783de0dec2b08086817b0dec0f78559017a20fa01cc5c50071035e00d80d6822b0e0410940178a42005a085c4e7222d0366001920280730c5c01c40d7817605da06ac37b03c503460a792ae817f0d3c1d840b5851e4aba059c31302a902c633882290a8d0266318871a812318f495892bf080e0352045c559107e18f48e14087817a16ca041c1c9019901b60ae83ff02b101ae5e082fb16c501a605a913080cf18ac2344061819212b2014c04903ed008681a868519d10066523808919010046073850e80070e7c00183a506ee01b4185868b049e1f9c1668067062a04f403483d905460b642fe40098ab64d7a001c00306ce01b2001c39f075a00641998019020a0024001806d07560c2c1b180d1002200840c78117024a008c1e8824701ae19ac0b94023881632a2010c4ff00210066004801100060e94036830b06c6034494a827d043e08b40a2811509fe063c00c83d108ba02cc091835705da080200cd3bd0b460b52004c129000601b41b180110162106427f806d01a200440ba800306c604ec020852f1205000e06883a50756006401180ed00da0c2c1b183ab002203441d2800301b2045c092800900660a1c03487cd109e21bc4898e211221000e014802100da008c068811307560e941858363002201840048287000613e49de825a8007125c08980ed000614bc7c09033053646f43558423070e2e9a010c06d0046034408983ab06160d8c00883a50042036408b81250e06002401987cd10de4364489402180da00a4011810501a20eac1d281170e06008433585df083211b40488087199100a60948023874a01b41d5836301a24a5400cc20f045e044c0358019237a203a010c0d100ce0c2c1d2822f0e06008431589110f9a243443790e3122500860d385de80332f445e68d3917a900461d6839f06ee008400880190d1213ca008c08b020a03440108011074a0ddc00c830b00520864011820f043e08bc11682810a0a0262011c0d100220ddc00c830b011600a410c8021074a035c1238083021619c403380bf01321414011410b8d823dfc33b4083a1c2176c2168671021500a606883ab01160044336866b0d82123c0858407222a00a40418ce91f9e331c4e78f931931042e36084ad216a0324966857c8117008400883a506ee006418580d1252a083c10f822f045a05ac14a8505028a042c1bc835d011611a2085c37700324a541d280d1041e08bc008802102d60a540a285050cda042c1ab92490afa07341e4410b8cf219b41bb8019252a0044116821f074a0ecc09b80c70196042c01784ad233a15ea085c6790cda05f48ce857c8167492409f83c881330de422e80b308d100861bb802127360062045d24924310086068801106ee0064014808b004202640f08117020a0344014837700320044045802100ce0c2c1d2810b048e092c09b81ad06b6492490c84690cee363445c41ad8496091c082866d06aa1b042cc80330952192c010844709c24174299865b097a1acc28781e51ad2056a085c3770032034400880290116008422384e103c20e9406b866d0d8216640858357249204f42be825f09c61aca085c1ad02150786068837700320044014808b00424a5404cc20f013106b617693f881330784671408b80ce0c2c117823f022e0ad414f9238805300441bb8019061604a411f80288107346468a826111cd00461bb80192736004408283a5075603441638083041e08bc14082bb0405020e06883ab074a06b410180830a0a4ef467491bd19fa022c3564083874a03441bb80190756004416381ad01060c2c07681130132417415882ab0ca102661018113013219e480182650016141c1644203858a020c2978c4b0c12273464b92dd14bd06b606883ab041a080c1638011035a4382163c12900210b160418c4b08423202045cc29076e2f4a008c37700324e6c1bb8019252a08bc10780d10116004416282bb8a0a4ef415d831b19fa33b2162c20f0576008620f802080230ddc00c929501a20eac106822f045a087c107801108320aee0f0808281170ddc00c9295045e083c1d280d101160a5614a849681170e94068837700320eac94a822f041a08b410f820f0022022c0b084190006144a140c281092d0ad616985df00f618aa14fc66d0cd6177c36090a50ba10a06140829e85630f0c64d42ab8636325430283c2853f174c33185b70a6e330a14ac1e105030c6c69c8d2119361ac46644261858e3462014c16b0a3e00a495740239172243444f89030046244a10cc0d514b21b22106c9110f42213c3e6889f11e223a20f0c5d31dde16dc68e41bf876a280a035cc2b184601ac61340479e2a011c00641ad809e051a0d3d1b50a5105ce7528340827704a494a821f02e6019c1d6830b074a03142a2813b23ce140c6b38152831f13ec49841458496446c0d0413780d21174085412382760c543018f6e81af0c2c1ae919b01ad045601585d709f61132085cee11d3615f202cc0590d29035e1858359074a0e7c8c8825e8013091c130841727a64644004820c81a301b4060c05907ad02fe23482471c5e) (ReplayFast.packedGroup 6 0xfec1d88673073502ce62c84ff069e2bcc00180070392073c0e683b1073619cc05985d8815b31641a78af3012e000c1af8ee9238602ec0e481cf01b102765f384ff069e027462c85ab095e001c9dd934f23e600ec05a91c3039a02b206cc2af076102ce1898156815b08c4001822f0165025e17b91c3039e0352047c1750cb5019e3188ad6809b0b1453d40078b6216bc05684ff0a0a3f7c04b804d011e001c16c814307da019c06e80ad01b20e849a840d980820f5c05ac0410f9a1e84488889f024a23a2047c4ff1fbe0134033839109ee02b432d80e30082097401d8244809b13fc285850509ee025c02681eb03de023c0018c59069e2bcc1d88add096a3a044fc408f83ca13dc0568067041e00ec047865b000603c4359408f815a00ec0f28067041e000c04780f10c01023e27f8505012e000c056803b19d213fc033820f011e1c245c48b6d1dfe2d12026c4ff0a0a025c05a80670a0a01349a782590e250136033825d0a0a02d40f281eb07ee019c19784ff015a083c32d849d06de00ec6748c59069e08c411783b1011e01340bf839521fe03f415d40b5829607940f583f700ce0cbc28284ff1fbe19b4337866b0af6150c2ec83fb21fe196c0bf85f5073608ac1d840ad8b621efa033c0670ac64aca033c00300cd01be03786a880cf13fc2d785b10a0a019c04bc1b927ad019e0f5806703ca13fc28280ad02fe006c0a3408f957e0bd4572406780764eec0f5804d0b5e13dc27f808f051215f2026c4ff19da07bc6748c0d190218c42dd86811dfe1aac31183b3076e30d41358add178501265e48fc0804b0ba4201400d8746025c0068413004a0e841cf8067046e08ec05a839d04120f1c06c804d009201443c984ff09f634a42c290f10ace24c40c58331061d02d60fe8af2801b025c1d08067004a0e7c11b84ff09e2003428f82e4812f00941d0839f00ce08dc0758455001b13ec785800d0991019e03393391eee087a033c3a1004a0884579823100ce12dc22e406783060094118859909da087c0bd812e804b00942ed85e11eda19c4339866b0b821664033817b1911009605a809709fe0de410582ed067613c40bc8225004a15fa105c097016a13fc1bc865b0416089419d82d704c508960bc8f8d0205082e28182ef05b215fc0bc833a81a309845bf40b5812e0e7c03f84a701d615e410480b5003a0344157420981d619bc097c39b01a3073c18640c7939e2b5c6de8cc6816b0e7c0758793098213ec27f803b0b0a129c03f80b5018d025e1cb8096818f24c42d18cda812f13fc1d083a3012e129c18584130b0a2bcc13f829d094a01f427d84c309820cec9878679018e4aac81e40c795e609fc1058209005a007414e807d0db2196c2c2841307a608940e6839f0cee031c0978541022a034413240c7818e1efc2a5869b0936168c4d1430f8b462602063d3030d19025e1cb85810a3e149404b84c909fe13ec278844d003a031a04bc3a107460e5c2818097003a13fc27880c78afe4e1c063859a861b13fc2f9430b800603aa01ac62d00690c261ce912085fb000c53742f59dfe2b5a11bc031003e08da15cd2e705710bae343934f27761a7c0fc80512419068617e8caf05d60e0417a8a3103421a7a17ec7b105d50bd617e8bf5073a2eb465882f516960f040018ac306024c4217ec2fd19660bd45a583bb0d0645f435582db1b750bf617082f522fa2d2a17ad39b05d700ec65a41a1874e1a245a5868117ea0eec46e8cb3266601720b9c11105ae06820a4c14902e50b961f7859285ab11ec04640358b7200d2169c505028508361b4820c859f3a2c0a142799d1609e2140c3b7050109de6b082771b550b3624784b88593126432e40b18162050a163cdeb0c450b164b0810d16a90aee3848b291b56253215cc17d15ed0ade01d8b8a856b15a42c942b1992e48ec64d41ad835a279a054c5bd0d0e0ae2046c2c501522f640468c4305623cbc10782b485630ac46228c490c5e0adc15d8a15188e0e8c2dd837117390aee1d782b7856e30cc1588c4518920aec74b8c4a857702a41288bd8856f25fc624810d01522f641588c4526522cac74b836d189502a61588c4501520ac487a86ab07760adc59540a98c62311a046c2bb173a12541588c4521ea0aec5ce82c7015231240468a1481530edc054408d85623114163808d18964e6c02e893516550b1e5ec82bb173a0e9c24a8a1485770e8415d8a14858b000c55342bb842e0ad615a82b781824e6c62542b58e122caa158c7b10076312a0bbc38102ed0abe276839a855725ac8c5897a81a3159c0688592853f08d42a342959bf637fc2b58d84850f00ec9de42818c5a1974357856b057909f610785d284c3085c0018a7a81fb03f40c5425b80360d0a125c02d003608da122c6b7122102c621c80b10bb1088e2e082230bbd08ce3388233018908fe19c82ae845f156435c80c508661502056c56d015a315a0d8c097003601240d8422d88724cba114c4a1139609a2087d28b021e3ba433e421f98b23db437842198d164d3c1278712841b16f4782824f26e613a410682eb0c8d083612785bd0d1609149b987111fe9080e37d80b083ef18340de41e3846e49ac4c841e1939e043466341ad947604344964035a6b200d431041a78bba14320c7c4230a4505f6580860515f9056e127877f079e0bdc17582f508c2)) (q (ReplayFast.packedGroup 6 0x12cc356407d87460c4a013c381004d01be229806e804f316400982ed2736012c12a82f70d3e19bc335809d0bb2084c01385d10136087c37c807b00fa02ec24e839b0282029479384e51041026e0008c5900260bdc9cd84530d3e19ac04e85d90426009c0f985d10cda0bb4025825505f20d3c34785c90c9a026c09c857b00df052c002855101be03a4037414b8daa052a09cc0130d3e19ac000800305ee4e6c2ec8213004e07cc05283a30626054c89d814080df382c23d9090804f1a942b2869f0cd6176487f802700260bb419d813903a203d40a940138f7e004c244865b09be4f349a7806e802734fc1c08267002609a20a5cea91c1609d484841458396159a054c0a9028a03046744145a73602a2097cead272a135c1dd830107c60f94384910101b606bc09740a9828a301c5ae83bb00062b541f183e501b602a20a2c14706da2d740a28ce4828f00ec6744145874e0e745208e6f1779037e2968144805300a406f93150bc104de0af82ff0735031e12b86590049001e00380c68153001c054412f800e4e92092c0070f01005600380148207001c39040fd8b8a3652057c54d0525020e001916f15c901de6e78e230bd638d203ac4dd010501ce4e8862d139d01c655f89470112279a003c03b000601c4003811511ad01c6038810300ea01cc93487b880eb01cc00180af00ea03f4568407591ae0e04039807100ee01d408a87bf0d3e30b40d0854b0cd635bc8a488ea80ef49a40384075a7362052039c1b711ad01c605780710ee64e6c46b4071815e000c3b781030ed61c2403b8075041e085c3c785db1b6a1e5a003c0af000e01cc038877b0faa49d442a4103800e01cc03a83a102060e84003812500e601d409792ad07561f52097c3ab0fa104961d0807700ea23bc0929263107504961d0812511de211c0038829025e00049348bb8824b01dc03a9291024904be057800700e601d43bb92ad0ef5049600383a100e601d4081c843255a219a057c007074620cc057807300ea0e32057c85b076e20ca003c00711ae22f4968855f00e601dc2b988a2800f02bc1ce80031066001c03b807511de1fac56b400780e601dc03a927115ae24dc7e78007119502be05783a90f3d02be05780030ff102be0398071074e1f2c93a88b7032a02bc20c807700e201d495c89011f4e10fc44e4101a2420ff207ed2690edd03c65bf8d0919f60bec5e640e38a3e470a05bc0b723310246304808c81170ea441f91c301163ccc04840dd800602ca06cc61119d1035e1b5815a81a345d40c49182818f0eec8be83e505c602a205fc5c504a502d647186e28073087401c402d805a035a059c03b160102b6013820081170ea40454007800e4d3c0e2843305d502ae086827681530c0475693950e12440426b81af2749001e343869f000e4eea053c62d15ad028e10b8a9c80df119c947872680971a1c34f91f3269e07e42438405038900f61db8c2a806327f40df8a10805f057475a402b841e085c0808cfa8047264c739402181a227f2003c18301510006282800109fe00ac01185810af6163c2c88599007a001c05192e3004200c4017801f0b7e3ba49c781470bb20e7c1ca86cd0c9e1acc32d85ab06ea18fc0b1868c8043000427f802b004615ec2c785910b02166401e846518b21acc32d85ab06ea0b5c0378021009643fc0c5404b98b2012c11e803280df0d7c09b80908043000427f802b0b32008c2bd85910b1e1acc1ba865b0c7e16ac051858500761efc010806e804739ec01140a389fe000401580a30002166427f800705ee4a9c1b4850b1fbe0ff4177857a8147000427f802b0b3200f401d939b01660c4484e8ce909ee3f7c2bd81030d0216143598097a556196a047c9e7147606b46b0404b8bc217642df86ec807b000427f8197000e141427b814327a200ac2bd80a70b0216ac0ef819f02a900ae28f9298804713fc47b4013a73605ca000c505012e00042ac866b0bb210642b1854b0076050c00189ad15b635bc6544001802600042ec84ff012e1564282809d089200ac87f90a50bb64a642b186770652050c17f836f04b200ec389924f19d2008433485bb018d004e04b84ff0a0a156400080070bb243fc00185db0ac60b4c36681531d0208ac11480070076126c4d64001812e158c2828143012e15642de85b50ac6152c003801300023a040a9800306de00ec9278021135a2b6c02a8df116a9004e04b814f09fe19cc2ac8505009648e42de80ab0146023c01180131c0241ac839906520b6133c01e4023812e04142ac85630a96008a000c0970ab213fc282804b028e19cc91c85bd015617042df92990ac6152c00380ad00660e6401d80b50002000c55840b5800230f44c58df71671000620a8001135902b62de80ab00821a6403c888f00021e82025d099012e158c282814300a23cbc04b85630b7a13fc028803b009616fc28285591d9e170400380ad02a63a041a7826504d20fcc0ea835105b62b7424d82aa815b025c2b184ff00a214142ac841900360dbc01d80a3253202b407f83a1003212fc64040ad807616f42e08673015a02ce00180be815b0e845798c0d07360ecc0d5911104c5027681885da812f023c00385b2803300644d6408f8a0a16ac8e1809702861a9495991f304ba023a04bd1c3039e072404b85ab18b2000c1a78af3013a02b40ba80b30cb6) (q (ReplayFast.packedGroup 6 0xd6061916e802f416482b856b1ecd0036077800d036e300a006c0ef008e302c9cd8b190d06000c5498017006a30146168a0900ba18a406386a9001a454200bcc09006a30140238c0b17d2024c5048017015203bc9cd805d16321a1431483a1018d005e0778687014a4d640f98016814b10942108bf3222e0232049c0ef01264e6c58c4093806a30140018c2d1525011e023808d0126300c01a8c050c2603bc0578bf302ee06f40544093836e03ba023c0ef006a30140498605008d024e07781bd008f024c054403581de011c5f480031526302401a897101563e5405240ab81de004c6058c090c5a02a477f80090b761a0435485851f9e0e8c2478b91025215ea01ac0ef0026302c0018a93006a02a40fb80ab011a28240858da303262fca01ac0ef27362c646fb80348157011c5f48089181203bc0098c0b00062a4c31681f7247a4c4c30e808d04d60ecc5c8810b17e636f409b9274808f000c54980ef10ba087c0c180f112e202ac5f9843f0dea351c2ab8da30a96011c9f287e5180503c60778c09075e02961d18a0917220c0c988939b014903be01d8c0c802f023430a8609181a1ec4054400f88323582005c00b0ab64d7433686a30702002e27c84351d6e0e4c093800b001e123c2ae85410a320e2400482870add002e21a85d70276088c2ae85410a3213e475b80ef0712005c14384fb0076002474f827301e216e4334857100161ab41c2807c81df3adc27c838900764ef421a8389001215741c981270a820e8428c91b7001d005e21a85d706de157478e819b0726049c08c84c50a82005c27e8f150aee091c338820705420ce412f40e986f6000495382f709be4e4c18486d281b3462c1468ed6810720fc0e6855926c500260418009180100d60bb8bf2801300240018ace801300d402a8035000e03640044035806a2d5a06fc60d011900d69cd800980760022015c7990135002600483af00062b940158c83006a33ec0048a4f042e0c8433285d308321084212808d1e3a32aa067c21708a102662108505011900d601a83a1006a02641a78d00813300d47ca8ce917860e9c9838c1281070ea4004403580120e8c0048bc3029633a49dd820f22de0eb4572402b801200ac68080e9178600d467d83af059e33fc527809919d100d60048035075e293a01ac0e902722f0a015c009005633ec1d783a319fe293c5e180cf2776083c041402b806a184c001808d15ca037c527802b1c5603a61d1800881bf0ebc0044035801203ec01a8cfe819f18746744009807600240db8cd08183063c046405988460232004c00300b2002449d8ad103b203bc060400980b2002406f801301d24e6c0678b6681d3037c9cd805901d201544aa40e981be0164074810d024a2d9402ac055025d049688481151e7503a602c932916ca07647399183132603a202cc059180103be9cd80df80b2037c01d8c1281bf037c01d8cf481bf00ec4db93bd00ed03069a28a70801301646008009018226840ec8da5176d03060018ad100b200245dc8c0f04de26ba004c0c1001233cc02c8c0f0006001c56840cf82624e52060c0c1001201647ce8c0080130304004805916362d945b581ff01bd03060048955000624ec02c8973000e26d2004c0c100124e6c4db40098182333c00483a12736293a004c0590006002456881ff1529002602c80ef0012033a077cc1303fe33d2067c1fb019e07fc0d0810d1f0a4d7a067c05918222fcc0868dab1f1e358c10784190a9613aa004c05900c6406c051861317e6304c004808c80b3033c092867b00b203ba092c3a7073a0494674814b949e2f0c04c8cfe8273000c24a8ae4824b293c1ce8bc300062b94092849519f504961ee8bc281f7000c5728063149d03be067803b074e293c5b68cff1cde0e745e140cf80062b3c07d80cf01de332a07dc937011a0dfc98c81f7015103be1288c9d126e02342118f8f134103a658480df874227c206ccccb019f004c66740c7814a1aaa05dc03b1951027601d8cda8137181406c407d97aa18b45e940558d0216dc02a8ead26520eec94d83e522fa03bc31c8637024901e635390d8809301247e2400791ba001a03bc1d90b4d01be5e682171519012e26f872c805b18e409240138006004c00085f3009607cc0168175254d00b600981c3039e072406480bb009631641a7800115e601bc0c18f6d043e0abc2c9802d0762130c214406f8002143c008934880530b0c03b402781be0d12009c1f300260bdc001834f004e00a412e869f0e8a01bc006821f26020ec2037c0130052097434f866d27aa009a014c01318b20bb49cd804b04aa0e041324027809611ac013838120c64e6c0258c59070207540098001009603a423580c6804f316400982ed2736012c12a807d004e05bc0f9801305ee01f4013825d0d3e19b417c8001005215f40ce8d668053004c17b939b00fa009c12e809b0d3e19b462c82ed0096095417c834f0d1e00042e4864d005201e4037814d014a0e8c0f880cf01f6087a04dc1c124cd01e603c81a3036100a60098c5905da4e6c025825505ee0d3c34780010b921934014809b07aa0294037409b802601f401382f700020e8c37f407da566097435240278abe004c17b939b004e07cc1ea82ed02ca000c1c087930cd619e42ed85d9041e054c03e800d000600049cd83b301361c240c88b588137) (ReplayFast.packedGroup 6 0x17cc019806b04164e1490585d1014a4e1c093806f8b72000c0c285170ba501ae0bb913b027e17cc7ef80a501d23a7c04f81f30d5900ce0108177227617cc04093cd03b604fc74f8003008200cc105843309da08c40748041010205dc09f93bb245a08847ca828308661bb489d823b07b60e6c14780f902a6097404b4033800610642e4938524161744052812707420612010c13f0006020420c843f098213c427f820b024e16e49e68e9f03b60b9405280330ba601ac1d0823100423ce4006406b80d60272019c081279a076c21f820b024e16e4217804108320e9c1ce92a721b601bc01990af0cde09f47e8406f81020e741d3850309e207a400182f7087e049c20c811901aa0ecc056814b05fe082c2dc85d3262201ba09fc08102ee02840b681d5008210bc2bb824f0d164f3478685ff054618fc19d813f225d0756127868b00824f34389875f270a0a920b6c24f279a04aa018c0810062093c0ea403182da02049e6812b074600c2095c5ff0cb208f2018c17702da110404083a9279a3a7c0938041075e04ac00d800304720934018866d0ce214ec2fd84df023e079c89d80d282db0104001808103aa08e41278249018a05b433c8127075e0ea41d180318162082c2dc825704be2454018416d81020754124824f049a05dc001804102da0e8c9bc416d8162112c01984c702da0cea0ead3cd008202c404085ff0cb2082c093841926a63bba0bbc439001605dc040843b090a076c001820b09ea141420c81c11f1208ba0e0c127030b16e42e98ee704a505de21d808100820bcc0bb81d704c505de21d80410309048622881af022b04ec96e81388207057c13b4081822a051c09084190102040c21c820b00062b440bb83a703820ebc0cd826f07422ee20bbc00315a20ab40bd414384be0c82081c081022a051c090841901be0a340bb843f028606741a7819b010b4b740bd4081822a04840408085051a10fc4e2834f051a48b420c81d903aa040c0bc41d9a45a040c0d141d5828648b496e81570207446c95340858102045420c8439010a051c10585b70136000c08182010ba5040e001820b0b6e040c0c8894302f1040e10585b7040a174a042c081074e0032040c115028e165c20c8247000607e4245843b0872082c04d85b7010a040c25f85d30102083c0e682f301560842081c00b0355021610585b700160104042816b07be082c2db85d3043a0082042c3df0416174c12984bf00e2085c0c981d503b2442404285a707d20efc1de8589020507e608a828d087e06ac08a828d024227140a1834f048e106409b92dd03f1091e00183bb066e0f7c08a81470242165c123828d087e48b489d83db18b2095488d8026848f045421c820b00aa0712117c2e5014906de962858b0a2904ce1be813282fb03ec2a14121845e141421c8121036e082c04d8247037e000c105805502f9091e19b8086824308bc21c829b024208bc21c848b08760a6c2cb804102ce4d7c0a3821d848e0dbc132802504ce0874002429b8a0a06dc105809b056d08be0db8147051a037c000843f033e000406f84450082106411785a502fe047c149d2dd032d0a360a3809104150a2613985ce83c306bc00080990415029e05381e0811b11d404642878a9a023213fc613011900262be800884f315fc00442778b02002213ac591001109a6293800880eb01ec03a40b1802602c2078c5bd0d1603c20f0c127031e39bc0c58207024e09d40c7812704ee064410381e1041a09a213bc80f076e19849884275814e48f40a341d9832607640bc427388420232134d14d041509868038fff0ad63d6212fc3030602059212cc00d0396027416881c8806305cc181815b00620cf212bc18b031e04ec70a819084a706bc10b81b0848b06845f99109025108ee00080e507f2050c0f842318b0a11541434229813a01dc09b417182e20022112c09b0379088e031820a843f085c19391f508a1084e2f0820a808f09e4105402383b2008a01dc03b008d082e01d8ce280fb00ec03e406b807601aa037c03b00dd01c601d8070809b00ec0264073807601ca01ec03b0079008601d8020806300ec018401980760062047c03b011d06b601d81ac841300ec158420780762bfa0bec03b02f9080601d925e83ff00eca0041fd8076134a0fdc03b07c107e601d8986822700ec08941f780764eb20f9c03b1f5107ae01d889e83c300ec3fd41df80761e820eac03b0f8d074601d88d8839f00ec46941cd807633ba0e5c03b16c5072601d8bc0838b00ec56d41c380762e620e0c03b183506fe01d8c2a837300ec5a241b1807628b20d7c03b157d06ae01d8c80834700ec5f8419f8076326a0cec03b1915066e01d89c0832f00ec4e84193807624b20c8c03b1541063e01d8a8c831700ec53d418980762b320c1c03b147505fe01d8a6482f700ec52b4179807628420bbc03b1a1d05d601d8ba882e700ec501416f80762f520b2c03b1625058e01d8bb482bb00ec425415b807627f20abc03b12f5053e01d896a829700ec523413b8076279a09cc03b128d04de01d89ac826300ec4b041298076267a093c03b19d9049601d8a650c5a298a053c0a70165042e980800881f7147c00440f1862219da077c13d0115031e08280c3a55e0022057c29f0ced02ae1799002814b15ec0044093854e0022023c1ad05362bfc08682dd03c1)))) (q (q (ReplayFast.packedGroup 6 0xc05d812701023ab40e2801d074204340a5800f039500760018127008e00f400e83af0361007603e8031041600b4316801d0d621944107802a80fb011c1d78182806300b403e8047074600f401881af02ea07ac0d88281057a057c05f80ad1cf609da018c62d011e0edc32e86ab05921abc24786610b0a00c41c5408f87460ebc0b9407d81ee011e1d18047007a068c01681c3024e18b413890d70c4618948c38665091e1614018838e809f42dc0934047824e42dc016403d875e049c01e802d0296013c00e807d0b72011a03ec03d005a18b41b8404f824e18740a3403d8746070c011802d075e05cc170807d0ca900d60c48d5f018100b601180dd004606fc1d1816f007a05bc18183af1dae45bc7dd817e803b0e8c04f8023009e00b412f83af011e007401a82b6803b00b412f804f013e0ebc055801d02b502ae12f809f000e023e00e8178810318b40934035806a05fa027c02d004605bc0e1800702c900b60278023000602cc040818a8047000c0e2800d004600b48b7830301b2052a011c02307460722011c02301763e3c09b402d801a023c1d080db01c62ee40558165013e4e547569329253604bc8be83e50b12042401640ab874203cc10780aa81c7038c06dc3a1011e07dc1d78244811f0034001808f0312036c0c183a102c60ebc07c40db811e000c0c480010416008c067408f80060714006808f0706167c011864d076e03fc15e815f0242043408380da824314dc72c85190cbe467400440ff8002082c2cf864d030e45bc10b80db860636948c582bd1dae036c0d482b305ce4f3c0ee408f8002082c011808f07460ebc0b9800101fd023e01180031f1e11440a782170742023a07fc0cf041503de1d781788047003401d8023075e008c0a583a3083203cc1078217042503ce8b781c8804703cc05d80ff0832052c00180f700460712083c14f00de0c0c06c4023804604da07fc0d5017503de0018ad1033605ec80d8dab01ee082a079c00307420714079816301f309bc09440f387420724071c003038a460c08681fa81ab0004105850500b1008e086802280df45bc037832681a703ec2ae817d0a8210ac030c0610159033607f8276819309fc14540c5820a15740be40bf8ce209a41a492988173418c7b4856b20bd02b613b90b50011029e18e81b904a61c22007c7a504160c9c10783230cc20b1c148826b0e4a2b740af81950bc2003c09440978262001c0ab40878b0a09e2042d359024d018607a80ff00c24b32041ceef024d020687e812680eb02140ce406f829e04340b1406d801a0734775814a80d74374093405f80fe09da02ec18b07760642026c04d0b65016e170827f0cad014e059814705720252028c2170389013e0018190809b0afc3d1404b828e044c88e403b8006071201cc24102c100c60af8278804339bc0e4401f814e04ea00dc77500360ea400183a7035a0e7400f8127014e00ec00085750415007e00f839d075204340a7830303be006c00183a7035a049c01d8e6f262204d402683b3028e1b4424a82f7041a082a00fc39d00360ea400183a7031204a400f82db02c600c40c6802080630ea4001801b074e06b49d88126804306b401d8296803f000c00d818907520e740b183030da20ecc1d381ad003b4c44093401b907e041462b808301c500462dc85d326b209fc1004005810200440108005003a006c00f843b0882013c9e693c5008217c42ac82f10cda034c02585fa800b001404084330042010401880e70d72088402d40318022001421f8439010210cc01080410a22136c26f85ff04921ae2002c039041600c413f84850102008400580410832000c0288167017e09242ff8087000a4d4c0904051823e008201cc081041600c413f8485000607140208167017e076c01c8ac90067097c992403180620044040800b033e121420c81db006605fc96982928067004400180810166082c20c83a7037e114402a820f0f320ada018c20b002202040208003016600c49c2821b0546247415b803300aa0e9c0df4033802200c4020920b018a000c059820b04024572018c0110006082c01080810062080400180b3085e010435c855905e2092402981050a7a191475c82b6806310bc00880030166008404080410d721564124803900a63b7c0b74021802200c44e28021041500c6242843b0102076c018800b083206ac019822f1dce049a019c419059900c604084db09be17fc12780310102136c26f85ff00220104027853f03ae0142018c011138a082c01880c901e6020426d84df0bfe032405c8011008200cc0aa815900a210ec124837b02d607c2028c0410a1a092426240338022271410580318916008613f81cc802302040bb8031027e008400d844100a2013c9e6812b0022032427b84df028200cc02e8f8b02a5017637f8151044d00ce0aa806d06f61bfa008c08100424f34095824d009e04fc02080110a16033462b855903ca00cc9db81548067079477b401180421114105844100623c5c0bb8081008244ec00885f30066007c00d801d047e01741d093d88067000c20c81c101f6029424781210972094a010c02100623c5c0bb8003010210649e681db0066142c000820b270a482c2e8812700be0e840c28277014a01d4126810680bf049c07f805f00de09da019c081279a076c01080311e2e05dc20c913b245a) (ReplayFast.packedGroup 6 0x7e00d801f001e001407d8021005605c410185da8057006c00e800f01f6024c13b928310c5007e007801b01f6001400f843310c5007e007801b01f6007400f817d005605c4085827709c616b40d292ef18ae1162015c00f000a006c07d80210dd9007e007801b01f6007c010c07b00bd007e007811b0dda001200dc0050036007c00081f30082003c00280b1000208a200fc14b009e073200dc14b003e006c0e68095028d006e00d8005000207cc1d18228803f07142f1801d003600140d5812f039603c428c806b0022052c00281f3000201b403c81cc803b0184002401b83920044002800f076e07440e2806d009a02c409b40058006006c00283a30416052c0e481c500a245ba002c03300420ef41df801b0416001400e81cf0356052c09b801f0006071410b9403019e06cc190842701320b7c333830503e612442b740218042006e01d83af00ca018a002c03900360e840078005003a034a00dc00f01f60014969801b000a14140a5820b001e03ec8ed8003001e03ec0028033003a082c09c805d00e20314739401b803600ac01cc00f01f64b4c002401b807202741d7800f000a03ec997842b104e0e8400e801a8073167c10580110742003c07d800503a20114969803904b204da002c01d0356019c00e81ab000a0e8c10580530b9a01a41d78003097e07240a581c50522484a002c20b00a6083c146827f000a004402d83a1039a04dc796825880d3019403483a300b600740d54067841609cc0414065874201a202ec06715a1016e1058273003a011a029c01d041601740d5400580ca003c008805b00a6027c14680a1000a3bea032c03300b60edc00e820b024e16e4029828902e9016e007811f00a6000c0e281c9006609bc0fd802080a7000c1d083a3003a014c02d81af03c2045202dc20b00b60e8400e8065014e09cc06740658416016c0078223051a02848ed405b8742052a029c05307420e8c015c14b003f00cc015801e80a7000c032803300b601bc1db8053003e01340c9405b8066082c09d805b016501be00e820b02e605d40fe8273273901960e283af026e00cc00e820b04de05d40fe805d84e6021200ec011001a017409b801d00ca07cc03b809c80d300cc1db81c880cb000c00780650742071407d820b23b6052a033c00f23b605ea032c1c9002201941db800c80cb004402e801d001a04dc884809c80c70e840198137009a072200ec4ff039a003c005820b04fe007202ec03b075e082c1d181c9092a052a029c11f001d013606883e4806700440064031878a003a015c00300220ecc105802b032e04e41db8063012e053c7fb809a8057082c01580a3039900ae1db8011076601740c78ff700a500860a58011001a04dc105800f221202740018559043e071200fc011039a3bac006401da156049a008c39d001e00740088559107e09d4045401d801e00441bd855903de02f409e804c802300ac0088031013a0bec0e54011801e00441ce802b000607142ae803302f900461ce802b00420074001800f074e0ea40328127003e097c0338419087e00441054067801e049c07d80c3020a0c9408c820f019a071c247820b2252085c092406580421432023c019097d00f603a819a80570e741b4803d003a0084007804701f60904345850d1aa606d40348ac90056024c07a807f09b21a749668199025a4dc4985823507fa1224057834d26e5011e1b48021007a00740f982b50a1a035c0209072807b0074010800f001635cc10683a70416052c010800f0006071410b800b029245bc0fe4021803a000c00783a700422bac005803d0d16045c12780a1046e03f40f1403d80420074007839d15d6082c01e8003038a085c0a14021803a0bdc01083690efd00861ce81270752000c023820b007a06ac0e28217004205943b181308043049c010803c808f003c00e90d1043203a201ec3a7029500761d3814b00ca00f400e82f7001e011c953849d26f6043c9c940658006011c00e8147024e082c00786810c621aa410a8231039100f6007801d074e049c00184fb016a082c14681c5191e052a00ec39d06f6003c0768113007a157400e82a900c302d4007403d807a00760238113001e051c340850d03da0074069403d828e003c37a803d0415011e007837b0ab202f41ce80ee808b051c11281cc807b01940e6403582fe067c0448196805703ec052401d83e61aa200dc0fb00c1003e007839d0056000c00d864d003a007a015c00f005600c61ce81c8805700ac18180bb1b7a04da016c1470047037c0de401b805a008c015801b041e01ba016c39d001d00ae1d4800e8037003c1ce802b00060624011800f039a0e9c7be8207005a000400d823704960ea406a8f0b0d9a3b92016c003001e0e9c0118127005a00ac0c7813b041e39bc01a818b0432082a015c02b005b051c001800f074e049c1038067247900ae001818f039a003c1d3813b0046083c093802b041613ec0ff8082805705a4737818a80470734136800e803b0e9c007c023001e073200ac28700b20322007c00d0046007405d800f0076049c015862d021a0c9c01683b7077a05746de8f8f28062be41638665008a1884200811d002a1bdc38f92eb0cc249d46a486a8805b1aac3308dbc8057049c0a78073076e0af4140865d0d5e057c2478086801f008c00e83a1001e064c0398a28801f)) (q (ReplayFast.packedGroup 4 0xff401f82cb07e200dc0c080cb09960a143c282790d3e19ac00c85db022202a40148ff91d8e15ac00d82d51eae179c7bd401b9ff2009c0dd8261005e0b0402b40198752000c003825b00860c1c9358255004a126c35f8048800b0004002800b0d12069c073810080171a7c000400588ae0ea413d80e10016439426d8181000a09e200ac0010f0a005200bc7750001005600a8017073a0004001836d15b22a0c054824305f9005e000800300262b4a00ac00f000224dc0008003000e1dd45688017002a2b0200bc00315b1003e000939b001d00461b68000801f00043c2813280173e942864005800a005a003c2510001001614a808d017100060018011001a001c1d081c9001607140028001076e4fd49dd804a80170744002800f000e07d40038005069e14340038005001e002ca02823327d208ac0a2400780060044006801d000a0064000800f003603ec00f81b1035e067c018800702ea28a477581b901e21a9c104401f805a007400280190002003c00d80fb045a007c0108035011200ac038402d800a0064000801f0326013c0cb402b8062001c0b9815b01e200b2010c019001e006c07d84bf08323bea00cc01b003a007c00780fb0356052c00c803d0336106404480c3097604142478103032900660078047003204dc20c80c71ce5) (q (ReplayFast.packedGroup 3 0x2a404893590246290c1d78d6f135100265ad800b0cda004c9ca8cd30b0a000c2c380a5001203ac0af91771775003e00a8b471942000c0078ac08033006c00b4015802a005a009c019002d001600281b68003004c000401da632000200dc565000100662b18000802f1a94000400d800a003200ac55f000100461c08000801f001402a8bf2800f4e6c000400580020df40008937073a003c000800525a216c41d481d3002a152c1ef8007021a16a47e140078002001c968854b0b520682007c001000a039496885b1001e145426d814d1a9a3bc416a8ef2800b003c00b80010752143422b8005098e13040088299074e) (ReplayFast.packedGroup 2 0x44003800d003a02a40018001000a2d84756863119d5001600c80228007004c00b801d0036003c00180a9001a00246708b5b0c5e0eec05b80052496414a004c0a900b202449a54003801a003c00e80170036000c0048059001602a4048935915ad002e00480170036003c02c801d0a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33822 : (runProg 6 (evenMask 217) (s33822,get4 s33822 0) p33822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h68 h76 h84 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,Z7622,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5225,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5617 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u116 116),(R (R (R Z6846 u28 28) u68 68) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z247,Z4494,Z7778,Z247⟩,⟨Z1070,Z5330,Z1070,Z1070⟩,⟨Z1834,(R (R Z5723 u43 43) u107 107),Z1834,Z1834⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6964,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4687,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5415,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2071 104),Z5835,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3471,Z7152,Z3471,Z3471⟩⟩,⟨⟨Z649,Z4995,Z649,Z649⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5499 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6767 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z4078,(R Z7397 u116 116),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4356 u117 117),Z7653,(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z5256,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,Z5640,Z1724,Z1724⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6866 u68 68),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4554 u43 43) u107 107),(R Z7815 u116 116),(R u7 Z304 7)⟩,⟨Z1105,Z5350,Z1105,Z1105⟩,⟨Z1895,(R (R Z5755 u43 43) u107 107),Z1895,Z1895⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7000 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4928 u43 43) u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5438,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),(R Z5869 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3545,(R Z7248 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z5021 u43 43) u107 107),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5526,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2461,(R Z6786 u68 68),Z2461,Z2461⟩,⟨Z4116,Z7458,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4404,Z7717,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z5280 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R (R Z5673 u43 43) u107 107),Z1756,Z1756⟩,⟨(R (R Z2872 u117 117) u127 127),Z6889,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4594 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5373 u43 43) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1951 104),Z5780,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3351,Z7060,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u107 107),Z4947,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5459,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6729 u68 68) u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3663,Z7298,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z739 71),Z5040,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1566 63),(R (R Z5557 u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),(R Z6807 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4236,(R Z7528 u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4448,(R Z7750 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5307 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨(R u57 Z2941 57),Z6924,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4632,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1197,Z5392,Z1197,Z1197⟩,⟨(R u71 Z2016 71),(R (R Z5804 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3413,(R Z7105 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z609,Z4964,Z609,Z609⟩,⟨Z1393,(R (R Z5478 u43 43) u107 107),Z1393,Z1393⟩,⟨(R u76 Z2286 76),(R Z6750 u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3868,Z7344,Z3868,Z3868⟩⟩,⟨⟨(R u76 Z785 76),Z5203,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1614,Z5593,Z1614,Z1614⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z6827 u68 68) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4278 u43 43) u107 107),(R Z7593 u28 28),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4331,Z7631,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5238 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6852 u68 68),Z2669,Z2669⟩⟩,⟨⟨Z267,Z4502,(R Z7785 u116 116),Z267⟩,⟨(R Z1075 u117 117),Z5335,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z1849 104),(R Z5734 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3048 121),Z6973,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z450,Z4700,Z450,Z450⟩,⟨(R u57 Z1248 57),Z5423,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2075 104),Z5841,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3491,(R Z7161 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z653,Z4999,Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5504 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2409 63),(R Z6772 u68 68),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨(R (R Z4086 u43 43) u107 107),Z7416,(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4371,Z7659,(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z5263,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1738,(R Z5648 u117 117),Z1738,Z1738⟩,⟨Z2825,(R Z6871 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4560,Z7822,(R u7 Z314 7)⟩,⟨Z1114,Z5355,Z1114,Z1114⟩,⟨Z1908,(R (R Z5759 u43 43) u107 107),Z1908,Z1908⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7006,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4933 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1316,Z5444,Z1316,Z1316⟩,⟨(R Z2131 u107 107),(R Z6716 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3550,(R Z7256 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5540,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6791 u68 68) u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4200,Z7470,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4412,(R Z7734 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z5287,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1760,(R (R Z5677 u43 43) u107 107),Z1760,Z1760⟩,⟨(R Z2876 u127 127),Z6893,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4602 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5378 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5786,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3357,(R Z7066 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z582 76),Z4952,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,Z5465,Z1375,Z1375⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6733 u68 68),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3754,Z7303,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),Z5045,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1581,Z5570,Z1581,Z1581⟩,⟨Z2560,(R Z6811 u68 68),Z2560,Z2560⟩,⟨Z4246,Z7532,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4456 u117 117),(R Z7755 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5315,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R Z1815 u107 107),(R Z5702 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6934,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨(R Z1207 u20 20),Z5398,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2022 71),(R (R Z5809 u43 43) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3425,Z7121,Z3425,Z3425⟩⟩,⟨⟨Z623,Z4973,Z623,Z623⟩,⟨(R u84 Z1425 84),Z5483,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2295,(R (R Z6754 u28 28) u68 68),Z2295,Z2295⟩,⟨Z3966,(R Z7355 u28 28),Z3966,Z3966⟩⟩,⟨⟨(R u76 Z796 76),Z5208,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5599 u43 43) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,(R Z6831 u68 68),Z2623,Z2623⟩,⟨Z4288,Z7597,Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4340,Z7642,(R u1 Z16 1)⟩,⟨Z869,Z5245,Z869,Z869⟩,⟨(R u65 Z1701 65),Z5626,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2677,(R Z6856 u68 68),Z2677,Z2677⟩⟩,⟨⟨Z271,(R (R Z4520 u43 43) u107 107),(R Z7794 u116 116),Z271⟩,⟨Z1082,Z5342,Z1082,Z1082⟩,⟨Z1873,Z5740,Z1873,Z1873⟩,⟨Z3079,Z6986,Z3079,Z3079⟩⟩,⟨⟨(R Z461 u12 12),(R Z4716 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5427 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2079 104),(R Z5853 u117 117),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3503,(R Z7178 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5007,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1475 94),(R (R Z5512 u43 43) u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2431,(R (R Z6777 u68 68) u116 116),Z2431,Z2431⟩,⟨Z4100,Z7437,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4386 u43 43) u107 107),Z7682,(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5270,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,Z5661,Z1744,Z1744⟩,⟨(R u63 Z2836 63),(R Z6880 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4572,(R Z7830 u116 116),(R u71 Z318 71)⟩,⟨Z1129,Z5361,Z1129,Z1129⟩,⟨(R Z1922 u117 117),(R Z5770 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3317,(R Z7025 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z493,Z4939,Z493,Z493⟩,⟨(R u94 Z1326 94),Z5448,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2151,(R Z6720 u68 68),Z2151,Z2151⟩,⟨Z3633,Z7274,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),Z5030,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1547 94),Z5546,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u104 Z2498 104),(R (R Z6796 u28 28) u68 68),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z4218 u43 43) u107 107),Z7494,(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4424,(R (R Z7739 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z954,Z5292,Z954,Z954⟩,⟨Z1764,Z5682,Z1764,Z1764⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6898,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4612 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5383 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R (R Z5794 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,Z7073,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z591 76),Z4956,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1384,(R Z5469 u117 117),Z1384,Z1384⟩,⟨Z2256,(R Z6741 u68 68),Z2256,Z2256⟩,⟨Z3795,Z7314,Z3795,Z3795⟩⟩,⟨⟨Z754,Z5054,Z754,Z754⟩,⟨Z1590,Z5579,Z1590,Z1590⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6817 u68 68),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4259,(R Z7562 u116 116),Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4472,(R Z7765 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5319,Z1032,Z1032⟩,⟨Z1820,Z5711,Z1820,Z1820⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4656,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z5403,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2059 104),Z5817,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3441,(R Z7130 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z632,(R (R Z4982 u43 43) u107 107),Z632,Z632⟩,⟨(R u84 Z1429 84),Z5489,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6758 u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4060,Z7363,Z4060,Z4060⟩⟩,⟨⟨Z808,Z5214,Z808,Z808⟩,⟨Z1638,Z5606,Z1638,Z1638⟩,⟨Z2655,(R (R Z6837 u68 68) u116 116),Z2655,Z2655⟩,⟨Z4296,(R Z7603 u116 116),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4347,(R Z7649 u28 28),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),Z5251,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R Z5634 u117 117),Z1712,Z1712⟩,⟨(R Z2689 u20 20),(R (R Z6861 u68 68) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z295,(R Z4540 u117 117),Z7799,Z295⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5346,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6995 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z470 76),Z4924,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R (R Z5434 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z5858 u117 117),Z2083,Z2083⟩,⟨Z3519,Z7195,Z3519,Z3519⟩⟩,⟨⟨Z679,Z5016,Z679,Z679⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨(R Z2451 u127 127),(R Z6782 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4108 u117 117),(R Z7449 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4396,(R Z7696 u28 28),(R u1 Z37 1)⟩,⟨Z917,Z5274,Z917,Z917⟩,⟨Z1752,(R Z5668 u117 117),Z1752,Z1752⟩,⟨(R u63 Z2843 63),Z6885,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4584,(R Z7842 u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5775 u117 117),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3322,(R Z7051 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4943 u43 43) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6724 u68 68),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3647,(R Z7288 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R (R Z5552 u43 43) u107 107),Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z6800 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4227,Z7513,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4434 u43 43) u107 107),(R Z7745 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),Z5298,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R u104 Z2914 104),(R Z6915 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4616 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5387 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5799 u43 43) u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3386,Z7078,Z3386,Z3386⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4960,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1389,(R (R Z5474 u43 43) u107 107),Z1389,Z1389⟩,⟨(R u76 Z2281 76),(R (R Z6746 u68 68) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3824,(R Z7330 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨(R Z1603 u127 127),(R (R Z5589 u43 43) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6822 u68 68),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z4266,Z7587,Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4484,Z7770,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5324,Z1046,Z1046⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨Z3018,Z6943,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4676,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),(R Z5408 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2067 104),(R Z5824 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3447,Z7142,Z3447,Z3447⟩⟩,⟨⟨Z641,(R Z4987 u117 117),Z641,Z641⟩,⟨(R u84 Z1435 84),Z5494,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z6763 u68 68),Z2336,Z2336⟩,⟨Z4068,(R Z7381 u116 116),Z4068,Z4068⟩⟩,⟨⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u94 Z1646 94),Z5612,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2659,(R (R Z6841 u28 28) u68 68),Z2659,Z2659⟩,⟨Z4307,Z7615,Z4307,Z4307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4324,Z7627,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5233,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R Z5618 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2664 u116 116),(R Z6848 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z261,Z4496,Z7779,Z261⟩,⟨(R Z1072 u117 117),(R (R Z5331 u43 43) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1838,Z5730,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6969 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5419,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2072 104),Z5838,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3472,Z7154,Z3472,Z3472⟩⟩,⟨⟨Z650,Z4996,Z650,Z650⟩,⟨Z1447,Z5500,Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R Z6768 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z4080,Z7402,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4360,Z7654,(R u65 Z26 65)⟩,⟨Z897,(R (R Z5259 u43 43) u107 107),Z897,Z897⟩,⟨Z1726,Z5641,Z1726,Z1726⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6867 u68 68) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4555 u43 43) u107 107),(R Z7817 u116 116),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),Z5352,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1897,(R (R Z5756 u43 43) u107 107),Z1897,Z1897⟩,⟨(R (R Z3121 u116 116) u122 122),Z7001,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z479 76),Z4930,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5439 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),(R Z6713 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3546,(R Z7251 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z5022 u43 43) u107 107),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5527,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6787 u68 68),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4192,(R Z7459 u116 116),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4407 u117 117),Z7722,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5281 u43 43) u107 107) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,(R (R Z5674 u43 43) u107 107),Z1757,Z1757⟩,⟨(R (R Z2873 u117 117) u127 127),Z6890,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4596 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1954 104),Z5781,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3352,Z7061,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z576 76),(R Z4948 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1369,Z5461,Z1369,Z1369⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6730 u68 68),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3666,Z7299,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z740 71),Z5042,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1571 63),Z5564,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2547 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4240 u117 117),(R (R Z7529 u28 28) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R Z7751 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5308 u117 117),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1803,(R Z5698 u117 117),Z1803,Z1803⟩,⟨(R u57 Z2945 57),Z6925,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4636 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,Z5394,Z1202,Z1202⟩,⟨(R u71 Z2018 71),(R (R Z5805 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3415,Z7107,Z3415,Z3415⟩⟩,⟨⟨Z615,Z4966,Z615,Z615⟩,⟨(R u84 Z1422 84),(R (R Z5479 u43 43) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u76 Z2287 76),(R Z6751 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3898,Z7352,Z3898,Z3898⟩⟩,⟨⟨(R u76 Z790 76),(R Z5204 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5594 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,(R Z6828 u68 68),Z2613,Z2613⟩,⟨(R (R Z4280 u43 43) u107 107),(R Z7594 u28 28),(R (R Z4280 u43 43) u107 107),(R (R Z4280 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4332,(R Z7633 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5240,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R (R Z5622 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,(R Z6853 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z268,Z4504,Z7791,Z268⟩,⟨Z1076,Z5337,Z1076,Z1076⟩,⟨(R u104 Z1855 104),Z5736,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z3059 121),Z6975,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z457,Z4702,Z457,Z457⟩,⟨(R u121 Z1265 121),Z5424,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2076 104),Z5845,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3498,(R Z7168 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z654,Z5000,Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5506,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2415 63),(R Z6773 u68 68),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7421 u116 116),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4372,Z7669,(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z5265,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1740,Z5650,Z1740,Z1740⟩,⟨Z2826,(R (R Z6872 u68 68) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),Z4561,Z7827,(R u7 Z315 7)⟩,⟨(R u94 Z1116 94),Z5356,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1919,Z5766,Z1919,Z1919⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7007 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z484,Z4934,Z484,Z484⟩,⟨(R u94 Z1319 94),(R (R Z5445 u43 43) u107 107),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2136,(R Z6717 u68 68),Z2136,Z2136⟩,⟨Z3609,Z7262,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5026 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5542 u43 43) u107 107),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u104 Z2485 104),(R Z6792 u68 68),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4204,(R Z7472 u116 116),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4413,(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),(R Z5288 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1761,(R (R Z5678 u43 43) u107 107),Z1761,Z1761⟩,⟨(R (R Z2877 u117 117) u127 127),Z6894,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4603 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5379,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R (R Z5790 u43 43) u107 107),Z1977,Z1977⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z584 76),Z4953,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,Z5466,Z1376,Z1376⟩,⟨Z2242,(R Z6735 u68 68),Z2242,Z2242⟩,⟨Z3756,(R Z7305 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z5047 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1582,Z5574,Z1582,Z1582⟩,⟨Z2564,(R Z6812 u68 68),Z2564,Z2564⟩,⟨Z4247,Z7538,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4460,(R (R Z7757 u28 28) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z1023,Z5316,Z1023,Z1023⟩,⟨(R Z1816 u107 107),(R Z5703 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2955 121),Z6935,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4651,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R Z5399 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3427,Z7122,Z3427,Z3427⟩⟩,⟨⟨Z625,Z4977,Z625,Z625⟩,⟨(R u76 Z1426 76),Z5485,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,(R Z6755 u68 68),Z2310,Z2310⟩,⟨Z4055,(R Z7358 u28 28),Z4055,Z4055⟩⟩,⟨⟨(R u76 Z797 76),Z5210,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u94 Z1633 94),Z5601,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2632,(R Z6832 u68 68),Z2632,Z2632⟩,⟨Z4291,Z7598,Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4341,(R Z7643 u28 28),(R u1 Z17 1)⟩,⟨Z873,Z5248,Z873,Z873⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,(R Z6857 u68 68),Z2678,Z2678⟩⟩,⟨⟨Z272,Z4524,Z7795,Z272⟩,⟨Z1088,(R (R Z5343 u43 43) u107 107),Z1088,Z1088⟩,⟨Z1874,Z5741,Z1874,Z1874⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6991,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z462 u12 12),Z4724,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),Z5429,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2080 104),Z5854,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5010,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1476 94),Z5514,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6779 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z4102,(R Z7442 u116 116),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4387 u43 43) u107 107),(R Z7687 u116 116),(R u65 Z34 65)⟩,⟨Z909,Z5271,Z909,Z909⟩,⟨Z1746,(R (R Z5663 u43 43) u107 107),Z1746,Z1746⟩,⟨(R u63 Z2839 63),(R (R Z6881 u68 68) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4576 u117 117),Z7831,(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5363,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1923 u117 117),Z5771,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3318,(R Z7032 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),Z4940,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1331 94),Z5449,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6721 u28 28) u68 68),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R Z5032 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6797 u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7502 u28 28),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4428,(R Z7740 u28 28),(R Z87 u68 68)⟩,⟨Z958,Z5293,Z958,Z958⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6899 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4613 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5384 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R (R Z5796 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3382,Z7074,Z3382,Z3382⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4957 u43 43) u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1385,Z5470,Z1385,Z1385⟩,⟨Z2259,(R Z6742 u68 68),Z2259,Z2259⟩,⟨Z3799,(R Z7322 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z758,Z5193,Z758,Z758⟩,⟨Z1600,(R Z5582 u117 117),Z1600,Z1600⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6818 u68 68),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4260,(R Z7568 u28 28),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4474,(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5320,Z1038,Z1038⟩,⟨Z1821,Z5712,Z1821,Z1821⟩,⟨(R u121 Z2962 121),Z6939,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4660 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R Z5404 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2061 104),Z5820,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3443,(R (R Z7135 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z635,Z4983,Z635,Z635⟩,⟨(R u76 Z1430 76),(R Z5490 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6760 u68 68),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4063,Z7367,Z4063,Z4063⟩⟩,⟨⟨Z811,Z5215,Z811,Z811⟩,⟨Z1640,(R (R Z5608 u43 43) u107 107),Z1640,Z1640⟩,⟨Z2656,(R Z6838 u68 68),Z2656,Z2656⟩,⟨(R Z4300 u117 117),Z7604,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,(R (R Z7650 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),Z5252,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1713,Z5636,Z1713,Z1713⟩,⟨(R Z2690 u20 20),(R Z6862 u68 68),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z296,Z4544,(R Z7801 u116 116),Z296⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5347,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z5750,Z1888,Z1888⟩,⟨Z3107,(R Z6997 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z473,Z4925,Z473,Z473⟩,⟨Z1282,Z5435,Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z5860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3521,(R Z7200 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z680,(R Z5017 u117 117),Z680,Z680⟩,⟨(R Z1499 u125 125),Z5522,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6783 u28 28) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z4112,(R Z7450 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4399,Z7698,(R u1 Z38 1)⟩,⟨Z928,Z5275,Z928,Z928⟩,⟨Z1753,Z5669,Z1753,Z1753⟩,⟨Z2848,Z6886,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4590 u43 43) u107 107),(R Z7851 u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5369 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5776,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3323,Z7056,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),Z4944,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1361,Z5454,Z1361,Z1361⟩,⟨Z2164,(R Z6725 u68 68),Z2164,Z2164⟩,⟨Z3649,(R Z7290 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z5037,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1560 63),(R (R Z5553 u43 43) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),(R Z6802 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4228,(R Z7522 u28 28),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4435 u43 43) u107 107),(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z5300,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1790 u43 43),Z5693,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6920,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5388 u43 43) u107 107),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5800 u43 43) u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3388,(R Z7080 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4961,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1390,(R (R Z5475 u43 43) u107 107),Z1390,Z1390⟩,⟨Z2282,(R Z6747 u68 68),Z2282,Z2282⟩,⟨Z3825,(R Z7333 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5199 u43 43) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1604 u127 127),Z5590,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6823 u68 68),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z4268,(R Z7588 u28 28),Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4486,Z7772,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z5325,Z1049,Z1049⟩,⟨Z1828,(R (R Z5718 u43 43) u107 107),Z1828,Z1828⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6944 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4680 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,Z5409,Z1228,Z1228⟩,⟨(R u104 Z2068 104),Z5826,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3449,(R Z7143 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5495 u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6764 u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z4071,Z7382,Z4071,Z4071⟩⟩,⟨⟨(R u65 Z840 65),Z5219,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,(R Z5613 u117 117),Z1649,Z1649⟩,⟨(R Z2660 u116 116),(R (R Z6842 u28 28) u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4308,(R Z7616 u116 116),Z4308,Z4308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4328,(R Z7628 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5235,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R (R Z5619 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z6849 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z262,(R Z4498 u117 117),(R Z7780 u116 116),Z262⟩,⟨(R Z1073 u117 117),Z5333,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1845 104),Z5732,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3033 57),Z6971,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4696 u117 117),Z440,Z440⟩,⟨(R u57 Z1244 57),Z5421,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2073 104),(R Z5839 u117 117),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3473,Z7155,Z3473,Z3473⟩⟩,⟨⟨Z651,Z4997,Z651,Z651⟩,⟨Z1459,Z5501,Z1459,Z1459⟩,⟨Z2401,(R (R Z6769 u28 28) u68 68),Z2401,Z2401⟩,⟨Z4082,Z7404,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4362,Z7656,(R u65 Z27 65)⟩,⟨Z899,Z5261,Z899,Z899⟩,⟨Z1729,Z5644,Z1729,Z1729⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6868 u68 68),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4556 u43 43) u107 107),Z7819,(R u7 Z306 7)⟩,⟨Z1108,Z5353,Z1108,Z1108⟩,⟨Z1899,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1899,Z1899⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7002,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),Z4931,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5441,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),(R Z6714 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3547,(R Z7254 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5023 u43 43) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5529,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6789 u68 68),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4194,Z7461,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4408 u117 117),(R Z7728 u116 116),(R u1 Z45 1)⟩,⟨Z943,(R (R Z5282 u43 43) u107 107),Z943,Z943⟩,⟨Z1758,(R (R Z5675 u43 43) u107 107),Z1758,Z1758⟩,⟨(R Z2874 u117 117),(R Z6891 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4598 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R Z5783 u117 117),Z1957,Z1957⟩,⟨Z3353,Z7062,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z578 76),Z4949,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨(R Z2186 u122 122),(R Z6731 u68 68),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3668,Z7300,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z742 71),(R Z5043 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,Z5566,Z1574,Z1574⟩,⟨(R u121 Z2548 121),(R Z6809 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4244,(R Z7530 u28 28),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4452,(R (R Z7752 u28 28) u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5310,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z1813 u107 107),Z5699,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),Z6926,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4640,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1203 u20 20),Z5395,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩,⟨⟨Z620,Z4967,Z620,Z620⟩,⟨(R u76 Z1423 76),Z5481,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2288 76),(R Z6752 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7353 u28 28),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨(R u76 Z791 76),Z5205,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5595,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R (R Z6829 u28 28) u68 68),Z2619,Z2619⟩,⟨Z4284,(R (R Z7595 u28 28) u116 116),Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4334 u43 43) u107 107),Z7634,(R u1 Z14 1)⟩,⟨Z859,Z5241,Z859,Z859⟩,⟨(R u65 Z1698 65),(R (R Z5623 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R (R Z6854 u68 68) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z269,Z4506,(R Z7792 u116 116),Z269⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨(R (R Z1868 u68 68) u116 116),Z5738,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6976,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5425,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2077 104),(R Z5848 u117 117),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3500,(R Z7170 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R Z5003 u43 43) u107 107),Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5509,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2423 u43 43),(R Z6775 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z4092,Z7427,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4376,(R Z7671 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5266,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1741,Z5657,Z1741,Z1741⟩,⟨(R u63 Z2827 63),(R Z6878 u68 68),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4564,(R Z7828 u116 116),(R u7 Z316 7)⟩,⟨(R u94 Z1119 94),Z5358,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z1920 u117 117),Z5768,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7018,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z486,Z4935,Z486,Z486⟩,⟨(R u94 Z1320 94),Z5446,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2140,(R Z6718 u68 68),Z2140,Z2140⟩,⟨Z3611,Z7265,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5027 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5544,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2487,(R Z6794 u68 68),Z2487,Z2487⟩,⟨Z4208,(R Z7484 u116 116),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,(R Z7737 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z5289,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1762,Z5680,Z1762,Z1762⟩,⟨Z2878,Z6895,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z5380,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R (R Z5791 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z585 76),Z4954,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1378,Z5467,Z1378,Z1378⟩,⟨Z2253,(R (R Z6738 u28 28) u68 68),Z2253,Z2253⟩,⟨Z3757,(R Z7310 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z749 71),Z5049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z5575,Z1584,Z1584⟩,⟨Z2576,(R Z6814 u68 68),Z2576,Z2576⟩,⟨Z4248,Z7548,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4462,(R Z7763 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1027,Z5317,Z1027,Z1027⟩,⟨(R Z1817 u107 107),Z5705,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),(R Z6936 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4652,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5400,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2057 104),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3428,(R Z7126 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z626,Z4979,Z626,Z626⟩,⟨Z1427,Z5486,Z1427,Z1427⟩,⟨Z2313,(R Z6756 u68 68),Z2313,Z2313⟩,⟨Z4056,(R Z7359 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u76 Z801 76),Z5212,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u94 Z1635 94),Z5602,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2651,(R Z6833 u68 68),Z2651,Z2651⟩,⟨Z4292,Z7601,Z4292,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4343,(R Z7645 u28 28),(R u1 Z18 1)⟩,⟨Z881,(R (R Z5249 u43 43) u107 107),Z881,Z881⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z6859 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z293,Z4534,(R Z7796 u116 116),Z293⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5344,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z5744,Z1876,Z1876⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6992 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z467 76),Z4921,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),Z5431,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2081 104),Z5855,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3506,Z7181,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5012 u43 43) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1479 94),Z5515,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2449 u107 107),(R Z6780 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4104,(R Z7444 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4388 u43 43) u107 107),(R Z7693 u28 28),Z35⟩,⟨Z910,Z5272,Z910,Z910⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨(R u63 Z2840 63),(R (R Z6883 u68 68) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4580,(R Z7832 u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨Z3319,(R Z7036 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4941,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1338 u122 122),(R Z5450 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6722 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3644,(R Z7276 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z720 7),Z5033,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨Z2507,(R Z6798 u68 68),Z2507,Z2507⟩,⟨Z4224,Z7503,Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z88,Z4431,(R Z7741 u28 28),Z88⟩,⟨Z969,(R Z5294 u117 117),Z969,Z969⟩,⟨Z1768,Z5688,Z1768,Z1768⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6900,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4614 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5385 u43 43) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R (R Z5797 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3384,Z7075,Z3384,Z3384⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4958,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨Z2279,(R Z6744 u68 68),Z2279,Z2279⟩,⟨Z3800,Z7323,Z3800,Z3800⟩⟩,⟨⟨Z761,Z5195,Z761,Z761⟩,⟨(R Z1601 u127 127),Z5584,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6819 u28 28) u68 68),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4263,Z7571,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4476,(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,Z5321,Z1041,Z1041⟩,⟨Z1822,(R Z5713 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2963 121),Z6940,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4668,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),Z5405,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2062 104),Z5821,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3445,Z7137,Z3445,Z3445⟩⟩,⟨⟨Z637,Z4984,Z637,Z637⟩,⟨(R u76 Z1432 76),Z5491,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2332,(R Z6761 u68 68),Z2332,Z2332⟩,⟨Z4064,Z7370,Z4064,Z4064⟩⟩,⟨⟨(R u1 Z814 1),Z5216,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u94 Z1643 94),Z5610,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2657,(R (R Z6839 u28 28) u68 68),Z2657,Z2657⟩,⟨Z4304,Z7612,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4349,(R Z7651 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z5253,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1718,Z5638,Z1718,Z1718⟩,⟨(R Z2692 u20 20),(R Z6863 u68 68),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z297,Z4547,Z7802,Z297⟩,⟨Z1103,(R Z5348 u117 117),Z1103,Z1103⟩,⟨Z1893,(R (R Z5753 u43 43) u107 107),Z1893,Z1893⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6998 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z476,Z4926,Z476,Z476⟩,⟨Z1288,Z5436,Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5864 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3522,Z7220,Z3522,Z3522⟩⟩,⟨⟨(R u94 Z681 94),Z5018,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5523 u43 43) u107 107),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6784 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z4114,(R (R Z7451 u28 28) u116 116),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4400,Z7714,(R u1 Z39 1)⟩,⟨Z935,(R (R Z5278 u43 43) u107 107),Z935,Z935⟩,⟨Z1754,Z5670,Z1754,Z1754⟩,⟨Z2857,Z6887,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4591 u43 43) u107 107),(R Z7852 u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5370,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5777,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3325,(R Z7058 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z525 76),Z4945,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5457,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2171,(R Z6727 u68 68),Z2171,Z2171⟩,⟨Z3651,Z7295,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z733 71),(R Z5038 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1562 63),(R (R Z5554 u43 43) u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),(R (R Z6804 u68 68) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4232,(R Z7525 u28 28),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4436 u43 43) u107 107),(R Z7747 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5301,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1791 u43 43),(R Z5694 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4626,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,Z5390,Z1184,Z1184⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5802 u43 43) u107 107),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3390,Z7081,Z3390,Z3390⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4962 u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1391,(R (R Z5476 u43 43) u107 107),Z1391,Z1391⟩,⟨(R u76 Z2283 76),(R Z6748 u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3854,Z7336,Z3854,Z3854⟩⟩,⟨⟨(R Z780 u12 12),Z5201,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1605 u127 127),Z5591,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6825 u68 68),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z4272,(R Z7590 u28 28),Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4488,(R Z7774 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z5328,Z1054,Z1054⟩,⟨Z1832,(R (R Z5719 u43 43) u107 107),Z1832,Z1832⟩,⟨(R u57 Z3020 57),Z6950,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4684,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z5410,Z1232,Z1232⟩,⟨(R u104 Z2069 104),Z5830,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3469,Z7145,Z3469,Z3469⟩⟩,⟨⟨Z646,Z4992,Z646,Z646⟩,⟨(R u84 Z1438 84),Z5496,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6765 u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z4072,Z7392,Z4072,Z4072⟩⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u128 128),Z5614,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2661 u116 116),(R (R Z6844 u28 28) u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4316,Z7617,Z4316,Z4316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4329,(R Z7630 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5237,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R (R Z5620 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z6850 u68 68),Z2668,Z2668⟩⟩,⟨⟨Z265,(R Z4500 u117 117),Z7781,Z265⟩,⟨(R Z1074 u117 117),Z5334,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1846,Z5733,Z1846,Z1846⟩,⟨(R u121 Z3046 121),(R Z6972 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z446,Z4698,Z446,Z446⟩,⟨(R u57 Z1245 57),(R (R Z5422 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2074 104),Z5840,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3489,(R Z7156 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z652,(R Z4998 u117 117),Z652,Z652⟩,⟨Z1461,(R Z5503 u117 117),Z1461,Z1461⟩,⟨(R u63 Z2404 63),(R Z6770 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z4084,(R Z7409 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4364,(R Z7658 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z5262,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1731,Z5645,Z1731,Z1731⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6870 u68 68),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z308 7),Z4558,(R Z7821 u116 116),(R u7 Z308 7)⟩,⟨(R u94 Z1110 94),(R (R Z5354 u43 43) u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1902,(R (R Z5758 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u63 Z3231 63),Z7003,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4932,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5443,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),(R Z6715 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3548,(R (R Z7255 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z705,(R (R Z5024 u43 43) u107 107),Z705,Z705⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5530,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6790 u68 68),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4196,(R Z7466 u116 116),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4411,(R Z7733 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R (R Z5283 u43 43) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1759,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1759,Z1759⟩,⟨(R (R Z2875 u117 117) u127 127),Z6892,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4600 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),Z5377,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1963 104),(R Z5784 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3355,Z7064,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z579 76),Z4950,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1373,(R (R Z5464 u43 43) u107 107),Z1373,Z1373⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6732 u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3670,Z7301,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z745 71),Z5044,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1580,Z5567,Z1580,Z1580⟩,⟨(R Z2556 u117 117),(R Z6810 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4245,Z7531,Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4455 u117 117),(R Z7753 u28 28),(R Z163 u12 12)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z5313,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u57 Z2947 57),Z6928,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4642,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u20 20),Z5397,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R (R Z5808 u43 43) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3424,(R Z7116 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z621,Z4972,Z621,Z621⟩,⟨Z1424,Z5482,Z1424,Z1424⟩,⟨(R Z2289 u107 107),(R Z6753 u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3955,(R Z7354 u28 28),Z3955,Z3955⟩⟩,⟨⟨(R u76 Z795 76),Z5206,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5596,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2620,(R Z6830 u68 68),Z2620,Z2620⟩,⟨Z4286,(R Z7596 u28 28),Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4336 u43 43) u107 107),Z7637,(R u1 Z15 1)⟩,⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨(R u65 Z1700 65),Z5625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z6855 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z270,Z4508,Z7793,Z270⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨Z3071,Z6983,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4712 u117 117),Z460,Z460⟩,⟨(R u121 Z1271 121),Z5426,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2078 104),Z5850,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3501,(R Z7172 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z663,Z5006,Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5511,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R Z6776 u68 68),Z2429,Z2429⟩,⟨Z4099,(R Z7432 u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,Z7672,(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R (R Z5268 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,Z5658,Z1743,Z1743⟩,⟨(R u63 Z2830 63),(R (R Z6879 u68 68) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4568,Z7829,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z5360,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1921 u117 117),Z5769,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7020 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z4937,Z491,Z491⟩,⟨(R u94 Z1325 94),Z5447,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2145,(R Z6719 u68 68),Z2145,Z2145⟩,⟨Z3613,(R Z7270 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),Z5029,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5545,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u104 Z2489 104),(R Z6795 u68 68),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z4216,(R Z7491 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4416,(R Z7738 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z5290,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1763,Z5681,Z1763,Z1763⟩,⟨Z2885,Z6897,Z2885,Z2885⟩⟩,⟨⟨Z334,(R (R Z4610 u43 43) u107 107),Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5382 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R (R Z5793 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,(R Z7072 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z588 76),Z4955,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨Z2254,(R Z6740 u68 68),Z2254,Z2254⟩,⟨Z3794,Z7313,Z3794,Z3794⟩⟩,⟨⟨(R u71 Z751 71),(R Z5052 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z5578,Z1585,Z1585⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6816 u68 68) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4256,(R Z7550 u116 116),Z4256,Z4256⟩⟩⟩,⟨⟨⟨Z194,Z4464,(R (R Z7764 u28 28) u116 116),Z194⟩,⟨Z1030,(R (R Z5318 u43 43) u107 107),Z1030,Z1030⟩,⟨Z1818,(R (R Z5708 u43 43) u107 107),Z1818,Z1818⟩,⟨(R u121 Z2957 121),Z6937,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4654,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1217,Z5401,Z1217,Z1217⟩,⟨(R u104 Z2058 104),(R (R Z5814 u43 43) u107 107),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3430,Z7127,Z3430,Z3430⟩⟩,⟨⟨Z629,Z4981,Z629,Z629⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5488,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6757 u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z4059,(R Z7361 u28 28),Z4059,Z4059⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5213 u43 43) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1637,(R Z5604 u117 117),Z1637,Z1637⟩,⟨Z2652,(R Z6835 u68 68),Z2652,Z2652⟩,⟨Z4294,Z7602,Z4294,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4345,(R Z7648 u28 28),(R u65 Z19 65)⟩,⟨Z882,Z5250,Z882,Z882⟩,⟨Z1706,Z5633,Z1706,Z1706⟩,⟨Z2683,(R Z6860 u68 68),Z2683,Z2683⟩⟩,⟨⟨Z294,Z4536,Z7797,Z294⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5345,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1877,Z5745,Z1877,Z1877⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6994 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z469 76),Z4922,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),Z5433,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2082 104),(R Z5857 u117 117),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3517,Z7185,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5015,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1481 94),Z5516,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6781 u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z4107 u117 117),(R Z7446 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R (R Z7695 u28 28) u116 116),(R u1 Z36 1)⟩,⟨Z915,(R Z5273 u117 117),Z915,Z915⟩,⟨Z1750,Z5667,Z1750,Z1750⟩,⟨(R u63 Z2842 63),Z6884,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4583,(R Z7838 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z5774,Z1931,Z1931⟩,⟨Z3321,Z7046,Z3321,Z3321⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4942,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6723 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3645,Z7287,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1557 63),(R (R Z5551 u43 43) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),(R Z6799 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4225,Z7505,Z4225,Z4225⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4432,(R Z7742 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5296,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1787 u43 43),(R Z5689 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6910,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4615 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3385,Z7076,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z595 76),Z4959,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1388,(R (R Z5473 u43 43) u107 107),Z1388,Z1388⟩,⟨Z2280,(R Z6745 u68 68),Z2280,Z2280⟩,⟨Z3823,Z7325,Z3823,Z3823⟩⟩,⟨⟨Z772,Z5196,Z772,Z772⟩,⟨(R Z1602 u127 127),Z5588,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2596,(R Z6820 u68 68),Z2596,Z2596⟩,⟨Z4264,Z7577,Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4478 u43 43) u107 107),Z7769,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5322,Z1044,Z1044⟩,⟨Z1826,Z5714,Z1826,Z1826⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6942,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),Z5406,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2064 104),Z5823,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3446,Z7138,Z3446,Z3446⟩⟩,⟨⟨Z638,Z4985,Z638,Z638⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5492,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2334,(R (R Z6762 u68 68) u116 116),Z2334,Z2334⟩,⟨Z4067,Z7377,Z4067,Z4067⟩⟩,⟨⟨(R u1 Z817 1),Z5217,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u94 Z1644 94),Z5611,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2658,(R (R Z6840 u28 28) u68 68),Z2658,Z2658⟩,⟨Z4306,Z7614,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,Z7652,(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z5255,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,(R Z5639 u117 117),Z1723,Z1723⟩,⟨Z2735,(R Z6865 u68 68),Z2735,Z2735⟩⟩,⟨⟨Z298,Z4548,(R Z7813 u116 116),Z298⟩,⟨(R u94 Z1104 94),Z5349,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1894,(R (R Z5754 u43 43) u107 107),Z1894,Z1894⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z6999 u28 28) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),Z4927,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1296,Z5437,Z1296,Z1296⟩,⟨(R u121 Z2115 121),Z5866,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3524,Z7247,Z3524,Z3524⟩⟩,⟨⟨(R u94 Z684 94),Z5019,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5525,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2454,(R Z6785 u68 68),Z2454,Z2454⟩,⟨Z4115,Z7454,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4402,(R Z7716 u116 116),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R (R Z5279 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R (R Z5672 u43 43) u107 107),Z1755,Z1755⟩,⟨Z2858,Z6888,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4592 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5371,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5779 u117 117),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩,⟨⟨Z531,Z4946,Z531,Z531⟩,⟨(R (R Z1364 u28 28) u155 155),Z5458,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2177,(R Z6728 u68 68),Z2177,Z2177⟩,⟨Z3661,(R Z7297 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z736 71),Z5039,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1563 63),(R (R Z5556 u43 43) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2541 121),(R Z6806 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4234,(R Z7527 u28 28),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4447,(R Z7748 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5305,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1794,Z5695,Z1794,Z1794⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4628,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z5391,Z1196,Z1196⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨Z599,Z4963,Z599,Z599⟩,⟨Z1392,(R (R (R Z5477 u43 43) u107 107) u117 117),Z1392,Z1392⟩,⟨(R u76 Z2284 76),(R Z6749 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3866,(R Z7343 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R Z783 u12 12),Z5202,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6826 u68 68),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z4276,(R Z7591 u28 28),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4492,Z7775,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z5329,Z1060,Z1060⟩,⟨Z1833,(R (R Z5722 u43 43) u107 107),Z1833,Z1833⟩,⟨(R u57 Z3022 57),Z6953,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4686,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R Z5413 u117 117),Z1235,Z1235⟩,⟨(R u104 Z2070 104),(R Z5833 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3470,(R Z7150 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z647,(R (R Z4993 u43 43) u107 107),Z647,Z647⟩,⟨(R u76 Z1439 76),Z5497,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6766 u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z4076,(R Z7393 u116 116),Z4076,Z4076⟩⟩,⟨⟨(R u65 Z845 65),Z5223,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2662 u116 116),(R (R Z6845 u28 28) u68 68),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4320,(R Z7621 u116 116),Z4320,Z4320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33822 ok33822)
