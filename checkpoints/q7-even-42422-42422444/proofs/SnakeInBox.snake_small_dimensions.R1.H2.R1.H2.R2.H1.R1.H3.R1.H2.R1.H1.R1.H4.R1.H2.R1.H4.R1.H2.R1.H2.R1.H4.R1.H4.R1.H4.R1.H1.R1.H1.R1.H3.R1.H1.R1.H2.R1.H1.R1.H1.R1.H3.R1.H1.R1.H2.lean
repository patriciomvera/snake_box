import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22241 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 9150449837458353291292) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1466419) (lf 9150566950839874437184) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 855777391849848852) (lf 134154714497220) (lf 134154714497220)) (lf 3309861)) (node (node (lf 663561) (lf 1053936877918928940) (lf 663561) (lf 663561)) (node (lf 35738356244535) (lf 9150639015030982262860) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 936849888703545382) (lf 15504007363) (lf 15504007363)) (lf 1053941277911760948)) (node (node (lf 12819095703) (lf 1080962874132316212) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1103492968507588616) (lf 125907840344261) (lf 125907840344261)) (lf 15906480301) (lf 94568469331996)) (node (node (lf 1450121) (lf 1080963973644025910) (lf 1450121) (lf 1450121)) (node (lf 42336164282380) (lf 8191264170624869285896) (lf 42336164282380) (lf 42336164282380)) (lf 7986798679) (lf 131954818023496))) (node (node (node (lf 1409359877) (lf 8634058096983858167836) (lf 1409359877) (lf 1409359877)) (node (lf 3557179412) (lf 8633995070778330677320) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865737) (lf 909828289865531414) (lf 66526426865737) (lf 66526426865737)) (lf 3244399)) (node (node (lf 10182981046450943836164) (lf 819754093999734836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7084410014100092207262) (lf 1035944469373648980) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 531485236082262086) (lf 7969849220534656024624) (lf 531485236082262086) (lf 531485236082262086)) (lf 918844284475113544)) (node (node (lf 12013838499) (lf 8634112153373526245428) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 630578715964833800) (lf 56630687883331) (lf 56630687883331)) (lf 16040943791) (lf 105564659515436)) (node (node (lf 6862972516324592599178) (lf 8486403096093294919738) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027648652) (lf 6493947545257412608012) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303956299961) (lf 136353669906516))) (node (node (node (lf 1155211) (lf 7379508371979579588652) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 1080973869248593992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 7453223280784909303834) (lf 122610245066955) (lf 122610245066955)) (lf 1106006)) (node (node (lf 120407060603027) (lf 7822284277342989189172) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119024) (lf 131948912312406) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876169) (lf 972886383511928902) (lf 1876169) (lf 1876169)) (lf 981901276328181844)) (node (node (lf 125906229436579) (lf 8412616117599299239990) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 828747002958528520) (lf 44535120437257) (lf 44535120437257)) (lf 132507057660081) (lf 136351522422836)) (node (node (lf 95119232770189) (lf 9150566947541339553850) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 882806691430170636) (lf 7583965261) (lf 7583965261)) (lf 16040845503) (lf 16107044960))) (node (node (node (lf 7527046286980775231620) (lf 7822320301741961707564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1116998273120780468) (lf 9150611991234194735176) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332622901328) (lf 909828290536620064) (lf 53332622901328) (lf 53332622901328)) (lf 1035913685262712860)) (node (node (lf 17594132414476) (lf 8412634130898297126964) (lf 17594132414476) (lf 17594132414476)) (node (lf 42336097181763) (lf 1053967664244621408) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407411765419) (lf 8781623065464292442182) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523990)) (node (node (lf 15503646887) (lf 8486457137089800208438) (lf 15503646887) (lf 15503646887)) (node (lf 129206375243971) (lf 891813890416492552) (lf 129206375243971) (lf 129206375243971)) (lf 2007219) (lf 116561118134336)) (node (node (lf 12819226791) (lf 8633977051981774651456) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 891797393312530452) (lf 14698586323) (lf 14698586323)) (lf 3318163) (lf 810733701276532764)))) (node (node (node (node (lf 1335429) (lf 900805693824106524) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 8634103152771341254720) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 111063023042580) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 1204243) (lf 9150566939844758159404) (lf 1204243) (lf 1204243)) (node (lf 106115691405487) (lf 1026937269984608340) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 909828291207708714) (lf 1876069) (lf 1876069)) (lf 954863185889493046)) (node (node (lf 53330676293661) (lf 8486484157588052852788) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 134704133701652) (lf 125908377247941) (lf 125908377247941)) (lf 1648379043718709350) (lf 109961632350236)) (node (node (lf 58827831877675) (lf 8855491097756464660534) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 693631310173995020) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791) (lf 119860458373196))) (node (node (node (lf 11074084997) (lf 1053928081825988636) (lf 11074084997) (lf 11074084997)) (node (lf 134152768102578) (lf 8043735289215570313288) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564360392) (lf 7674755344256643710998) (lf 14564360392) (lf 14564360392)) (lf 3187075)) (node (node (lf 86871553228934) (lf 8486322028001467220020) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362584096) (lf 8486529211176512684116) (lf 4362584096) (lf 4362584096)) (node (lf 16175128805) (lf 7674755358550294872112) (lf 16175128805) (lf 16175128805)) (lf 981894678989979720)) (node (node (lf 15235080355) (lf 7379562420672666271798) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 693629111150739464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974385) (lf 119858310889516)) (node (node (lf 8633913991695749628042) (lf 9150503897146556252218) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 7453178237092054122508) (lf 16040730831) (lf 16040730831)) (lf 2105589) (lf 15435874390))) (node (node (node (lf 1155085) (lf 9150395803058917769260) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 8486484168583169130568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 7453277323980437848090) (lf 122060489244874) (lf 122060489244874)) (lf 1138784)) (node (node (lf 120409073868947) (lf 8633941016587685855284) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1117018059967332438) (lf 1597507) (lf 1597507)) (node (lf 1117024664420122824) (lf 972888582535184458) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 1026937272601968724)) (node (node (lf 12148056197) (lf 9150485880549023481910) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013063) (lf 7453205256490795139080) (lf 119311039013063) (lf 119311039013063)) (lf 141303419117745) (lf 12214517814)) (node (node (lf 130303739076749) (lf 8855464078357723643962) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579145) (lf 972878683977744396) (lf 132505178579145) (lf 132505178579145)) (lf 140753462083774) (lf 136354743648356))) (node (node (node (lf 1302663) (lf 8412616112101741101100) (lf 1302663) (lf 1302663)) (node (lf 34088820293674) (lf 9150639012831959007304) (lf 34088820293674) (lf 34088820293674)) (node (lf 1859683) (lf 7453376406470775062560) (lf 1859683) (lf 1859683)) (lf 1116978478823964700)) (node (node (lf 87971467575436) (lf 954862082821095476) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412161093) (lf 1117019159478976608) (lf 46734412161093) (lf 46734412161093)) (lf 1071986469458493610) (lf 125353654517856)) (node (node (lf 1368229) (lf 981884780365398070) (lf 1368229) (lf 1368229)) (node (lf 129207314768067) (lf 999900281473581064) (lf 129207314768067) (lf 129207314768067)) (lf 1859795) (lf 126456722931776)) (node (node (lf 4362477613) (lf 9150503900445091135552) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 765699900402040852) (lf 14698569875) (lf 14698569875)) (lf 3178773) (lf 8855247889082935050268)))) (node (node (node (node (lf 1597575) (lf 9150503880653881835548) (lf 1597575) (lf 1597575)) (node (lf 12550856883) (lf 9150639008433912496192) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 972886377069330452) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 10403111059) (lf 8486529189186280128556) (lf 10403111059) (lf 10403111059)) (node (lf 12953575599) (lf 1117009263874195540) (lf 12953575599) (lf 12953575599)) (node (lf 55531914428452) (lf 7305793452179133595690) (lf 55531914428452) (lf 55531914428452)) (lf 100064887046198)) (node (node (lf 10805821596) (lf 1026919677798645812) (lf 10805821596) (lf 10805821596)) (node (lf 8412670172896167502018) (lf 134703329247300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507192090831) (lf 10469769244)) (node (node (lf 102816082665643) (lf 8633941019886220738618) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 855760899175251980) (lf 114912724033677) (lf 114912724033677)) (lf 16577781943) (lf 136353133035596))) (node (node (node (lf 13221798021) (lf 8855464061865049227292) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 8634031099575349706824) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354006204616) (lf 6493974574551758274586) (lf 136354006204616) (lf 136354006204616)) (lf 11543863340)) (node (node (lf 1269787) (lf 7084387492795500675124) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 8634112170965712289876) (lf 106115691389089) (lf 106115691389089)) (node (lf 16711999689) (lf 972881985465417790) (lf 16711999689) (lf 16711999689)) (lf 1117002667811340360)) (node (node (lf 1351717) (lf 8043645207327418089526) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 909801896485748744) (lf 1646665) (lf 1646665)) (lf 7583957040) (lf 131952938975276)) (node (node (lf 24741897609229) (lf 8486457139288823463994) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 828750301761896460) (lf 14966972615) (lf 14966972615)) (lf 17249001711) (lf 14630518874))) (node (node (node (lf 95118293049477) (lf 819749695953223724) (lf 95118293049477) (lf 95118293049477)) (node (lf 136901614297269) (lf 1026930672914923592) (lf 136901614297269) (lf 136901614297269)) (node (lf 999919527894007962) (lf 936849887898239002) (lf 999919527894007962) (lf 999919527894007962)) (lf 16644104312)) (node (node (lf 8043618171440365453450) (lf 900818887292551220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 1053962166686449754) (lf 15235326147) (lf 15235326147)) (node (lf 60480320978986) (lf 1071975470918910040) (lf 60480320978986) (lf 60480320978986)) (lf 1080980467862077524)) (node (node (lf 125905692565637) (lf 8412634131997808754742) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335817) (lf 828753600028393480) (lf 14564335817) (lf 14564335817)) (lf 974899) (lf 136351656640566)) (node (node (lf 1062944631225090188) (lf 9150666026733141884986) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131955422757064) (lf 693636807732150292) (lf 131955422757064) (lf 131955422757064)) (lf 2105537) (lf 136355146301546))) (node (node (node (lf 1695903) (lf 9150485875051465343020) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 112156629188684) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913024067) (lf 7969930276531855818784) (lf 6913024067) (lf 6913024067)) (lf 1116987274916986924)) (node (node (lf 10738704524) (lf 8486457135990288580660) (lf 10738704524) (lf 10738704524)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (lf 15906726117) (lf 136348770959456)) (node (node (lf 12416589989) (lf 1053942375477067830) (lf 12416589989) (lf 12416589989)) (node (lf 8634058123378647646346) (lf 7305793433487435923464) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2040053) (lf 112163608428616)) (node (node (lf 11879702701) (lf 8486457142587358347328) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 909815090625380372) (lf 48933972254741) (lf 48933972254741)) (lf 3162391) (lf 8412535038512355262492)))) (node (node (node (node (lf 1335443) (lf 8486457122796149047324) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 8043699260418551283784) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 999917870841004052) (lf 66526963769431) (lf 66526963769431)) (lf 3211583)) (node (node (lf 46732801122323) (lf 7084369478396991160372) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325103) (lf 8634058127770183745620) (lf 12819325103) (lf 12819325103)) (node (lf 15369543845) (lf 909828291610361904) (lf 15369543845) (lf 15369543845)) (lf 1026926277217255488)) (node (node (lf 2617548835) (lf 1116991671688233012) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 134704671424600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175194287) (lf 131951865233436)) (node (node (lf 129205167038635) (lf 900822185827434554) (lf 129205167038635) (lf 129205167038635)) (node (lf 936861435992506508) (lf 7969669056758351577100) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121139288) (lf 125358553464916))) (node (node (node (lf 1368199) (lf 9150620974244193681436) (lf 1368199) (lf 1368199)) (node (lf 105015777091735) (lf 109957605933128) (lf 105015777091735) (lf 105015777091735)) (node (lf 51683154083914) (lf 7674566195271317061658) (lf 51683154083914) (lf 51683154083914)) (lf 12483387450)) (node (node (lf 1270064576834265106) (lf 8412553066105004310580) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 141300197695665) (lf 119853210615894) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175112393) (lf 972885284000301124) (lf 16175112393) (lf 16175112393)) (lf 1053954472319729740)) (node (node (lf 10773348923200854310916) (lf 7822320307239519846454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 7453160220494521352200) (lf 48933703852103) (lf 48933703852103)) (lf 141303419363505) (lf 12080300084)) (node (node (lf 24741830492172) (lf 1053944574500323386) (lf 24741830492172) (lf 24741830492172)) (node (lf 1712209) (lf 7969714092754625363980) (lf 1712209) (lf 1712209)) (lf 17248936127) (lf 136354072559706))) (node (node (node (lf 774704907278172292) (lf 7379535393577343860780) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953526453) (lf 1117002666804510792) (lf 12953526453) (lf 12953526453)) (node (lf 14967070927) (lf 7453376403172240179226) (lf 14967070927) (lf 14967070927)) (lf 954848891969896476)) (node (node (lf 18143888236557) (lf 8486403092794760036404) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (node (lf 131407546245323) (lf 7674737355146901635140) (lf 131407546245323) (lf 131407546245323)) (lf 9060483158)) (node (node (lf 161631833481250) (lf 954863182332723254) (lf 161631833481250) (lf 161631833481250)) (node (lf 58829979623499) (lf 7305703361494888349704) (lf 58829979623499) (lf 58829979623499)) (lf 64877763379250) (lf 12483035194)) (node (node (lf 16040468655) (lf 8043681241621995257920) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 738675003700232212) (lf 5704933443) (lf 5704933443)) (lf 3162371) (lf 8633850931400998748188))) (node (node (node (lf 270349) (lf 8486457131592242069548) (lf 270349) (lf 270349)) (node (lf 104466155454618) (lf 1026932871938179148) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 7674737337554715590692) (lf 15772459235) (lf 15772459235)) (lf 98965106901044)) (node (node (lf 14966595743) (lf 98962489655348) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 9150666050922397696102) (lf 117111747289283) (lf 117111747289283)) (lf 16175177933) (lf 1117021359509012586)) (node (node (lf 1515685) (lf 8634058111277509328950) (lf 1515685) (lf 1515685)) (node (lf 42336231399437) (lf 7674737322161552801800) (lf 42336231399437) (lf 42336231399437)) (lf 2023543) (lf 13422559304)) (node (node (lf 16174686381) (lf 105559559422016) (lf 16174686381) (lf 16174686381)) (node (lf 48384216432660) (lf 765702099425329172) (lf 48384216432660) (lf 48384216432660)) (lf 3244315) (lf 8633913981795782049820))))) (node (node (node (node (node (lf 1106053) (lf 7822320292945868685340) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 1026926274868412480) (lf 3691421747) (lf 3691421747)) (node (lf 134154915848388) (lf 855780690384781332) (lf 134154915848388) (lf 134154915848388)) (lf 3162407)) (node (node (lf 401441) (lf 1080958476085805100) (lf 401441) (lf 401441)) (node (lf 174826644299834) (lf 9150666036628746534988) (lf 174826644299834) (lf 174826644299834)) (node (lf 15772442819) (lf 972878685722574886) (lf 15772442819) (lf 15772442819)) (lf 1080962875676033076)) (node (node (lf 14966579351) (lf 1116991671688151092) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 1103500665089097736) (lf 112713432342661) (lf 112713432342661)) (lf 8855504637150434525356) (lf 100066027552796)) (node (node (lf 1515657) (lf 1116992771199860790) (lf 1515657) (lf 1515657)) (node (lf 43985633050636) (lf 8781559980984648679432) (lf 43985633050636) (lf 43985633050636)) (lf 7986798647) (lf 136352864600136))) (node (node (node (lf 1409392645) (lf 9150566931048665137180) (lf 1409392645) (lf 1409392645)) (node (lf 29140413874196) (lf 8855355999663247949896) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769417) (lf 936849887629803542) (lf 66526963769417) (lf 66526963769417)) (lf 3285391)) (node (node (lf 152835740327954) (lf 8043600170231632674868) (lf 152835740327954) (lf 152835740327954)) (node (lf 1581121) (lf 1053958868151566420) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7453376415266868084784) (lf 16040911047) (lf 16040911047)) (lf 954873081225707592)) (node (node (lf 15235063971) (lf 9150620987438333214772) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 5682227753418909384712) (lf 113812943986883) (lf 113812943986883)) (lf 16040911055) (lf 109962706092076)) (node (node (lf 8633859947400709554314) (lf 8633977048683239768122) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 828747003226963980) (lf 14027448523) (lf 14027448523)) (lf 16712130777) (lf 14630469718))) (node (node (node (lf 1269899) (lf 810742497369554988) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 1117002666804428872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 6272640667264605274138) (lf 122610245066907) (lf 122610245066907)) (lf 1138774)) (node (node (lf 120409073885339) (lf 864790090273521716) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231119008) (lf 136347495694422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2040049) (lf 999907981276201030) (lf 2040049) (lf 2040049)) (lf 116557293027412)) (node (node (lf 12148121765) (lf 8486403093894271664182) (lf 12148121765) (lf 12148121765)) (node (lf 48933166948361) (lf 7453178234893030866952) (lf 48933166948361) (lf 48933166948361)) (lf 17248952529) (lf 105565330604086)) (node (node (lf 130303739125901) (lf 1053944574500405306) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 891813890684928012) (lf 62128917192777) (lf 62128917192777)) (lf 140753999085790) (lf 16643981408))) (node (node (node (lf 1302667) (lf 900814489246040108) (lf 1302667) (lf 1302667)) (node (lf 1531963) (lf 8634112164368642523208) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 936849888300892192) (lf 53332622901280) (lf 53332622901280)) (lf 1053928083772227612)) (node (node (lf 15944663597068) (lf 8486421107193269551156) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734143692867) (lf 1080989262411497568) (lf 46734143692867) (lf 46734143692867)) (node (lf 129207851638955) (lf 8781623070961850581072) (lf 129207851638955) (lf 129207851638955)) (lf 1053962168901124186)) (node (node (lf 8486322024707295297670) (lf 8634031089679745056822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 909828288926007304) (lf 129207314784459) (lf 129207314784459)) (lf 2023651) (lf 12885606464)) (node (node (lf 16040452263) (lf 8855337980866691924032) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 909811792090447892) (lf 14295916739) (lf 14295916739)) (lf 3178761) (lf 8412526031313100505116)))) (node (node (node (node (lf 1597573) (lf 8412616103305648078876) (lf 1597573) (lf 1597573)) (node (lf 12550840499) (lf 8855464081656258527296) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 114361557975060) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 1543675923) (lf 1026915279752134700) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405471) (lf 1035944469373567060) (lf 106115691405471) (lf 106115691405471)) (node (lf 55531981545509) (lf 936849888971980842) (lf 55531981545509) (lf 55531981545509)) (lf 100064886964278)) (node (node (lf 6510092321) (lf 8634058110177997701172) (lf 6510092321) (lf 6510092321)) (node (lf 117111747289221) (lf 134702523777060) (lf 117111747289221) (lf 117111747289221)) (lf 201218144985194) (lf 116558702215196)) (node (node (lf 1342104577746755618) (lf 9150639002936354357302) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 112713566560397) (lf 765688905285664780) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743) (lf 13690994764))) (node (node (node (lf 13221568645) (lf 1080949679992864796) (lf 13221568645) (lf 13221568645)) (node (lf 134152566751396) (lf 954873078608461896) (lf 134152566751396) (lf 134152566751396)) (node (lf 16644776148) (lf 7969930271034297679894) (lf 16644776148) (lf 16644776148)) (lf 3219847)) (node (node (lf 100065692762246) (lf 8633895980591412068404) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738289045536) (lf 8634103163766457532500) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504023753) (lf 7969930285327948841008) (lf 15504023753) (lf 15504023753)) (lf 109960223260744)) (node (node (lf 12013887651) (lf 7527136373262611120182) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 720650709317615624) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584202832) (lf 11543511084)) (node (node (lf 1417261) (lf 954865381355978810) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 7674539165976971395084) (lf 13893198023) (lf 13893198023)) (lf 2105581) (lf 15704342614))) (node (node (node (lf 3020136461) (lf 7379517379178834346028) (lf 3020136461) (lf 3020136461)) (node (lf 9076653868811560468630) (lf 8634058121173113978952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 882806692369694746) (lf 122060489244826) (lf 122060489244826)) (lf 15301959780)) (node (node (lf 6862900449933387776138) (lf 9150449850652492824628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 1117021358502264918) (lf 13356277955) (lf 13356277955)) (node (lf 1925227) (lf 972891881070067792) (lf 1925227) (lf 1925227)) (lf 1035944471588290644)) (node (node (lf 15369412773) (lf 7822338321638029361206) (lf 15369412773) (lf 15369412773)) (node (lf 14564270277) (lf 7674566185375712411656) (lf 14564270277) (lf 14564270277)) (lf 9445818464107209818288) (lf 12214599734)) (node (node (lf 792728653582860428) (lf 9150611983537613340730) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199944) (lf 7453340366678639755276) (lf 114912791199944) (lf 114912791199944)) (lf 135255903944894) (lf 131956831289446))) (node (node (node (lf 1433735) (lf 8486403088396713525292) (lf 1433735) (lf 1433735)) (node (lf 34088820293658) (lf 9150666034429723279432) (lf 34088820293658) (lf 34088820293658)) (node (lf 6913040483) (lf 7674737335355692335136) (lf 6913040483) (lf 6913040483)) (lf 918828891312324652)) (node (node (lf 10738704538) (lf 8043735278220454035508) (lf 10738704538) (lf 10738704538)) (node (lf 55530505183301) (lf 1080992560946430048) (lf 55530505183301) (lf 55530505183301)) (lf 1062978719843958954) (lf 126452897726560)) (node (node (lf 1450151) (lf 100062001283126) (lf 1450151) (lf 1450151)) (node (lf 8043708269824413548682) (lf 1071957875511640072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763) (lf 128655746220096)) (node (node (lf 62126769446957) (lf 954868679890862144) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 101165807435796) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227925) (lf 9150395794262824747036)))) (node (node (node (node (lf 1204363) (lf 954848888681562140) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 9150666030031676768320) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 936859778536783892) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 14161207443) (lf 9150611975841031946284) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 981901273442500692) (lf 12953575583) (lf 12953575583)) (node (lf 6778552356) (lf 8781532978078582079530) (lf 6778552356) (lf 6778552356)) (lf 900825487650652224)) (node (node (lf 105563922088092) (lf 1035926877187604532) (lf 105563922088092) (lf 105563922088092)) (node (lf 7822338331541218279556) (lf 134703463465030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507192090799) (lf 125354795368476)) (node (node (lf 129204361732267) (lf 9150449853951027707962) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 891789696731086860) (lf 130306155323533) (lf 130306155323533)) (lf 2039929) (lf 14227783764))) (node (node (node (lf 882795696314450053) (lf 9150611967044938924060) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 34638307581975) (lf 8855392028460266979400) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 828750302701420570) (lf 1794139) (lf 1794139)) (lf 12080701492)) (node (node (lf 50031738724379) (lf 7379535397975390371892) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 8855473099850629562452) (lf 106115691323553) (lf 106115691323553)) (node (lf 2040039) (lf 891820490707484740) (lf 2040039) (lf 2040039)) (lf 1117002668079775816)) (node (node (lf 29140078338083) (lf 864791190456238134) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453701) (lf 936823494652624904) (lf 44535120453701) (lf 44535120453701)) (lf 132507192107185) (lf 136350985551916)) (node (node (lf 26941055082509) (lf 8634031091878768312378) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7010483400919983849484) (lf 16040714439) (lf 16040714439)) (lf 17249001695) (lf 125358956118106))) (node (node (node (lf 112710479093893) (lf 819749696624312364) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526455) (lf 1035937872303882312) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 999900282681540634) (lf 1826911) (lf 1826911)) (lf 16644137080)) (node (node (lf 8043618172539877081226) (lf 8043681235024925491252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 1117012562409160794) (lf 13624729795) (lf 13624729795)) (node (lf 60480320782378) (lf 7969885257028256448574) (lf 60480320782378) (lf 60480320782378)) (lf 1117009264881107028)) (node (node (lf 125906229436549) (lf 8486421108292781178934) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 7453232278088559411208) (lf 14027399305) (lf 14027399305)) (lf 811091) (lf 109963645616186)) (node (node (lf 1062946280693858444) (lf 7527172407557188288576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 720658405899026452) (lf 1728595) (lf 1728595)) (lf 17249018097) (lf 136355548954736))) (node (node (node (lf 1695919) (lf 9150503889449974857772) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 1080976068271849548) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459523) (lf 936849888569327652) (lf 7181459523) (lf 7181459523)) (lf 819754097556504628)) (node (node (lf 10805829787) (lf 8634031088580233429044) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128261) (lf 9150621013826612281444) (lf 46734412128261) (lf 46734412128261)) (lf 15906726093) (lf 1117018061242564708)) (node (node (lf 11879620745) (lf 1080963973643943990) (lf 11879620745) (lf 11879620745)) (node (lf 8634058124478159274122) (lf 7674728314962298044424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007269) (lf 116561655005256)) (node (node (lf 132503030849709) (lf 8634031095177303195712) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 936836688792256532) (lf 48384216547396) (lf 48384216547396)) (lf 3227927) (lf 8633895967397272535068)))) (node (node (node (node (lf 1597587) (lf 8634031075386093895708) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 918844281589432392) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882121) (lf 6272586621870053474326) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 46732801187861) (lf 7379517383576880857140) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325087) (lf 8855419056655101018196) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 936849889374634032) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1053947874981527616)) (node (node (lf 2885984291) (lf 8486529193584326639668) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1103490773510832196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16040943847) (lf 136349911810076)) (node (node (lf 102816082649251) (lf 8043681238323460374586) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 6051225687487578062860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 991320) (lf 126458065109076))) (node (node (node (lf 1630343) (lf 9150638988642703196188) (lf 1630343) (lf 1630343)) (node (lf 105015642841255) (lf 1026930672914841672) (lf 105015642841255) (lf 105015642841255)) (node (lf 51683154083866) (lf 7969714100451206758426) (lf 51683154083866) (lf 51683154083866)) (lf 13422878792)) (node (node (lf 102815008792731) (lf 8633913994989921583156) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695649) (lf 1026940568519524438) (lf 141300197695649) (lf 141300197695649)) (node (lf 1974501) (lf 999906881764573252) (lf 1974501) (lf 1974501)) (lf 1117004867103031372)) (node (node (lf 11611185315) (lf 900819986804178998) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (lf 132507191877809) (lf 12080382004)) (node (node (lf 26391299260428) (lf 1080966172667199546) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750395977) (lf 6494019602851450667020) (lf 53331750395977) (lf 53331750395977)) (lf 17248805055) (lf 15301640288))) (node (node (node (lf 918820095354028164) (lf 7379562415175108132908) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 136902151184565) (lf 8486529204579442917448) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070879) (lf 7674755346455666966554) (lf 14967070879) (lf 14967070879)) (lf 954848892238331932)) (node (node (lf 15944730714125) (lf 8855337974269622157364) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 9150639022727563657306) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245291) (lf 7969885260326791331908) (lf 131407546245291) (lf 131407546245291)) (lf 125353654517846)) (node (node (lf 161635054706722) (lf 8043735279319965663286) (lf 161635054706722) (lf 161635054706722)) (node (lf 120410416455883) (lf 7453277314084833198088) (lf 120410416455883) (lf 120410416455883)) (lf 2023669) (lf 131953878499386)) (node (node (lf 11745452199) (lf 900825485033406528) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 765696601867108372) (lf 5704933395) (lf 5704933395)) (lf 3227907) (lf 9150359765465805717532))) (node (node (node (lf 401421) (lf 8634031084182186917932) (lf 401421) (lf 401421)) (node (lf 104466155389082) (lf 1117004865827766348) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 7231889380094826070054) (lf 15369789635) (lf 15369789635)) (lf 98965106982964)) (node (node (lf 10671579287) (lf 1026919677798563892) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 9150666053121420951658) (lf 125907840311491) (lf 125907840311491)) (lf 16175177901) (lf 1117021359777448042)) (node (node (lf 1351817) (lf 9150566945342316298294) (lf 1351817) (lf 1351817)) (node (lf 44535388872717) (lf 7969885227341442498568) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495) (lf 125357748158536)) (node (node (lf 132504104607917) (lf 1116998268757917760) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 909817289648668692) (lf 119311307530437) (lf 119311307530437)) (lf 3277083) (lf 7379562406379015110684))))) (node (node (node (node (node (lf 1138821) (lf 900805693153017884) (lf 1138821) (lf 1138821)) (node (lf 3959857203) (lf 1053947873035288640) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 909823886718533652) (lf 52232775721031) (lf 52232775721031)) (lf 3211559)) (node (node (lf 663585) (lf 1116987273641639980) (lf 663585) (lf 663585)) (node (lf 174826577150006) (lf 981901273039814740) (lf 174826577150006) (lf 174826577150006)) (node (lf 15772442787) (lf 7453277332776530870314) (lf 15772442787) (lf 15772442787)) (lf 1116991672695062580)) (node (node (lf 14966841503) (lf 981883681256456244) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 134700912082964) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 102265050841116)) (node (node (lf 828759099600830600) (lf 8486529194683838267446) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082885) (lf 7969930263337716285448) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575) (lf 116561923440716))) (node (node (node (lf 2483200005) (lf 1026906483659112476) (lf 2483200005) (lf 2483200005)) (node (lf 3557064724) (lf 9150503904843137646664) (lf 3557064724) (lf 3557064724)) (node (lf 136903762026697) (lf 972878684648833046) (lf 136903762026697) (lf 136903762026697)) (lf 3342703)) (node (node (lf 152837887811602) (lf 819754094670823476) (lf 152837887811602) (lf 152837887811602)) (node (lf 35738356162593) (lf 1080980466318442580) (lf 35738356162593) (lf 35738356162593)) (node (lf 15503777959) (lf 7674737344151785357360) (lf 15503777959) (lf 15503777959)) (lf 954873081494143048)) (node (node (lf 11476983971) (lf 9150639001836842729524) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 5903588682303826657288) (lf 127007486173379) (lf 127007486173379)) (lf 16040911023) (lf 116559775957036)) (node (node (lf 8633913991695816810634) (lf 8855337977568157040698) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 7010456379322219577356) (lf 14027448519) (lf 14027448519)) (lf 16711884985) (lf 786518))) (node (node (node (lf 1400971) (lf 8486313016404165951532) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925142) (lf 981894676372734024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 6494019610548032061466) (lf 122610245001371) (lf 122610245001371)) (lf 14630871130)) (node (node (lf 120407194820755) (lf 864790090944610356) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620231053472) (lf 1053967664244621398) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1974473) (lf 1071965575314260038) (lf 1974473) (lf 1974473)) (lf 116557561462868)) (node (node (lf 11611185285) (lf 8633977046484216512566) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852041) (lf 828750301493461000) (lf 48933703852041) (lf 48933703852041)) (lf 17248952497) (lf 109963377180726)) (node (node (lf 97318390243469) (lf 1116994970223116346) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858317001) (lf 909828289194442764) (lf 114912858317001) (lf 114912858317001)) (lf 140753999085758) (lf 126459138850916))) (node (node (node (lf 1433739) (lf 8043681230626878980140) (lf 1433739) (lf 1433739)) (node (lf 34638576050203) (lf 9150620998433449492552) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332622835744) (lf 972878685319921696) (lf 53332622835744) (lf 53332622835744)) (lf 1053928084040663068)) (node (node (lf 17594132365324) (lf 8633995059783214399540) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412128323) (lf 1117018059967332448) (lf 46734412128323) (lf 46734412128323)) (lf 1071986469458690250) (lf 1117012563684425818)) (node (node (lf 11879637157) (lf 8855392018564662329398) (lf 11879637157) (lf 11879637157)) (node (lf 129206509461699) (lf 936849886690279432) (lf 129206509461699) (lf 129206509461699)) (lf 2023635) (lf 12885688384)) (node (node (lf 16040583343) (lf 9150485886046581620800) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 936833390257324052) (lf 14295916691) (lf 14295916691)) (lf 3227913) (lf 8486313007608072929308)))) (node (node (node (node (lf 1204359) (lf 9150485866255372320796) (lf 1204359) (lf 1204359)) (node (lf 12148170915) (lf 9150611986836148224064) (lf 12148170915) (lf 12148170915)) (node (lf 4353854988144777773126) (lf 122058139484180) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326247)) (node (node (lf 1812111379) (lf 1053936877919010860) (lf 1812111379) (lf 1812111379)) (node (lf 12953575611) (lf 1053958868151484500) (lf 12953575611) (lf 12953575611)) (node (lf 6778798148) (lf 972878685991010346) (lf 6778798148) (lf 6778798148)) (lf 981884783653765174)) (node (node (lf 106113677910173) (lf 8855419039062914973748) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311429) (lf 1103500666968145956) (lf 125907840311429) (lf 125907840311429)) (lf 132507192090855) (lf 10469687324)) (node (node (lf 1342130966025822242) (lf 9150666024534118629430) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 130305886871693) (lf 792710503452540940) (lf 130305886871693) (lf 130305886871693)) (lf 2023655) (lf 125358016593996))) (node (node (node (lf 11074117765) (lf 8486529180390187106332) (lf 11074117765) (lf 11074117765)) (node (lf 134152768102564) (lf 8412670170690432434248) (lf 134152768102564) (lf 134152768102564)) (node (lf 136354006204616) (lf 6051252716781923729434) (lf 136354006204616) (lf 136354006204616)) (lf 10470088732)) (node (node (lf 100066162565254) (lf 8855256909476329340980) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362469408) (lf 8855464092651374805076) (lf 4362469408) (lf 4362469408)) (node (lf 1892581) (lf 909831590682116158) (lf 1892581) (lf 1892581)) (lf 1026930675532202056)) (node (node (lf 15235113123) (lf 7822284278442500816950) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 101164196724744) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7584202800) (lf 125355869110316)) (node (node (lf 26941055131685) (lf 954865382027067450) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7969687071156861091852) (lf 14966972619) (lf 14966972619)) (lf 2007277) (lf 16107044950))) (node (node (node (lf 42333143932933) (lf 7527091331768779194412) (lf 42333143932933) (lf 42333143932933)) (node (lf 106115288719541) (lf 8855419050058031251528) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489179290) (lf 891813891624452122) (lf 122060489179290) (lf 122060489179290)) (lf 15704612970)) (node (node (lf 8043492070650799079562) (lf 7527172400960118521908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 1117024657037197398) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 999913478834339920) (lf 61030076604459) (lf 61030076604459)) (lf 1053958870097805396)) (node (node (lf 99517413499013) (lf 918834385313693750) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 7969714090555602108424) (lf 119310502109321) (lf 119310502109321)) (lf 974947) (lf 125356540198966)) (node (node (lf 1062946280693907620) (lf 9150620990736868098106) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131955422773452) (lf 7674728317161321299980) (lf 131955422773452) (lf 131955422773452)) (lf 2105593) (lf 136354877866086))) (node (node (node (lf 1695879) (lf 8633977040986658373676) (lf 1695879) (lf 1695879)) (node (lf 32438948806682) (lf 954875277631717452) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181475939) (lf 7969885240535582031904) (lf 7181475939) (lf 7181475939)) (lf 94567328907308)) (node (node (lf 87971467575436) (lf 954862083492184116) (lf 87971467575436) (lf 87971467575436)) (node (lf 42336097181701) (lf 1117021358502264928) (lf 42336097181701) (lf 42336097181701)) (lf 1071985919098699946) (lf 128651921014880)) (node (node (lf 1515687) (lf 1026920777310191670) (lf 1515687) (lf 1515687)) (node (lf 8634004080183119200394) (lf 7453340364479616499720) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1728691) (lf 131954281152576)) (node (node (lf 7583703085) (lf 954868680561950784) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 855771894291628052) (lf 1744981) (lf 1744981)) (lf 3277077) (lf 7527091322972686172188)))) (node (node (node (node (lf 1335435) (lf 954848889352650780) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 7822338331533634011208) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 972888576092618772) (lf 66526426882133) (lf 66526426882133)) (lf 3260715)) (node (node (lf 12013756563) (lf 9150620983040286703660) (lf 12013756563) (lf 12013756563)) (node (lf 105015911309487) (lf 8412697198885266473044) (lf 105015911309487) (lf 105015911309487)) (node (lf 125909316706469) (lf 882806693846089776) (lf 125909316706469) (lf 125909316706469)) (lf 954868683179196480)) (node (node (lf 12886220958) (lf 1053941275965521972) (lf 12886220958) (lf 12886220958)) (node (lf 8412634141899923931268) (lf 134703731900490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194343) (lf 126454307012636)) (node (node (lf 102815948431523) (lf 7527172404258653405242) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 972854491231715340) (lf 130305886822541) (lf 130305886822541)) (lf 8121139288) (lf 119860995244116))) (node (node (node (lf 1122439) (lf 8634112140179386712092) (lf 1122439) (lf 1122439)) (node (lf 65424633159703) (lf 9150539933640156676168) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 7305631313796454940698) (lf 52232909840411) (lf 52232909840411)) (lf 12080734260)) (node (node (lf 1270046982634954770) (lf 7822257255745224917044) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 141300197744801) (lf 9150639019429028773972) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892553) (lf 909834889216999492) (lf 1892553) (lf 1892553)) (lf 954875280517398604)) (node (node (lf 55528894341157) (lf 8633941017687197483062) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 972852292208459784) (lf 48933166964805) (lf 48933166964805)) (lf 17248952559) (lf 105565196386356)) (node (node (lf 26391299309604) (lf 8855392020763685584954) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 7305631306099873546252) (lf 16040845519) (lf 16040845519)) (lf 17249001663) (lf 126458467762266))) (node (node (node (lf 112711552835717) (lf 8633895976193365557292) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 1053952271081799752) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 7453340374375221149722) (lf 53332690034775) (lf 53332690034775)) (lf 819740903148535836)) (node (node (lf 1286173) (lf 900818887963639860) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 58830449360938) (lf 7674755366246876266558) (lf 58830449360938) (lf 58830449360938)) (lf 1117009265149542484)) (node (node (lf 8412526040113556504708) (lf 8855355989767643299894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7969930299079227113608) (lf 7453250292487068925960) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 811059) (lf 116560715481146)) (node (node (lf 11879702699) (lf 7822320312737077985344) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 765694402843820052) (lf 5839167571) (lf 5839167571)) (lf 17249018049) (lf 8412490002516081475612))) (node (node (node (lf 927837191354269830) (lf 954857684774584364) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 102816351084699) (lf 1117004865827684428) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459491) (lf 972878685588357156) (lf 7181459491) (lf 7181459491)) (lf 900818890580885556)) (node (node (lf 10805829783) (lf 8855392017465150701620) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 9150639028225121796196) (lf 112713432342723) (lf 112713432342723)) (lf 15906726061) (lf 1117019160485757030)) (node (node (lf 1450149) (lf 1116992771199778870) (lf 1450149) (lf 1450149)) (node (lf 44535388921925) (lf 7969876220142187741192) (lf 44535388921925) (lf 44535388921925)) (lf 2007253) (lf 13422477384)) (node (node (lf 16174686383) (lf 8855392024062220468288) (lf 16174686383) (lf 16174686383)) (node (lf 48384216547348) (lf 972865486348091412) (lf 48384216547348) (lf 48384216547348)) (lf 3277079) (lf 837755299040804892)))) (node (node (node (node (lf 1597603) (lf 9150539909450900865052) (lf 1597603) (lf 1597603)) (node (lf 1482805) (lf 8412634141893413404744) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 7453178242589612261398) (lf 53332287332425) (lf 53332287332425)) (lf 3244383)) (node (node (lf 46732801122309) (lf 7527091336166825705524) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292335) (lf 9150566961834990714964) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 972878686393663536) (lf 1892455) (lf 1892455)) (lf 1116998269764829248)) (node (node (lf 2886000675) (lf 8634103146174271488052) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 1103500669115629636) (lf 56629748359235) (lf 56629748359235)) (lf 131407411994799) (lf 98967589650476)) (node (node (lf 129205167055019) (lf 900822186498523194) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062963875027697804) (lf 6125012663782550487052) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17249018103) (lf 128657088397396))) (node (node (node (lf 145140366778372) (lf 9150666010240467468316) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015642841239) (lf 1035937872303800392) (lf 105015642841239) (lf 105015642841239)) (node (lf 51683154018330) (lf 6272631660065350516762) (lf 51683154018330) (lf 51683154018330)) (lf 14228185172)) (node (node (lf 120407194837147) (lf 9150422829054728552500) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197630113) (lf 125351037239382) (lf 141300197630113) (lf 141300197630113)) (node (lf 16711983305) (lf 909835988728627270) (lf 16711983305) (lf 16711983305)) (lf 116557292945492)) (node (node (lf 12148056227) (lf 8043681236124437119030) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 7969669054559328321544) (lf 48933166964745) (lf 48933166964745)) (lf 16175177937) (lf 125356405981236)) (node (node (lf 97318390292645) (lf 1116994970223034426) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 828755799320117260) (lf 62127843418185) (lf 62127843418185)) (lf 16577847487) (lf 15435874400))) (node (node (node (lf 918828891447050372) (lf 7822284272944942678060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711622837) (lf 8634103157169387765832) (lf 16711622837) (lf 16711622837)) (node (lf 122610177917086) (lf 7453277327278972731424) (lf 122610177917086) (lf 122610177917086)) (lf 85770967449628)) (node (node (lf 18143888187405) (lf 9150485879449511854132) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 9150666044325327929434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411962059) (lf 7969930296323065118788) (lf 131407411962059) (lf 131407411962059)) (lf 128652189450326)) (node (node (lf 12282290339) (lf 954863183003811894) (lf 12282290339) (lf 12282290339)) (node (lf 129206509478091) (lf 7969786148149640167432) (lf 129206509478091) (lf 129206509478091)) (lf 2007267) (lf 136351925076026)) (node (node (lf 12819226795) (lf 8412616123096857378880) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 792718200033984532) (lf 6107619411) (lf 6107619411)) (lf 3260675) (lf 7379508363183486566428))) (node (node (node (lf 270345) (lf 9150539918246993887276) (lf 270345) (lf 270345)) (node (lf 102816283967642) (lf 9150611993433217990732) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 7453277330577507614758) (lf 15369789603) (lf 15369789603)) (lf 1026919680147488820)) (node (node (lf 12819095707) (lf 1035926877187522612) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 134702523547656) (lf 125908377182403) (lf 125908377182403)) (lf 15906676941) (lf 1117024658043895920)) (node (node (lf 12416589961) (lf 1026920777310273590) (lf 12416589961) (lf 12416589961)) (node (lf 43985633099844) (lf 7674755336560062316552) (lf 43985633099844) (lf 43985633099844)) (lf 8121147479) (lf 126457259802696)) (node (node (lf 16174817457) (lf 981890278326222912) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109380) (lf 765703198936973332) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293467) (lf 864776896805077020))))) (node (node (node (node (node (lf 1204357) (lf 8043681221830785957916) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 1116998268757999680) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 108863999754260) (lf 52232775720983) (lf 52232775720983)) (lf 3227943)) (node (node (lf 663601) (lf 981879283209945132) (lf 663601) (lf 663601)) (node (lf 106115691405495) (lf 116554675699796) (lf 106115691405495) (lf 106115691405495)) (node (lf 8634112179769926238370) (lf 891813892698193962) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 954863185621057590)) (node (node (lf 1318945) (lf 8412697181293080428596) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 134701985955860) (lf 117111478853765) (lf 117111478853765)) (lf 62129856929895) (lf 105563585773596)) (node (node (lf 1400875) (lf 9150611981338590085174) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 675616911396077580) (lf 130306155323595) (lf 130306155323595)) (lf 2040055) (lf 13690912844))) (node (node (node (lf 9463472261) (lf 1035913683048071196) (lf 9463472261) (lf 9463472261)) (node (lf 1098979476296319140) (lf 954873077937373256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354006204616) (lf 7969876227838769135638) (lf 136354006204616) (lf 136354006204616)) (lf 3252619)) (node (node (lf 819742003734659206) (lf 8412535051706494795828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362584112) (lf 1117009263874277460) (lf 4362584112) (lf 4362584112)) (node (lf 9076870067985174806694) (lf 7969885249331675054128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223178824)) (node (node (lf 12013854883) (lf 9150666023434607001652) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 7453115184498247565320) (lf 927851487757353094) (lf 927851487757353094)) (lf 8855513644349823500462) (lf 11543429164)) (node (node (lf 8633913990596238000266) (lf 9150485882748046737466) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 7305604284502109274124) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812229816) (lf 15301640278))) (node (node (node (lf 1663115) (lf 8633886968994110799916) (lf 1663115) (lf 1663115)) (node (lf 9076626847213796245654) (lf 8412697192288196706376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 7010528444612839030810) (lf 120410684874907) (lf 120410684874907)) (lf 1106016)) (node (node (lf 120409073901723) (lf 8486367063997741006900) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153027619828400288) (lf 1080989262411497558) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2040009) (lf 936859785516154954) (lf 2040009) (lf 2040009)) (lf 1026937272333533268)) (node (node (lf 15369347237) (lf 8855337975369133785142) (lf 15369347237) (lf 15369347237)) (node (lf 396360752573235268) (lf 7305631303900850290696) (lf 396360752573235268) (lf 396360752573235268)) (lf 16174948529) (lf 116560447045686)) (node (node (lf 130304007577741) (lf 8486529196882861523002) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 936849886958714892) (lf 132505178595533) (lf 132505178595533)) (lf 140753998954686) (lf 131956697071716))) (node (node (node (lf 1695883) (lf 900814489917128748) (lf 1695883) (lf 1695883)) (node (lf 32439015923739) (lf 8855491107652069310536) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332220182560) (lf 7453340377673756033056) (lf 53332220182560) (lf 53332220182560)) (lf 1116978478555529244)) (node (node (lf 88521223397517) (lf 9150503893848021368884) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 1053968763756265568) (lf 55531042021443) (lf 55531042021443)) (lf 1071986469458690218) (lf 125353386082400)) (node (node (lf 12416508069) (lf 9150539923744552026166) (lf 12416508069) (lf 12416508069)) (node (lf 129207314800843) (lf 972878683709308936) (lf 129207314800843) (lf 129207314800843)) (lf 2023603) (lf 125357211287616)) (node (node (lf 1450033) (lf 7822338327135587500096) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 972862187813158932) (lf 14698569923) (lf 14698569923)) (lf 3260681) (lf 8633886960198017777692)))) (node (node (node (node (lf 1335431) (lf 8486421093999130017820) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 9150620994035402981440) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 936857579513495572) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 1812127763) (lf 1116987273641721900) (lf 1812127763) (lf 1812127763)) (node (lf 12953575607) (lf 1080980466318360660) (lf 12953575607) (lf 12953575607)) (node (lf 6778798116) (lf 7969849217236121141290) (lf 6778798116) (lf 6778798116)) (lf 100064618610742)) (node (node (lf 105563922088092) (lf 9150566944242804670516) (lf 105563922088092) (lf 105563922088092)) (node (lf 125908377182341) (lf 1103492971191943216) (lf 125908377182341) (lf 125908377182341)) (lf 16175194347) (lf 119857237147676)) (node (node (lf 1342130966965346338) (lf 7379562422871689527354) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130306155323589) (lf 101164465160204) (lf 130306155323589) (lf 130306155323589)) (lf 2023607) (lf 131955086458956))) (node (node (node (lf 13221601413) (lf 8634103132980131954716) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 8486457146985404858440) (lf 1499191) (lf 1499191)) (node (lf 16644776136) (lf 6272613645666841002010) (lf 16644776136) (lf 16644776136)) (lf 10470121500)) (node (node (lf 819742003734659206) (lf 9150404814656219037748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 1974503) (lf 936853188446388286) (lf 1974503) (lf 1974503)) (lf 1053952273028038728)) (node (node (lf 8338730055520019054755) (lf 864791189785149494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 891787497707831304) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129789599792) (lf 126455380754476)) (node (node (lf 26941055131661) (lf 8412670162993851039802) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 6272613637970259607564) (lf 16040714443) (lf 16040714443)) (lf 17181868268) (lf 16643981398))) (node (node (node (lf 42334217805837) (lf 7822239236948668891180) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 9150566955237920948296) (lf 12416639157) (lf 12416639157)) (node (lf 120410617757850) (lf 909828290133966874) (lf 120410617757850) (lf 120410617757850)) (lf 16107233392)) (node (node (lf 8043618172539944263818) (lf 7822320306140008218676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 1026940568519573594) (lf 14161584323) (lf 14161584323)) (node (lf 60480320979018) (lf 999917876880851032) (lf 60480320979018) (lf 60480320979018)) (lf 1053958870366240852)) (node (node (lf 125906229502117) (lf 918834385984782390) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 7453223270889304653832) (lf 13490495625) (lf 13490495625)) (lf 974931) (lf 126456051843126)) (node (node (lf 1062946280693907596) (lf 9150639005135377612858) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422773448) (lf 7674737324360576057356) (lf 131955422773448) (lf 131955422773448)) (lf 2105585) (lf 131957099724906))) (node (node (node (lf 1433759) (lf 8855337969871575646252) (lf 1433759) (lf 1433759)) (node (lf 105015911276715) (lf 9150539935839179931724) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 7674755349754201849888) (lf 7181492323) (lf 7181492323)) (lf 1080958477897957420)) (node (node (lf 10537353356) (lf 8412670159695316156468) (lf 10537353356) (lf 10537353356)) (node (lf 55531042054213) (lf 1117024657037197408) (lf 55531042054213) (lf 55531042054213)) (lf 16175177963) (lf 136348502524000)) (node (node (lf 1368201) (lf 1035927976699150390) (lf 1368201) (lf 1368201)) (node (lf 8634058124478226456714) (lf 7969849198544423469064) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1108019663920054450) (lf 136352327729216)) (node (node (lf 7583834161) (lf 8412670166292385923136) (lf 7583834161) (lf 7583834161)) (node (lf 48933972369429) (lf 891800691847462932) (lf 48933972369429) (lf 48933972369429)) (lf 3293461) (lf 819740900531290140)))) (node (node (node (node (lf 1597579) (lf 8412670146501176623132) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 918844280918343752) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 972891874627551252) (lf 53332287348809) (lf 53332287348809)) (lf 3309867)) (node (node (lf 14161240211) (lf 9150638997438796218412) (lf 14161240211) (lf 14161240211)) (node (lf 12819325111) (lf 8486484175180238897236) (lf 12819325111) (lf 12819325111)) (node (lf 15906676933) (lf 891813893100847152) (lf 15906676933) (lf 15906676933)) (lf 981890281211904064)) (node (node (lf 12886220956) (lf 1080962874132398132) (lf 12886220956) (lf 12886220956)) (node (lf 8412670170696942895236) (lf 134704134553680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16175194319) (lf 128653330300956)) (node (node (lf 129204227498147) (lf 7822320309438543102010) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697860) (lf 5682272791614206427148) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 991350) (lf 14227865684))) (node (node (node (lf 1237127) (lf 8855473069064303984668) (lf 1237127) (lf 1237127)) (node (lf 531458844581576742) (lf 981894675970048072) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033349713947) (lf 7453205266386399789082) (lf 50033349713947) (lf 50033349713947)) (lf 12214951990)) (node (node (lf 1270064574820999186) (lf 837768493180338228) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 106115288670369) (lf 9150666041026793046100) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081637) (lf 936856486981271620) (lf 16712081637) (lf 16712081637)) (lf 112159514869836)) (node (node (lf 10773132750418740527108) (lf 7527172402059630149686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 828744803935240200) (lf 40136939708425) (lf 40136939708425)) (lf 16175194321) (lf 109963242962996)) (node (node (lf 26391299309580) (lf 9150539925943575281722) (lf 26391299309580) (lf 26391299309580)) (node (lf 8781650092566125297862) (lf 7674566187574735667212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17248936159) (lf 131956025983066))) (node (node (node (lf 112711552966797) (lf 9150404810258172526636) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 1080973869248675912) (lf 16711622839) (lf 16711622839)) (node (lf 192420910940246) (lf 7453367395972985421850) (lf 192420910940246) (lf 192420910940246)) (lf 900805696441352220)) (node (node (lf 18143888236565) (lf 8412616116499787612212) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 8855464095949909688410) (lf 15235342531) (lf 15235342531)) (node (lf 495454789460115498) (lf 7969930293024530235454) (lf 495454789460115498) (lf 495454789460115498)) (lf 119856096297046)) (node (node (lf 1368103) (lf 9150503894947532996662) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (lf 679987) (lf 12482953274)) (node (node (lf 12819243183) (lf 900825484362317888) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 855766396733407252) (lf 6107603027) (lf 6107603027)) (lf 17248952513) (lf 8486276978811053899804))) (node (node (node (lf 106505) (lf 954857685445673004) (lf 106505) (lf 106505)) (node (lf 104466155454634) (lf 9150566957436944203852) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 7969849213937586257956) (lf 15504023779) (lf 15504023779)) (lf 954862086109429812)) (node (node (lf 12819112095) (lf 9150539922645040398388) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853827) (lf 9150666049822886068324) (lf 117111478853827) (lf 117111478853827)) (lf 16175177957) (lf 1117019160754192486)) (node (node (lf 12416491657) (lf 981884780768084022) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 7453376393276635529224) (lf 44535388921869) (lf 44535388921869)) (lf 2007221) (lf 119860189937736)) (node (node (lf 12953460909) (lf 9150539929242110165056) (lf 12953460909) (lf 12953460909)) (node (lf 46734747664404) (lf 1071944679626637332) (lf 46734747664404) (lf 46734747664404)) (lf 3293463) (lf 8412553052910864777244)))) (node (node (node (node (lf 7158066364012550996100) (lf 1053928081825906716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557179428) (lf 8486421118188385828936) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769429) (lf 7453277321781414592534) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 7822239241346715402292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819292319) (lf 1026937269984690260) (lf 12819292319) (lf 12819292319)) (node (lf 61029808136231) (lf 7453340386469849055280) (lf 61029808136231) (lf 61029808136231)) (lf 918844284206678088)) (node (node (lf 11476967587) (lf 9150611980239078457396) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1103500669249847366) (lf 56630687899719) (lf 56630687899719)) (lf 16040943823) (lf 100067101294636)) (node (node (lf 129205167022243) (lf 8412616119798322495546) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062962225558880396) (lf 6272586616372495335436) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303956299993) (lf 131955623329876))) (node (node (node (lf 109960357789828) (lf 6715425585324827770924) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505322647) (lf 1053952271081717832) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033282596890) (lf 6493992588950267789338) (lf 50033282596890) (lf 50033282596890)) (lf 14228217940)) (node (node (lf 102814874558611) (lf 7379562419573154644020) (lf 102814874558611) (lf 102814874558611)) (node (lf 869299194036617376) (lf 128649974775894) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040037) (lf 936857586492899398) (lf 2040037) (lf 2040037)) (lf 116557561380948)) (node (node (lf 125905692565667) (lf 900819987475267638) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 5903651732698609958920) (lf 48933703852101) (lf 48933703852101)) (lf 16175177905) (lf 131953475846196)) (node (node (lf 97318390292621) (lf 8634058113476532584506) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 7674611223571009454092) (lf 62128917192781) (lf 62128917192781)) (lf 16577716415) (lf 15704342624))) (node (node (node (lf 918828892453707914) (lf 7527172396562072010796) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16711688377) (lf 8855464086054305038408) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 891813892027105312) (lf 53332689952801) (lf 53332689952801)) (lf 1026906486007955484)) (node (node (lf 17594132414484) (lf 918833286473154612) (lf 17594132414484) (lf 17594132414484)) (node (lf 1613893) (lf 1035953265466703968) (lf 1613893) (lf 1613893)) (node (lf 131407411962027) (lf 7969930297422576746566) (lf 131407411962027) (lf 131407411962027)) (lf 131950455947350)) (node (node (lf 12282355879) (lf 8412670160794827784246) (lf 12282355879) (lf 12282355879)) (node (lf 120410282221763) (lf 882806691161735176) (lf 120410282221763) (lf 120410282221763)) (lf 2007251) (lf 109964048269376)) (node (node (lf 16040452267) (lf 8486403099391829803072) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 101165404733460) (lf 6107586627) (lf 6107586627)) (lf 3293443) (lf 7822230220953321111580))) (node (node (node (lf 401417) (lf 94564443144236) (lf 401417) (lf 401417)) (node (lf 1564735) (lf 9150621000632472748108) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 909828290939273254) (lf 15772475619) (lf 15772475619)) (lf 1035926879402246196)) (node (node (lf 14966579355) (lf 1053941275965440052) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 1103490769484300296) (lf 117111747322053) (lf 117111747322053)) (lf 15906676909) (lf 1117024658312331376)) (node (node (lf 1515697) (lf 1053942375477149750) (lf 1515697) (lf 1515697)) (node (lf 43985633099788) (lf 7969903241739952013320) (lf 43985633099788) (lf 43985633099788)) (lf 8121147447) (lf 128656283091016)) (node (node (lf 1080969475564880044) (lf 8634058116775067467840) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134154915848402) (lf 792726996127137812) (lf 134154915848402) (lf 134154915848402)) (lf 3227941) (lf 8486367050803601473564))))))
set_option maxRecDepth 524288 in
private def p22241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184600e83148003060c00086108c4b081c135400180fe00021a9c08306a500061a980010c49183e5c182a08beb17b42ee400183062cc406b808d000217d21a9c07f06a5056608e86030c1e05640c7822f04c60a822ffc12302a90d4e1a9807b164e060c5e243538bfe0d4c0444b8383ca170a1a9c35319d1142e2858b8299d32d8c15880f70229327e1318b5380e60a821a9c027010e00fc0c18353198d17fe2ff8b48800304740d68d69000206322ffc18318c117d60bc8b4e8bd713cc2d74001823a184c2ff85eb1b020002173cd550bea35f2000c025000204e4050847105ce12324f2c39100b90b4616882cf0add18a601681c9072a0172313c5cd1a15181e101821e826f04dc2ff86128c0b036c3034249877a0df20bbc3d705d20fca044c627011208bc124817716aa189c0bb80891b3208bc08e8d550c0a359c0c782650c21181e0468ca282ef189c044822f02ee092664f8c491b3a3212120c2410ace09220bbcd9f0c4e0224117811d1aaa18146b3818f031a06b4303826502ed189e63e86259b222d4a311cce913c9187e01d86228c370efc1be45db8c4e176a2ffc6270bfd17ae31385ea8bb318a42ec46018c3618922efc61f0c0100062ef80008bbb177400045db8bb600022ecc5d9000133fe0228d3099f30114699436b808e0daa030c04100c10176020805c845715dc115436d808e0db21b8c04706e1058e01c8162835301140d441a1808a06820d1c0450345069602281a48c57011467f41a7808a069a1ffc57507fd0ca601d8328815f00dc057405b8082016a02cc04100b1017e020805e815300dc054449b8ae6126a201c57508050ff62ba83fc880315d420042298aee08a2116c5770459089e2bb82268b4f15c42d34617808633e2066c0430199032e02180ca81a3010c068432b80760caa196c03b065917f62bb8d1c869b0b4c68c428580560d32044c2850112327c6d0808318cd0a0e27e85ae814f2cc406d8b2681130a141418c4918fa3214132811d031e185c30f85fd01123174602808d01ae02d2044c03701ea029c0448daa8507368c1418b548c33120c00f40ab806e02aa141cda31b522d4c141861180fe2d0a141c283023a023465180d700fe2d22141c11d04ca063c308862b0c320a0c5f84dad857616bc27e825902a936ae65180d5022136a66d08284815b00dc0564da39b46060c64c4da39b460a126d3c5010399368e6d081831b45369663080d71811368e0418c609b4300dc07a80ac994709942fdc5fb01690a1665182850c0f060c65642858c0e312463e8c85183e099408e8233050a063a303cd910c0e367e0c18c88988314041cb46079b3e3074119811d1aaa181c3138613031a06b40bbcc4102ee313a6cfc11d04ca063c30986270c0e35540c18d8e9b3708cc6be4d91830631fa651cd9b194636446cf4283854a0a0a6cfcd9f168601fc6244d9f9b3a2d546424ca398fa2d4e03f8b52850b1844315861905090cbe651803b065d3676132811d031e184c31386071aa92d5603f8b549b37327c6ccc07f16d902e605c85fb8bf6063a6cbc3311b2b16942174d9389ea073a30ac5cf0b9117ee30a85fa9b2308cc60f807f1671363e63f82331841028e04580a29b1b08142ac4d8b8762129a311c3a500e907d60fa80748bdb188c2f64d8981aa043a6c3c04503aa01d21b7c04706dd3616059862e86e7011c1b94d838b0a1562133c2670ab1360630f86169aff01cc1e74103806e040c0544d7d811e028a6b5c3dd08aa10ea30ac6230c291e7602081c51ad51c5e3ce809b0e2d35ee10282209af308141364d7782ca090a6bac20504d535ce1d480749ae3081410f460f8c52183a6b7c10500e935b631386068bcb189c2f24d6b805a01626b4c11d1aba06343028d678c5618426b2c041004e01626b1c02701dd35860808d5f806e08e40564d5d823a056a6adc0471aaf0e8c03a45f38c4e17ca2f8c6290be1182631185fa8c0718a430140cf8086033a2fac5f50c46182268bc0451aad182e0238d168bc317843054d5988da133a6abc1dd0349355608e81589aa70ee41cb40d38086034a6a8c57b0b2d04a62e785150b89049e09381290add353e1e184609a9b0b7c1d04d4b8af616526a1c5771a8535260f382a68b3310642cc4d4787aa0fd26a2c581063e10326a1c2090451350608482a899c3105c18f8ce09a7f17542b8825f0b4d34f62c385c49a7702542b74d3984f209ec10b81a29a6f15bc69ac0190036121a699c1dd034134c60ed81a29a5f13f418483969a5b13cc1b183969a57104c694c3d507e5349e13c827d008a047c0ee81a29a4b0a3413c4d0585a634121d5c04707560b4c1b94d238aee09641134d218ba216ba68fc07102210c9e01d8326807f00d401f4d1d8416089a68dc06700da007a091c121024615ba68cc03b07560c9a68bc3ad06e534562d284309a2703d40874d11876a01d2687c0f908b90d3601a834d007d343603481129a1715c42c385a69a130e9c1e74d078b0e16342644d05808e0eac1b54d038abe16ba680c359087133fe09281a099fb14042d74cfb86b210fa67cc097019933de2bf859899eb0f8c1f2801e99e716642a8821e99e307ac2984cef840e0a041344ced88aa33ae1ee843899d333a420c841b13b533a64eb842313f127964fd8a07082e2792673c1eb036933961de83c314f5) (ReplayFast.packedGroup 6 0x2eba332cda90cc92f5620f8b1497a7010402180ee97a3011c0218dba970f2f545c382b117ad18fe3178635013618fa5c3cbd1170e03645e94bd597aa09945e84dc3813608826e0c46d03120d6426a4dbf8082010c0764c3f808201140218b9b187a06bc61f4dbd826235c26ddc3e1089d36e62e885c6985f13ec0e74bdb808201140218b9f185e03745ed4da981661b8a2fbc047008a17da5f6c46d091d2ece6d48bed01b62eca6dbc5770b5d176608e85d89b6b02cc1354db3879e0e7234bc2810ba21a5a6d8c01300c602ba6d7c41f19ed2eae06e80d7175536ae20f83d707e936a606b80d917212ee606d8bb89b4b00bc02e4da3831209a26d0c5a91b3f04ac096856e9b3b16a410b8d9b8ade04b413e4d9981fa09cc0654d8981ee01d26c0c0f900e935b665c8341199535861d9832c837b07540de811f0341357e07b81d705660a82014c029007d357617784929aab0f5c21d4d3388da1242698cd1900ea010c13e4d1d83d60a9a68cc0451a27077403a4d11812a034a0c5c11b0362062a66ac49b09fa13fc0304cad81f602440574ca381fa09cc0ee82a0838f071c02e4c9f850e084413b4c8980ae03c2637c3d508220fd2634c46b0ab1319e235848e98c307dc1634c5b84ba08a262cc143044d27362cb89cc98af17542d74c5585fe100a627c3e107f930de27785ae8ba7174c2d7431b826a06e2188c31100160c6a614c1eb18430f0c2984c1d805e0e2c1668312982715ac24d4c0987c20ffa602c20b04f92fc61f0840097c7053c1154bcb841608aa5d4c0571707030c0774b81883e16525bfc14b04592df6184849a96ef066413e4b6d882a0fd25a7c47909c92d261b184489673030c2254b318bae07f41634b278bae16ba58ac3f51603153c2ca4621828608aa30fc47d08f6007a30cc3e1089107ce0f980748c27170c302c55b0b5d038e04d80e28bf7141426945f3882a16522f8c19909cd179620f85e38afa16522f0c5750b5d14ee0cc82768a1707ec2a5447184b208b2203c5790b290f7e0fb82c086930efc1bf431d82120382173c46d09a90b5e1eb843e847f010403a423d805e016a118c47f09c908be07d809101950716280839e831f13c42f8417d8196033c04b844882b30404054410f890a186207ac43308b902e6243856e814f075c0ff40a58b1e170a047c2d705aa15ba000c001011e05fc644408f980a0004052807d010201dc0478c3718b62ea45f180410042029c0eb82b301ee187c0ac8c590bc600f4198833718ae151c1c883d0814f31540518c1d189e03d415b8114814708cc051408f814a01dc000808f02fe2f12047c0a5180a0004053807d011e05fc630408f810205fc6048cc703ae03dc020861f056605642f18021007a0cc404685e9023a043c06a808f0bf602846108263162a32f41f682a1066e08fc11e80b91969043e07b82b3021d02e6017839105a20c4a053c0a5010201f4602811d014e319c5f88c6f04ca0234010818f0c2617946b685db059200f46ae8331063a127405c8c68814f02940408c050002029c0bf8c09011a00840be8cac831b0af42d7417d823a09940c786130bca35b42ed803d1aba0b24198831d093a32f405cc3a50651029e08e8cd518260994046818f1946184c06a85f31b3630a46c08cc6814b00042f08c050002181405280b9014e2c9c03c8b49011e355205cc17d01722f1403c8c60817305f415980b901de344a05cc0f7056636240478c20814b060459880b9193e2d8c05c8b49010a2df4046811d0bf6098c0eb82af1ac205c459c8b4f0146009411782a100e204145c0818d0be6176c05282c9080e102c5bf8b7706920c9a0c6c6130c4206340d581ff0a5214ec28540b996c62c040e28b4f004a03dc0468b83167204741738d5f046a08c4131818f0172184c6b685db1aba11c41ef855885730ae42d74605980a00043028d31180a0474000860502fa34ca302cd991b4a36645b180d51a3a2db46898d190c0a2f2a5b6c11d16da2f146b281ab031a184c6568d11184136666cc817d193d366606a8d8102fa2db65b68b3904660b9a6c8c5170b85363e10482269b0303d415b810e9afb13cc2754605823a2f143028c089acf147c2e14d5f83ae0b9c1178b63055e0a826aacb391ac22d8a5a1c4ef0bef143c274408f81ee0acc0eb811d011e17ec13182a1045e0b9a2f0cd5f1685028e05185f70bc235526afc17d189d347602480d501b6029c68e811d04ca063c3098d6d1abe344c15b8c089abf05f46c78d549a672db4651808d166134c6656811d194602346044d1d82fa32b268cc1f71ac934462f98d9a993f2d2406b8b308a8315242a085ae993311ac2484c8580e60f2a63fc4f90b5d31f608282a0838b0acc0eb802d038a01740ff8c5d89f231262e785ae983f099405a4c0598fe05fc0004b5b842209f2145c28b00e92c3e0828b0e86a7144403a400180020d4c64c4b5585a20c5a587c1e51a21180e1d8832c8be311e4275432f89de13aa190c3b1064d022624a856e800302240c1800118fa2d6c190807d18b90c866248c851706307c602802116aa023c15880f7023a0b9c1178b0f007a178c2f8860302b217640528d5d00e60b24190849d065d2c3e15880f7161e0cc408780d50bf6327c685c3cf1953150c29e85ae96ab02046544001830600045aa4ce9840a09a25c1c0f71abd)) (q (ReplayFast.packedGroup 6 0xa0a2a8c55104412cd62f18640846b08d42ca440988121902599cb3506722cca34ec66702121a72034c06902292e5e65f8b91866e32da5c5cb8b186a036c5da4b8b81ba035c5d34b89892e16ba59fc36309c92ca6280805707411cf61e1864706721cf42cd86fc8e7b173c199833b06720cc401a873d16ea191c21746ff80da004437f4b2587ae0fca39ec01100060cc439e84bb062d1cf6198873d0bc12c8e5918b2b164203645944b2396462c9406d8b3e9647037406b8b22970f04d4249473d8022000c27c849706291bfe27c84ef06d91bee3788b608def080c34446f3820e118a36fc4c30dbd1bc619d834119651b2627f8d208c9f13fc2d746478d921b9426186470786193a372c4c70c751b7636e8411083a1a9a36ec6ab08261b62364c6c90dba01b40348035022a131c26183cf0dc62e1403e8c708dc7191c31d84170c811b7612f86c90c4d14f62d7806d0a791b6e0368d0a8daf0a3416246d5807200dc14b821104951b2620786c88d9f304c11346c988c2191a362c58118d11b062b4856d025d1afe0d486bb842209e207dc0fb0151009e013803e8653346c194460d8b9e3642300c071022914261c582cd06d513362c785c48887110c06941ed81ce01620adc49f099a04740ad8d690c1a07b4300850889bb0ebc26e82db06d918f6054824a8c671cf4389809b0f3118b6316863d013618ca35cc0b30875145628a86b78b1a170a35ac58b04ae169a359c2ef0d2f11b424646918b1e0a3c6dc468d85d61232345c48f0ce315342cb466f81ee3462335c363073d19a6235848c8cb7083c115464b8a0e18e623784ce8c6f140402b81ce896f04c4247426584ca012a1cdc041008a13fc0a781d084cb010402281f70286072a0b3c1430459012e31c804b096e059c31b8207073609945e886e50ce20104021864b0d760104021804f01662e8a132c067008e010432d86fb09e60e7c132839c8cb719c40c48bd10dca0104021826d0166192e07786688c8704d40da439b809612dc3388637040e059c36a86430cd6192c33786fb0312368c13f85d10d121bdc2c685c50a0a134423686f309fa1bfc3788067073612ac1e7439b808e0104022839b0cb60c041e186b28d13160c23785588cdf011c02284f309d611a423f85590b061bda325c04b096e190c023804109f20e7427c83c90c9504a62c681288cdb15e413f85c48cd7011c02183d307ae113c372464b8ce201940238045002a14dc27486fb0312192c35986d500ce005c0028045095e12ec37b83290de60c5c1778c931922127c63d4643809612dc0b380670c8619ac26283cc8cd7059c02584b70ce2190c378866b098a1bfa335c6bb0daa011c00b8005008a0efc32d86fb031e1bcc18c82f1196d196e0c48c8a8c871aec36a86f100ce005c00286890d6512de25b86428c930ef42954645808e010c22644b797a6019c03184b708ba059c32d864508aa192232dc04318a636143224631878614aa25bc5d502ce011c0218bd10b0e169c207844d089e114c2b684b70c6219b4335866f0c7f0efc23046318baa169c25b8067008e010400b8005008a131c1e583130c7e196c36286b50d4a013c1dd8bbf179a062417586308c7f18fc32444b7808e010425b835106960e6225bc067008e010400b8005096e0c5c1cc839f0a7b14f41e744b780ce011c02084fd096e36ca337c4c30cdd18fe63782290c7d1a261e5831307760ba465b404b809606bc34846738afa17ca2fbc4ef0bed1996178848c8c9712bc0b1462f89ee16ba025c04b0c5d18d61ac8cec8c5f2f4c31746318d9e063c364404b8c6a012c3448bd10d1a02cc6b5868a809718d40258cf708321afa025c20717a2012c13580b319ee106436b404b97a215fc02580b30c61012e5e8857f009618c62cc86d6809709fc5e88db102ce18c431a804b00ce019403180470082011400a80431ad611742e885c70ac61634275816309e62e5c02786b68097012c103857f01aa192c5e886730dc619946b586dc8ce7081c0338063031211b46d1826d09a209fc05985050d2e193622e85c88c97011c02186cf031211b4136855901660f4c22786c0809715fc0238041008a165420c804b0dba063c36d404b8312012c5de4635883e33dc20f85950afa1a2a0d9cbeb17be03645c7416784be194c0b38639036618c2132c57505fe16bc2eb83ce836707dc0208045039604c412c85970afe35c433941af8afe165a0b8c2030441059e31c8bd304b206ac6d88047008200140228015008605c415b82b10c5e06cc0c48637035e2e245d0863f187e15d40b381551b5a2e5c0c7804f0d7106be02080b304ca19345c881af180506ce15882b70c6e010402280430c6a02cc5dd864d171606cc325464d8c7e2f44322464b970e30045fc823302ce2ff231acb9f1836311462382330366310c0b38c3c82e305c431742af826a35c20b8c00504b206ac0238041008a00540218baf03120abc5c481710c9a18d40c781550c9604d45cd42af975e0624020826517660abc5ce8bd70c992e76059864482e306bc0d880dd186205c46164b898082010c5c481af03622f740b88bd8972f2e5c5ce823317492eee02080451776036c5ff4bd7808e0114021844f089a15a427685d10b820b125d0c041008606c40d68ba0975f01145ed8baf01b2036c5f44baf97b601040228b8b01ae) (q (ReplayFast.packedGroup 6 0x10261408d74822703cc08941bf8cfa0b9c34040c5888e02c41ad835f030e011c1ab8049038206fc1c5838900aa00340628b070b521964477840917722c2407187f4960f011c058818706ae16bc2b9865911de2ee45838b099af226b2583c0b1030e2c1c04d87f59af21fd2583cb09010e2c1a5dcc91105ce2452477c191018e01d232cc67b0cba038c36140c5808e00340e08049088e031432c88ef0ae6102624d856b0ac62e5c20448ef8162061c1ab8baf0ba223bc1738817063a27ba5d7c047001a230a477c81b063a27ca006c1dd1b3203f400680748d7b35e44d9469591de0b9c47946598162061c02383570192065400f86cd0cb20b9c3638573093616bc23b86cb0d7a16045d7831d0d292ebe2ea86d3056e1652062c1c1088e03142b9849b0ad6158c5d7840903ba2e5a5d9cbf5182e117c60c4baf893611dc2b18273097613842e54b9783be172a062c049172e03125d6c55704412e7e6bc87f8972f02c40c383571192038c6bc87f905ce1fda464c0b1030e011c1ab8191018e01d446480e305ce197a32ac5cd0daa199c67b86549193038c33140c5888e061c1ab88c90032003406480c51a3206a40ef85c90ba2226659a85cb0b1a163c5b58899172e2e7c26a8cf708da229a5ccc4d50aaa11b413688b89193011c6cc88c917312e9e26a846d123d2e7e45d8cef11552e6659a85cb0b1a163c2bc8119003e06545b58595172f22f44928903115e2e5c49141198d0a04642ca48c99b32230c2828187008e0d5c2d88da1003e134c34048c38b5e156c2e348b1883a107c46e4899919222c446188c711322e5e10383d50d112dae20f874096a304242334b4f85d619a21a7c4f5069d08d60468bbc81f703fc11a4091812203ea59ec25916fd14fe2e8853e9677082c13b4b3789e22d3a04bc0ff012d14562e78514966b173469e462b83b618aa597c4fb09de13e458f805f00ba27b40058370963f2c4402e4b1786de0db41f082cd08012c4e1b7836d003a0b6459c81a69623002400581a300e60db2581c5ab0b8617242b2827308952bfe2a9843e95fb030c22649ed81861cf6225856d04f91bae1da81df00e91b7e23784d48d1704d434546db8ace09da323c2f1070117be06184e28bbf0844121453f851e133229ec20b04f113861d781df09c2149a221c2f11a6504e609c8bb91875025e04b844289c70f84225449f824a33fa204cd9f0ade138c0d440a5814a0a82202c4f309060d8427243cb879627b420a8a068797104420c89f6869f06640e64331805e016215dc02b069e00fa15bc1190d86106435e4119883e105436c40a184061562034c03706620aec03480a1056e0cf419b833b184e30ac08c807717310ade01b8035167a0ce459d86df080a2c7a050cd97014101a619880691b2a028211ac445019904e606e80d7175901a615d8bb300d2191c328406980d20aec19e859a80d301a420482ba80d300d40348b4d014200d40bf808316b901a60508b03006a2e140348035056e021c5ae40a1806a028401b8b3705762ecc0508035057604e45b28ba7081e00e45a8803b006e2da439e82350d1e09042e085bf16d6091c24f856b094e1baa11ac6470dde00d401b8b37007208d45a84139806a028457e853c823301b41c883ca814301fc15d833b066e0cc40508c9b165e3252050c33100da2eec15d833b162e028429f85450b5d0286198803b05760cec5cb8077178e2c4401b8c23011601f45ce803919022c5c010806b02ea31cc08c80a1072a06340ff80571a1902860088003062a01740508489035617bc2ef8138856b0ad42d742bb866201b401d82bb0db62c4c57f86f11a1632fa57fc2bb0db600ec1988b2f010232fa36dc2bb066200ec0bf8aff166a1b6c6538345165e3292050c0110006016c18980d501412cd615d808115fe103c5d74b1b881e166a57fc2bb00762c6c57f85a50ca2103c59a4b5982f208aa58dc03b0a7a0cc42ba8d1516352bfe57f83450686336257fccdb0682337a36dc07f05750fb62e685ae81430fb4050453d86621b6a15dc03500762d8415d8b47066214f40428b788a7b01b45cf83ce857700ec01a8aff066201a415d8b590a7a2de25acc069006a00ec15b808716b12ef601180db01412e7e01a803b15fe32a2596c56908012c7e20b841b0c8e1bba588c331163e36540368331165a0f3c588803515fa32a2596cb11165a00ec01a8b9f16c22d7c1998b6496232ef458f83311b2a2c44198803b16261b6a5decbbd06822c4458f83310076365465f4bbd96222cb458f803b1b2e32ca588c33b066e2cb458f83311b2a0cc401d8b9716221b6a5d9c40b0c812cb65968b9f9b2e2c7a599c18919dd2cb65968331165f2e7c36d4b2d98162cbc01a833b16592cbe01d8c06963f2cbc599833100da00ec1e78bbd17662c7c6544bb386622ef403683cf066e2ecc6544bbd86621b8a599c3310dc62c0e198803516061b6a36fc33100da0f3c36c852908461b7c3704b2f80762cbc5998c11068a303a599c33d0676305a597c03b006a2ccc5974bbb8a8e0f3a5d3c03b174e2eec19e833b19952eee6608345197d2c6e58f834316352ed609a822497672e7c58e4baf85be0d1a5d3c03b006a2d845b3833916c92e9627d85ae9743146c2e24b9f8022000c2ba8573062d1aee06186ba8dab163c36a4b9d98c60cec62f4b9b8ae6) (ReplayFast.packedGroup 6 0x11c1ab88f311ea1a54062862d023e126c18083270bf6129c4788507037d17ee0c383570bf519d61738675155e2a7c2ccc57d0b3119d61738a888ccf33a44d541bf837e23c232bc31f0941151600186570a89198608f849a8caf00e422583e90ad215941e9835f030e011c1ab86570cba173433080c50c5a047c24d82df0602199c28285cb04fe19d467487588ceb2eec1f9466786ae061c269466185ce063426985050b9609fc67489cb08261fda32bc65d0b9a0d5c1af835b0896157c2b285690072312409283e9030e011c33080c50c5a047c24d8301064e135c25386570ce61d02330c2e71772247c2f288fa8cbb0d5c2258565030e17ec2e1465985de34aa32bc8f9120623f45ee8d4a8a8b000c01c8545089512c625384b1064d19560fb81d28c5b06a42cec06b003d15162a285650abe0f4c2ce85cd0b431684316882908be2bb2316c41118de026c2f1883a8b43207c55f8acb0b3f026c5ea459d9a42061c2e3827f0b42167c6a0859c8b4333a44c8459f99d21fe22cecce913851526180849a8a8b157c47f8915082216bc2e685e31249135e25684e084db119c1dc8d4d07e500e622583e90ada15a42b2855f07a609e42d7803904d9117e04d8b6c807306540c881870b9e00e21c2c17112fd0ade01883a080730a5c2e685d104fe0d7c0238357007200ec173838508be031400f8687056e33da22fc2e7153e1354544854d0b310e163698385155d00ee551881b1a8227ca01cc297053617342dc85d106b60d7c023835708be12f4062801f007200ec25384d7056e102432a44d79a1a1bbc37e86670d3a1bd404d850717ed12f617384bd031a107c2098cf70fe112f64c38833092b026c0b8445f9a621bb437c84130cc5111e5088d411075104e20f840981360fd2136c44b0abe16bc2b68279032a0fa42b4835f030e09b21c2c0c5003d09b62e68297008e0d5c1c282e70812007c06286951772247c13688a688131a1433b86790afa04621c2c91511e62494455826d96d633da062c30d02a2126a01ac0f300e9000e058818706ae000c1c2826d006a1fd46bc84d5018a26b2136c357030e22dc48a84d50aaa09b21c2c35b008e23bc33d865d0d86026c36a81710d1d063617384d5153e2094062c5551b8500d66bc89c2801b1de420987a4800703141ad8047175e000c1c2800d031a00d215fc10708cd0af604d8224831b06341e784ab09c2172c2b181db828e126a0dfc46f09ad022620f8d4a806b00d4023835b001a000c1ab80b1030e076c092822f077202c40c38089037e02c40c382e70b42026c2e68d791396107c15c83f4837f02c45cf809b037e117c20f8b511af217444c841bf81622e7c2ea8bfd17ad02265cc88bb04da080410388ab0b1e092a01ac00306b6011c1ab803511de06fc1e484ab01121b2c366864b0da106fe1e7818d8a920af2044c03504e6000c1c2835b008e0d5c1e484ab11de138404484bd022612ac0c68131044a026c3338d4b0cc1063624d85630b95022633f86810c961a0a01ac35b030e011c1ab8035092a23ba01ac08906b6061c023835711de23242e880348227107c20886e0806b00d408986dd17d2026c0848077165502261ad8187008e0d5c0df88ee8007111c1af804706ae0e840018bbf031a15141808089057e167405885d10b1e1d543b084090e8d167647a88f3119e0f0c2e6858d0b6223dc47884270846141c67145458162061c0edc6950d7a0b9c6bc89ae831b000c5df804706b600341d0844701620d7c0ed83010112063408982bf0a8a16745dd858f084e2ecc04d86588a8b051c0e981e70e6e308439f42bf8a8a12640e942b98aa613520c6c5a905720afc0c682bc857f07dc15f42b98b520ae415ec14703a502262d48da1035201ac0ea801f03a6025404441db977e0b7c22380b1030e0d5c18b85d10226076c32b82bd0cfa167c17385a101362ffc5ed45a19af21fda2cfcb07173d0af62cf85a10c5a0af232bc047001a36845cb81a88c5b0b9c3198bb308221e9a0edc047001a111c1ab81db030e16c444c41db977e076a15ec7170579117e6bc89ce857b302c5f5845f1819076e02385a9096a076a001c3a106b60d7c0c380470192065431682bd0af2065406483a101620d7c023800306020c3400f8bf900d219d432b8bff0d252fe62ea8bbb0baa01a42ca86b080070e841ad835f008e000c0ca80c9074202c41af8187008e0d5c181801f0ba22fa40df8bff0dbb197c1738662857b065406483a106b60d7c0c38047057a18b63168c07061a007c351c0690d4518b6023835706020c0c00f84958d9a0b9c36342bd8b5209d4223856f032a03241d0835b06be011c5fc8c07061a125400f81d30dba0af408984290c590af62ea82bd1823109c316c62d1765301e0238003862e000c4774c03821230061e1846697ff026c5fec10901bd2fe62d48275088e15bc0ca83a106be0c0425a848697d31a64173869a975f0d6c5d74bdf883a10444eb4bdd883a10444684bdb9af22f544c94b058136042458241db9b3e06a4243806b0ade025400f4125824a076c0d44bd98b92171c2c684e097af35e44c84bcd813604245fa4bbf8012001c0d4806f01952ef62c385c69777107420f841114852c2620e84110ee92c1e04d83f8937b141c67047078f421c0e20c87928cfb107c2088d791379196638387030e0a)))) (q (q (ReplayFast.packedGroup 6 0x1652362c4a709911af62c484a68d6304243dd44d78212135a34ac4b31a691a4e1b983a307411a3e2ba8c488b431a1c2d0877e8d0f29a45768417159519d62ba8d208c5b0c2c20045a18846106c55f4551883233da136c42319ed055e2e68bbc807701a43584003800600ec02b815704da154406980ee8aa3006400d81a900e60dca136c06f00e209b2269c2050d8912f60588d7887572e9c49242238032034a0abc03b0006061c1ab868709a612f40ab418d882a107c55e4157831a088c26983ab030e0d5c34985a108ee154432584d508d215342aa846d130e2bcc2c6867d0b96055c13f82368aa30b9c57b44d38aa2134c2cb857f0b4211dc4b145fb86022ca2269c5510b4211dc33c81af12fd088e0ca80570446004600884d28aa3015c1ab869315b6154455a45f3895e2bca2d4c4111591088e1118b2907460dcc16d81da8b43015c1d784e106e6163416c82db01de09d4139856f0b522f622a8c2d7016203ba269c06d06e511de14b86e08447011c17d830d06e6007c03880bf024b045407640a58ba2170a01dc003007617ec05285a1044619d409283ab030e0d5c2a885f30c5a11dc34784d309aa141c2a6859710711a3e41e8d51106d18b6316866709a61354059850708d2153433e89cc8c5b1a544e889b507ae026c5b689ba8be70b9c2f9866709a6135428384690cfa18b4059882c8be72ab441885f31391088e33a81250756061c1ab85510d1e1af437e8223097a208a37ec4bd1539088e102809b09aa11a42a982228d7b12f44e0468f85ce2b5c26984d50a0e11a433e8ad48b43000c01d85fb0d1e154435e881b07ae1682370c58f0b951afe2b98d208b43168440d46bd8aa2061c34a89b3139e0f5c04d86bd07e911de2c68477094d1af620a89b88d1f000c01d868f0bf51a560598d788d1f26fc4108a990a17026c6bd40a58cea173c30a81dd035200741b98071078e142c0524675875e077c13645fb8076000c0c383570bf622d447587df11e602cc333caff09a917ee001803b0cea154425d81250756061c1ab86670d1e1a543f484d309aa17ec28384690cfa1f9234ac1870d2a13542a682d70b2a02cc20f88b68d2b17cc45e468f830e0d5c48684d309aa17ec2838469121219f62c684a68ceb061c1ab86950cce0b9c5cc88b9120e02cc3f146679176242c3f385f381660b5a2a8c5870b9a2ef42e181dd075e09b60d4801d06e500ee34380030d7a09b401d44bd8ce21352209c41f084229521c2c41f082a2afa15cc4ab14d509b615c818706ae09b41c284d30a0e12b45508a9719da2a2a1c2c357154a2a6c6768a8e84db0ae40c38357070a09b420984d309aa141c2a684ad1702209a209c67910550e1615c818706ae09b441e84d30a0e12b441c426d86ae061c15c826d0136135423485530aaa088e11183f702620b7c24d426d8572061c1ab838504da23d42698507095a23c2136c18706ae09b420987e084db09b42bc8b810be623e2136c357030e063425e85fb0b960a5c13681af114909b60c38357083e042467b88a307ae1354136846903820e2c02a8cd4897b2314209c41f09aa15342ca438589aa11bc256892285730d5c37086bf031a0ae404d85510cce0e1425e856704f202c45fe8674870b026c14b83850cfa0f5c20946678136199c50246758d1e2b422a8c18d15da2b6c50881091596104426bc45508c512f626b85ca888f0a5c37a41bf99ee22aa0c6c28d037d00ee35e8687000606540c8818706ae00ec2e884bd0aa2063433a86fd05ce135422388328dfb0b9c04d84d50aa60fd4637841f159115462a886e195462a646768a8c8aa3154435fc83b105219e620f859a8aa3026c33c8aed0aa2165a33cc09b0cf21b841eb86bf01360fd420f86f582e2262a370c09b0cfa1afe14b86bf01622ff233ecadb1b5e25e233cca110ccf36ac4ff44bd86ae2ee434a82b905ce135448f84478a9a2e0215cc3570cf900ee0c3835717b209fc146803b088e0ae433c818d05ce350440b42b9888e00ec5ec8297030e0d5c15c84bc888f199c01dcbd9051a09fc01d8bd9051a0d5c0c382970dc20a6c13f8447075e1bd2223c6b70b8615e42238abf15c22b9c4bf83d50df311ac05044479702111a37ac37300223462370c92517721a5436ecdaf11551b5605882788da7026c41a46d182120392365c3d701411af600186938ae2161c2e685c3075e0dcc16c82db0d251a1e35e86868d87161c30646bd875e0f1c0fc869c8c0b18342e786048d3b173c2a5468f8d1e2afa349c5870ade09bc2e3466786ae199a347c3d716d91a1e00183730022011c0c880750d070a6c2a24667830e199a340c10908c519f6485891519da23fa33cc67913e5117e1ea845e8cf735b45b3467985ce27ba333c2e7120e244467688fa8ba715c42e945458b9e230a001c545000519761ea8b6c8c5b0b9c26989c90a0e271a2a2c05701de2ea41ad835f018202f402b85450c5a074a2a2c0470a8918b66c3800f00d606a22a2c11f028a18b20dfc5d117b100e62b88c568007000c2a2844b0abe15942b483e9007231241ad835f030e011c1ab81bf0cf219742e68675018a18b408f849b06020c9c2568427030e13842e5827f0cce33a44d889b5135a26f44cb465d8cba19e64d98a8d0cf217345518599156919e62258565030e171c13f8ce8837f04941ad835f030e) (q (ReplayFast.packedGroup 6 0x44e3ed83811065038e0188316811307e43f040038226000c31b408583f218da026c357011216ac2d684fb09ee13e402685150e2e021407181259562258c3f78ab481c7145407181250ffa2aba092c5150fe1038e478889f0fde23da026c08909f213dc27d85ad0b560d5c28a808509ba013409280e31076354441a40e38dba2a0457a80e3112d049609287e6809b022427d84f909ba16ac2d68085009a0f2c22384f909ee0d5c1f78833026e20421f7c5ab0e2e145427c8b2f06ae0fbc09b845e89bb27b458983af1605117e40787ef0fd90fbe2d587170a2a13dc5c183ee888f145427d8357088e1f6c44a89ed030e1b7a223cb2f088e145427d835705ce35440c389ed0fad111e27b84fb17061f521e5c5ab0b5a13e4042851509ee13ec1ab83cb088e239c09b891e888f111c09b845e888f1f8c4f681870df90f2e223884881cb1bfc2d580470b920ebc28c8074810b161c5de86c30b860db426e82d9089609c42b7404d811216ac38b84f909ee13ec1ab804d013603940428bb50e8d039604d871702e21c7a026c5ab0a2a13e427b80e5009a04dc22f86c6809b098c02687de81cb145427b84fb0b56039440b884881cb13ec28a8446810b013c04d835706fe021407240898976173c2a283cb0e2e02243ff86130a0a14541ab86f48fb3031c14d844b0aca171a37acd590c722aa22a2c3cb0c26141428a835711e618e447843cb8976173c1e587170112151437a87e70fb220bc0c587f28deb184c28285cf07960d5c28a8d590c7220b22a2c0890a8a0d5c40c85cf0e2e130c04d86dd0de9206630985050b9e1c5c2e98d591031184e2e786129033026c40c8171130d151628a85451242130c6a889248a8b173c28a83570a8a164c40bc5870b8614146ac87de8a8b15142e787170a2a0d5c40b88271052246448f89230756042463381ad055920a62cb859b0af6107c4894827909221143f7883e90470ab441181ba904b09fc6a4482381ba0892410c1fd058119be1ad80c313da112c2b4856d1a4e09e424d81dd0716068c076800f0cdd20764c1818b111d206e09a82bc9033026c58a841f02e225f240ac1070559204e2c385c28fff21ec4b1818b15551ff66ac85050b86161c4b3818b10f91fe609a821e8fe31fc46ac85050b8615e42cb47f19552257c3f7c5830b2d1fa609a8c9887df20b43f8846f0b06080c050859507de088236ec09b0db91f7e48d891f08de161c2e18505099d1b1e47388e10b0e19fc2e1404d88be01346a8891a88bf354447144479aa22112030c02d00c10e0609a8bec831704d4303413785e20b9c1c081b10885046e058844a809b0b9c17883810886013c026811b026e062a1e5c0c3070b16bc2af844a824b211c48e88e501c70bc402783808113130c04486c7024a117c2e785150d361c5c2a2827f070a23dc40e89f701c62a9a1c2c3cb070a111c40c88150af6165420c8812870b27c42bd8384888f0a9c07181e712ba073410187e8879723043ef8d4111d90e162ca83cb13d5038e0848823055a08040f387f9043d0226363812508be173c34d87170112038c223809b10761fcc1c28cf68fcb079c0e64447888e1b761c28b1481c71b7449240898d8e04942a2851501c61f9440087fd01121ffa3f2c6c708be04942e7869b01c609fc38b8515104a1f943f78833103e20423f7c2a703ce0734098821f19e6080c20f87ee8fcb1f943f540e388be1b1c07148179196231404488c681c7173c2a287170a2a0d5c41288170136038c40d81711305038e04d8bd501c5205e4108817083e33dc6a588a8904b07e43514823821209f413b80b104fe0c74155804903ce073a071c8170136089411081310402074413e80490162038a40bc911102e237a40dc81b141a205c4f4481b8212208404d8bfd01ca02c4024827b039e09fc40d4821923e239c40bc2f10702205c699481f88da199240dc1e70555205e098804903a11fe609881cc8fcb35443f246dd8dba24523fbc2a90a0a09fc30a445f8976117a3fac27f054d1fa6098821e8fc30e8c1d7854a8eab0fa4064844a8e8f05c44a84545851a1512369c5671a491b3602481d288bf061c363812506ae173c38b85d30a2a1d1c22f82e70d9a2ad46a88ab08d9b0b9c366883b092a262a366c5150d9a0b9c58a8d510da5117e28a87470eaa117c55547558eaa1b7c55447558dbe20b424a89848e8f0eac37ec6fd05ce35444904717852e163c2e346fd923a1b7c48d43f7975a0fda2d4c5a915c9117e57a8ac508be20ba373c3d50db70bc41f946cd883e105455f82e715790496061844b0e7a157c1f482d9032a2c9c1b680711a36014409246c7800627b408946a3828e07320edc2cd03b51a6e36d85c682271a0c089469984060f742ac468581e603dc13d467f8a0a3562331ccf71145044e001811304fa158462441138226033400d860506e5046613b80fd0199044e001804706be0d6c39e80c9018e046433184b90cee044c351467780d21aaa089c5730cee011c1af835b0e7a0324063866309722c9c68685d302263042331c1f30cc604fc0e64677871215040e7466383e6007c32fc055039d04662e9835b008e0d5c34185cf0a2a151414c85af051a156c2e1850500ea343408c86631ab21b1c373865f160a1a62331cd0d0cc61b3434d8b050dd9046633b86850cfe15ec08c46e18836) (ReplayFast.packedGroup 6 0x240a423c8dd08322342422c587051a204c59a83b508ba018c3ef4693897e1a4a1b7c36f107f0eb41d78446907b082c0a5822a907720d42ca4639924a243c31c88e6907311bc28384d0906f1b8448c48358afe15f44504831885e0ff2417c42f080520b620b87388fef1cec371c4190e7118f64198279063b03dc075403b863a00ec311c3e10bde030c22c87f7089d00ee18e85730b4218f401d831d06121ff4182842f0b521b8c311463584f209ec02282168c4710bc1e8821d0c4618d41308a1313d20efc66547e78086011413d46e3851a17441ff8565102617143f383b51a1d00ee18e8573007616862e68b8880770c74187830505fa0c243fe863d054620ac217803b0dc6168410b83710f720ffc1e9882d0daa20c2416c2a304fe20ba1b8c41908461dd201dc5a9043a0a8c130842f10560dc466488370076085c4118019015630942d482a307fe0f4c4168839196220be417829b106920e613f823304ee127c64148378b2a15fc2be8971129a0d644b4463d863a0c2418282df0ffa18f42d487870ffe1b82415c063022a36fa411c217003e203e05f85448b531bf405f85a88fff1de420d87a48b531bf42d480bb01511fc622984628fcf369407847db904e165a3c3c7f115a5085e10b8219003d1b8641385948c7b1b84576431d97e212fc18e8400887f09ec13c80450ace20aa18ec7db0f0e114c31e831d0ffa0f4c411827f020a0a3421f86351422280468089e8887f20cc058843e8fb71e1c5cd85cd0b76208c3ff47878f0e1002369c6d310251eae14682c28f0f12fc3ed443f887e1ca468e87b6887f35ac21f87ab06b21e1a3edc80f053609fc3ed856510260f4c31e831d0ffa1f9c4168203080610bc255811501d602c44178a110d12283a3f3c63d0aca204c3ed831d0fce18d631a84190ec51f9e3fe859b08321eb43d587270f0e1f9c3d14835816220ce08a80ea8c6b33dc498892b125e18d449a480f8ada1594407482f854e20bc4188add03d62222418ccfb1ad629d2417cafb03d6225a416c97b12ea255c4c584551a011f6e5cd85cd0d271f6c20146618d260e7a31ec57304220a5c2c786fd04ee02ec41681a31b3e18f4330482d852e084413b807303be117423b431d97e20c7420047df81fe1f7a18ec82d10460a3418e482d880215942b6882d101f203c2e5482d8aca204c18ec27f0ffa0c7425f8aef111e3474503482b8ba20a3469c827b1053077c2e248278afa15fc4b5459d81862e6c1af85b30b7636742ce8d388b53084414b858f0b52092a411c56d0aca09dc13c80ff08ba01cc1da8089103316ac2e2481780e6117231ec3e50ada159414b86fd04ee03fc24f863c901f09dc0ef880e9027174414685c6902325dc67d894e8cc315b42b48717052e16ac3308276901f15b42b285c704ee16ac04446e194aa1b8455f47ff8fb60ff23fec57309ee31223fbc309059a0db23f9c573042e11f42b747f195de29ec52c87ef86b209223f6c3bf0a551fae20784028dc315f437047e783d6100415383d30ada09fc36a8cfa850f0a1c108863c8fc702c40c386668fbf01bc0828d388fb7130421747d78b16084413b8279093e02ec05f863c8fab07ac411474783720124077471f855a041c07546ff81621bf6108829704f11be6108829704ed1bd6282852c875707ac1d546dd877e013c1bf452f83d614ba363c1eb0a591b0e1df85308d1f04d46334683877e2d42306c60713151246058843e888f1734409431d9636100a072c57d0b2d000e2238003092103861ee85850df1000e261800301c20f8422580c701c9038600185ef01c2111c2ba85cf174a0f8422580b10c1a2a0441d8a11063a2bb2306cc09162e103c203860c863b0c7444b40e18986038231cc6351205184e09a81128c0b25ec0c588888b53127c13b454584fa09e40ee81a281c30384223849180060dc416682d90801111e001857518b90eae08482ac83e715ac13b411387961242070c00307c2112c06380e101cb15d4593828d01c9038625d80030bde07cc1f0844b088e038408984470ede0eac22383570f8604243fb8d588757000c2f781f307c2112c223835711260eac27c85150c262bcc28286388757283441980b114fa0c7457240e181620d5c42487eb123e232c48c83ab021203840d8840105be34ca18ec04f0639137620783fe888f000c1f08b1b07fd0f2e16f8400852b084414a827686e713ec34741f389f61a3c001412587c2013601884008007130c001804d0b9e145438b8124809b130c02640898796068a026c4bb0112000c026851506e60d5c0f985050de90dce2e7871706de18342bc8597153a2abc4b38a9108da1a620c6c1e71029022600188f70a2a35444784003898601340018088826f33dc09a88548113173c09b804d06de18342b3857901120dc400e807303460d5c13e80b10b2e0b5c56d408981120dba09bc4bb009a04dc001c003031a00441b9801d03e614640d184f90b9e16bc34d85610d0634c20f9c4f90c25063627c8604800713e40268011008e000c341860503e504de026835706de0dc4039860d0d8600742b3857909ba13ec0d1827d016206342238595083e105443f813714e1111e16b8446831b15140c685a88a8b0b5c2ca8ad889bb0134302836e811313ec044445f85e22c92223ca77026e22221f7c2f105de28821e5c47d0cc1))) (q (ReplayFast.packedGroup 6 0x1b9a38ec3bf08cd1c1e41586f381d620cc03780f71a71174e27c85d28d57366c2a245f5899e131c2fa85cd0ae216bc27c803b00221bcc38386ab0e621f1c09a860707022622355c6a90e3a0f0c2958505088e1aac11a471d8d521c8a383c6f300221d9c39086f7826a1bd610f8555091d1bce2fa85cd0ae216bc27c86af0e7e1cd4354871c8d5f082c62d46ab882e1c9a354c1eb1a3a09fc353c6f516691a7e23684d08c9b030c326469388a619be37980ea8ccf173459a83b51779198e22c835b0899193631e80eb020e15b43f88b388c770f1403a43eb803a0faa30ec0b11ad518260618dba8beb00442d845dd818618f22d8c5cd0ae2130c297c5030b5d133e17984a98186211223dc20307ba360a23ac54504fa006400e83eb1b3d0c4e105825b06250b86170877288e7030c22bc20b087f349c115443d96b208a21edc28d16760f6c0d14011907a0042211c50508a6111a1edc07303be0f6a1fcc3b508b90f6e2e8864c87b307ac1ec43cd80e20f321ecc52f054e141413f8b3486ff11543d6437d86ae354a189cd27044d0b8620b87928573114c13f815684db00bc07740ed86b233ec21e855308a6133c28284468113141c363403b852e1f5a008c4bf0076004404484bb057209b447388f71232249c1df8b6b01d909b601d80890186004425d82b906fa1bf41bf841f05c20c4c136437f913e1544474437d80760ae405a88ec8573022406182f305710c4e1df80ec85e70a3421f42b98076004404484bb01860bcc1be86fd06fe0ae418989e913f60efc20880ec8627004404480c3007612ec179837d0dfa0dfc15c83d9077e03b42088313110903b6061846708c2041c22980ed0e7a2c7c22643d9862621ca15ccafb15062634566820308220f5434483f315f20ba415c437f90fa27dc1898ab686fb0bcc04484bb0186223c503831315dd0db61d6836c862707ac38f42f38112030c37e803b00221304036831305e633dc495892f12520ba4695431385e633dc49642f3818619840758009020e1514154856d04fe113c588827a85cb0ef467842e199ee22b211ac45308c105de28285c2816b19cc47c408989820222012c607004a080c05084750ab233ec239808d0bb9022600880b50076167404488e711ba23dc0bb890e811302d4008803b0112167411a866304da05dc67b889a84db33dc44e4235816a00ec044859d19ee227a05ac0890022098c06a803b046a0b8413680b5149e25ec4448a77083a0ba41dd83f307f234ac23083d907b6027422b83130c3902d601d80d505e601b41eb826307ea2c9404c809d05d20b944a4887114d233ec05a85f90627176c099860685e70f5c4398a81144a255c20e82030d1229fc254858d150633942308453102633c44f4426d883e09b41798cf7083e24f41748b0107e50bce13683d7083e098c5928cf705e60ba4172894510960fd467d8099016a17e467981330bb509b620f8cf7109a24dc6a589530b1a12a44aa83c319e21184136892a85c30b8453d8a590b422b4c57685b105d234043c382ed88a61452170c3130842104c23d8a1b148a219c1ac82030afe0f5c16b8221043e1564046809d026611cc2ee426d88a6204a11ac03b0c1209b44b38a9d146a2ad443e8a6f04060eec1ac837d06fe0bb41708221043e04cc0d88667011a17d411a426d84da18ec21181af127118ee67b8939109e0eec6a5846112c2114c2c684a910262594678892c84db252c1368a148c132a9c0d7895c8bbb02d430485dc862733dc4a7893f02ee25da143c6fd017602fc1434089802218ec01d83130dfa1be4058866f0112114c6aa8a77149e0eec20e846081131c5c23b85ab03be0222337ca7b0b422b4c67d8aec8cc301740774313953a2ad453783590dfa1f8c37c40898112068c004801d06250a1e64f849f0b1e0a1a31dc03b0b7701b42cd45178a2e11722dac57f0af625822d9c4fd0016014c18686608b63260c57485a10dee2bb22d0cad307ae2a9a2cec59d11ba246420e88f68b3b16744588423119d167646a842111d911ee4ae8421127d00465cd8011018611ec2dd827904f615b410c8045089e167402980ee88f713f43378afc8723010402380671b6508ce4758d6b11d100460088301046601a431d423385f60c345e98b9b0ba200ec1808217104608cc2c685b30b6a16c4195863504ee02ec0cd8391076f04540784391983a0e441db8074846700641f587f28157085c13b400f801e04bc0cd807480db1a4c036406b808600542a2401189822e6c2e887fd09fa00ec213801100d611ec2d4849b04c205a40ba817b01561a4c0adcb6700fe3272055c5a9003602ac01d842702b601b46128c83196208cc3a5415b88f600ec2138b9b0ba213f42b98299053616d42dc8089106609c42b7808f05b201b46688cc119063274646815b199101ae5cd84fd0cc2168402080530ace16d403582768b4313f433085a10082014c3f988228d272eec38346399ad61eba311c7931ad61e52036c7ff001a2a9a008c06d00220f3c1cb406b811201ac0cd88228b4315a42b683eb093602fc693403b80761a4c2b985a080771a4c311830f060a0bf4184803b04162f4c1158141104601a434f86af0d561aa41ac8ced0d4d00ee3498309060a188c3fe82df00761fbc2d48847107618e23f7c90511be245448b87ef11a9211e4238423082e) (q (ReplayFast.packedGroup 6 0x8cc007c00f0402082c05a806b122a1fe4446406b816a003c2b6810b00d6103c1fe82df026e0c4c3954137801e02d4105873a80d701ac085846d016a003c2b686130e5501ae007820b016a01ac108853c816b003c2b6810b09ba003c05a81bf087a08441008137043d10f60df80b5004a225c085800f0ada0f6a0dfc0b5001e082c0128925042206fa189c1351a6502d6085806b08da003c108856d016a184c23d84190e4d02d60078211041601ac41a87f70b2a01ae012806b08da003c108831310ae22142c280b50d32222205ac10b0ada17bc061844f08b202d2189c06b021611b4007856d0c2502d620080ef07162c5a035c00f0416115a007c00f016a16a43ed400f804a02d400785a91039003e0078313087a1fda007c0b50fde01ac012848b122a1bb421f800e891702d424580250b5220da245c46d096e08aa23ac2f9080110fe21f822a862702d40128919016a0094085822b0dde1fbc035843e816b0c4c05a848b083211d4440818b0b5225c2189c0b50916106423a810b0e4e103c09a83131a65122e2cd80b488f7178c67b885088eb02d423a843d0dc511d62d480b5087a20ea239c5d710410f6e09a811282ef114c0bb4113843e155408940b58b5202d2189c2df080502d605a8025087a115c18980b108e50c4e21983db08ea04d444283dd06250f6e2a9846d07b62b2a23ac4330c0e133a239c025087a02d422b827d030e11cc2368bed026a215c23d888488e71d1c44b4457804a1d0205ac5a9004a10f42398457018602d222bc10b004a115c30244738216009448780c308af09e42ba83e10bde16fc355443f829204f41108cf508020ffc203c2f7085d088609e8149003d080e22983570871042e00780110406042c54f86731579080e0858011001e080c20f843f044219cc5624221883e101c14b858f0dfa1be405881870ce616542a6854f04422aea203c41f080d10fe06186fd080f33dc2f1896c8407080c54a81af12be1bf405887208407030c37e8a890aa2257a085c00f004a00445728aaf021607a617980b101862b646b58ac88217004401288930466247c57281e915b2042c37e861d1591042e4498af503d22b641eb8287141a261c101868915e604a457b81eb02160ab2143ca0d04fe0a5c4c38d1d04062bdc34485f283d3283406180eb020e07a4156423380220094572847315b22b241058d6b016210fa110c43b0076134205ac605121d02865f6852d035a1a7a01dc4530a0a172a007c0a1001e0bcc061803b050e088405a882704662afc47c896b157211b43654233801e0a1c01d82f3018602841108673016b00945768ac31232168420389828143003c17980c300760a1c0128aa3154e2a1c549895d08da209c1ee8221014223b201dc00f050e0bcc05d80c3007608cc20f80b508ae179423a8cf712e111d667b838110a1115e20f8287107508ce01d800f050e0bcc06180b1004a0884119847507aa0f6e189846d1ad62b6a189c74b062508ce4818d6b121d00ee007828705e6030c05882210076115c1194221801e0bcc05d80c3016b0a341058b3b07b6047c691403b85e600941108a90801f00ec007802507e2122c05a85a90ce621fc0c5896a816b00ec007802507e202d4245453d99ee2292245c02515da2b0c48c848b0b52260a245c3d5080f11b43a543f1954e0394543400f880e19e4203803b004a003c29e848b08222b2c44281351a660fc4112448b804a14f42d486050bea2c94236848b0c1917d630283d70bea181c3a58135110917d64ba84cf08aa16c6058866e8a7b240c4878b6b08aa118c254cd55020e127e05880ea801f009401d8407001e030c37e864d082211d64ba818b1109003e06186fd115e240c5b589250b0a0f5423683f30ab20bc4100800f11cd115e22b81350e49115e2cd84190c0e2562203c0250076101c2cd841911d22a341c08874801f030c331806b1a4e09f413c8545093e0a6c096800e880f2a4443e88f7026a101c110c0b101860882203c6fd0c0e259a01dc03b080e115c2d486e108bf10543d24457807600943e144078f2e00ee2398577004a00ec2e78c7f080e16a422f8457016236bc2d88d6b0e91117e3dc87910f5e104422f440788e600942d487a10e06101c0588cf70951101e381820b0aee101c23a403b807611cc01287d70cf214f22d8c67312d114f605886390f71133e4ba83139ad625ea01dc47300760c4c29e44a992b635ac4ac43138162188a110cd6b153900ee13f87610e4a34743cf4025899e00ec18985f5002216c453c8ae101aa098c4be84a9159e1abc4888abd040608841ee85850049174e12882288b6317d400883131406222c2e98ae303d61e4c37487f50b9a1f8c3ef8bbc89530c4c2fa801101861ba437943138bea1c1c1898915111a04d463384b315cd0c4e2d884a9062516c600887f10ba616c23f8c7070bea281444686a915d51c1e3ca88450e0d1fbe00c880e8e0f1c1c3ca80bb0fc609fc058803b0bea1fbc3f987f10ffa04d4303821f0aae20423fec90501da237a3f9c46d1086221c429847b10fd1fc62e987f11a3a26040c589168fe311b449989fd13f211ec46247ef8e0e1e5405d87e304e2316a3f1c5cd177a199c22e47d7841618f23cac0c305e61e4e06187068f0f10442314747826a1d1a3a5c2031b051cd620e8d4e8e4335ac544471f8822) (ReplayFast.packedGroup 6 0x245e27a819903a1144e28785c486a7144c1a944b7896e363a48ac1431139244e28081d292230824408824d1aee0b023d1c57d0f45243e2d582c08e07117c3e187a108221eba22fc70308be1e5a381c41f0e050d06473834116f5243623f84790991242e27f849a9213175c6db49078a0a1b92482c4150dcd240e21783fe920313d40cc84ea91ff0d8c6be414d829a08aa47ec01f19ea11d2267c501099d23ee2b58563048507960f28d888dc303f437048f7805e184a47ac4f3046123ae23c849a820314dc1d4810091d313d40e945bd91d22c8403f88ea89bf16f426f856e91e7170c2b184e491e3367c0d448ef85aa1002080c351079d02be08080ae91d72e340bf8b8e91d3060c5c748e791ce2dd419d8cdc91cf0ccc19b8b8490f713ec0fc88ba836721ec0d9431980620c62464c8c903a1239613e80fd04ed238e16c836b117a15ba470c09501950cbe0238045065d222627e88e0827304e444448e186121c1a464c005002a232246fc4530d21232e02080451b2523260fc81548d3f062434f426591860992463c041008a30ba1c8c06700c62f4422e430189fa0e441808706910f2e2c44348c5808a010c5ad48c3808a010c60248bd803a006c10d484986122cb43f74635889e212422440c9803e032431a447d8332016c0e8413f88fa04fc3f748bb8286073245cc4b5069922de3e183bf0f2122d648083c311a1229e45387bc916319c424648af9456026c40448ad8ae215d42bb8a3511ba22ae04d880c91531d0409a87c888e70964239474b84b6199a369c0f901e61b4a333c28d0cce055c59a85d10e961eaa3f2c51b09cd0a9e1408cef054e061c3f248a789661f0c453859684970a5c10886fd0122092a453c57d0f491fce0f387f2847708ec2b740a98aea024e12182470202024c05448a58ba20a3c1ef461180121842451c51b0a7d228618483fc83b30ed40ec489f8a36111a44dc36315f922061da83ad046119be07f866e81f713d40cc827b04ee15ac04a80fb09d51a6623f869890f7226c43d8880913b093c6c7450d8a1a08c244dc0dd1101226667c81a30c462cdc0aa48958a4e0ed42e3488d83be06a2445c5d10e8e171a443c887172522265ca8be701b22fd2443cbef01b22f82440cbb101ae2e8a43dc0db186521d600b831490af367c0d0485581fa09cc0be4853900a178c40640cd88660332428cd9f19f1213e2bf857d127521360658847800e211a424c0ff0195211e00d8314908b007400d821b05a1210e2638026907b1d8c084870c8dcb13c4372483b8b56073241bc4fb039920d61b1844e90530a2459d8d870581209e0188154889715a4225844f05b60db2411c3ad06d5208627980388ba708242e947e1830e33a2288c7e10a22139240ec14b102309346c747f388da1fcc247480f833a064400747ff81e6010c6ab47fd8c4633e2096c1a5034204b4272438987460e2402d800b06d51b9623c84e68ca3143c27346418c82194403486e48cef136c2d746518cee166432847f988fe17c2377c35709c90d2e1a5842e8db302cc6b5440d87aa103233bc6d90cee1bbc2be86770b2e1bba3fbc34b080119de26386768feb173c2664237840e0a0411b47f38d3e04c40c381cc8fe317c40cc81f28be313d42f847ab8ba21eaa34cc4ef0d31071602b81c4818b140406247ef89fa2df2335c4f30cd51f7e2e685870b8607945de45258b1a14942e247db83ce14c23ebc5050a551e560f582aa8f270d6c224474b858207660ec8d808e8f0a4c14880748e7b00bc074472189ce18ac25347078082011c1cf46f38086011c227440b999e102c66046ed8c26113a2fac2170be9168618785a08dd30f841f280d28beb17d400f46e381e6034a370c0f701d11b5600f80bf0c6917ce0a985f28d9706240da41ad835a0a9a355c2fd07c6100234cc50d09cd1a26021804504f9088e11181a08c27011c309466f820a09e2331c1d50349195e0ea81d909cd19360ea81a08c73047c0d34623841608a230ec0fd01a5184e166801e85b30b641b54159848e0564121460d973a2d12302c36d089d02f605e844a8beb02fc31e45f38b5208a21b8c3710ffd16fe6508c77035a323a049c247012615ba2d8c4eb0a2606822d4c20d041e007a2d0c2fd09b914f6109853c8aab00bc4f2455190e2223c20e887c8a7b085400f447b88f620ca26ec65b0456083400f44cf80ae0e72170cb0905c1122e10a824288f703e40754457877611ea0edc47909ea066427381db01861cf42e0827a83b7115c0ed447b85d2107466e445789ea066402b814703a10a2e2de856e83b7066423c84f509d6139c1d781db06d50a26144828a887f10fc210c421082a218a21fc87508362182209c4131462106c5464419830e106221ec0c3089d10661ab84d486270b2c195428784b22cc2119c2970251087e110822680d70bc403541e98a0e195a0dfcacb0dce2a0209bc29b017609e2035c2ef1449009617882ef1431004614c882904ed003e007802500221eea012c00f004a00440358af5026e1064562413780d6003c0088ac500220094007806b0bc62bd2085c4190f4d01ae0358011001e16643d3406b8022003c01281e90022003c0128ac900d615b40858011001e00943ca83ff081e2b6405ac4550b6235aa035c00f004a0044449806b0f2a2b6448f8ac907ba35ac14386d480d7))))) (q (q (q (ReplayFast.packedGroup 6 0x288c42f8a1f0376274c50e8c67026204d412f822d119906ee50e86c718ce1414098813509da26f44664001931a17344d88657131a132c3bd89bb132e28cc43081bb13aa190451786a50b0e319c098813504be233c113824d0402083432f893904fe07842c1826b000210dc63441bb931a28bc0f583d90cd20dec0dd86c7026204d428288cf09da26f612e856b044d26ee17889b49373161c69f49b5936a19a44358b8711b126d6592840f0d5b097431346618c821ab42c3824d04b6250432f820704fe09ac11680b30292198440549b387820f624d8c571131126be09584c9131b11fc28d84ec90af28946a88a1e825704ac42b85710b9a19dc59a489b8b2a105450b48578256132440cc58d0a3620644b447d7945a298452d80af815e28ea32bca471452188652480250cd116e651a84df9aa228ba1f6c3750fad04ae0ee812b0b5a13d46838856825707741f681a1025a04ac28d84df0ae213221f6c5b90ae20fb22dcc5b90aba263427245b984fe061c2d785b909ca08c42b586210cae33a44cb8679933a19e44d3465791ba16746a588d88a6b11e42b9891d0a6a17aa0f9c19903e624020ffc65703fd09ce44d82731069226e27983630b8213a242acb49113615a442a49ad94a224fc0c5886690ab0d8c47f8855089901ae51a806b14c126ae39b81350ef5043e320810e915722ac51a47f98a361fe210fc641043d241e0c389069323146c35b498d8a3613224c5c999082a265a4c4c4f50b5d02f62c385cd017a183a4c3c47f0a36139c2d586b68d7b1b8c078462b88fe13d4276862b0d79260e214862683d311bc0f4498187ba31a24bfc5d1058d25f6229850501491086210822a9267082c01e491382f22f2a486c22b0ada10020d6c281035a33ba470c05712251e8e20086eb8ada08a2362c4fb1b6d17c623f851b0cf917b62d584e48bd313d40cc8b7704f615842b585af0b7217c22f3c28d0fce24ca190c58d121a146c35b8321094d176622c84e288831d1c32f44218ada0ffa1f4c1690d890ebe52e8da310d10e0e27284eb03be215a068c1dd01a10b2613f865e81b70a5c28940d98592036c06c8bf2859316f406b8bb6806b010c01a422f88421542027c04f0b79087605282a083b30f7435c41d788820eb416c41658b2a153c21d87a2824333d4200411d85e20e0a06ac3e907ce007a057c4151a95028e48083af0be1023602286ea811703f413888e080d301c41e7403d851a09da01bc48306d213b2011c0f70221008660580210c4600f41178c51006e350c11682291b62083c0348c9b0f3a06f40b28bc71916320401180db023a022c1648220811702342ed85f9183e02bc6574069845a059c034808a807b00f4116814300d1027e2e281d90b8d00f61168c0b007a308c311808b193606f40b28c8b1902027c0518cae813f03dc15981d7054208242c78246811701ec5e34069804201660168058807b318c010822d00f22f1c016814300b10086116817b0452083c11680d50c46302c10e8b6500420484611808b013e17a42f685e7007a01fc03b806919362f1c0de81650082322c64085d9044104866a18cad1a86188c6d880371816314404680210452083c116812101aa087404f85e900ee01fc5e38c9b005a05940de801f1902322c2ecc2c90bb124be1b8878286830d0466546d78ba21b5a126c691051e0934497497b83321b924bcc24f1a8525de2b683e307ca08841154975873a0cc41cb4971882e0f7422a8d4492db09fc6a0468188a61a024b4c51b046121d6002887492cb0ebc1b549638f46165a4adc0b312b5147628e8230827704ec0a2801e92c30f5c20449558f421c6c04d874091f30a0431248ef8f821db4084871881a3159c2b0856d11e1025604a80d091cf33dc49d48a58aea31fa41bc47f12a91f662f589608e97230c3a5451189de1442328c55d11f1182e2808db68a27173c289425384a622920fdc1fb106d16c627786508a1b13bc286458989de16c2258c58909610036584800c8717116c3ec42cb859623ba1a0c341010e32721a1c02f059a0e2c18a4341810206045b3433f888a182a19ac33f11ce0cf419c833516e50cfe1a0896306860cfc5bc496399b20d145b843418682336a37dc6fb197d23e62b1856b11f1252e2ea894a86fb11841be843892c333f4007495f907e149a0bbc3c30a5605dc230493584a6197e2e8893484eb140413a865f042d18be2b9862e8fb71f6c163464f8ae6193a4aec5010bc108de1408d1d046e35a467743418682337a351c4ff03ee1a8a376c56d0422084c06586ec92b7026c06f447788b6113422480fd0aca172a0bec07508b2147c226844902fa15942b4881308ee172c65184ec92b3116428f80a492ab146c11884ed09ea18aa4a8c58f02b10b86170800d0f2d253e0c281e183c2058a4a6c2511b1d252e12d82270ace169a4a4c46b0cc924461478910926b24bc2e342ab85560ae42314933851a24bc40948eb89e223aa498c2df0cd1221644284c710c514e647f856910690d461a883d08a6714e429985ae925f174416182c103b21712495c02f16a9249e2c685c68c1f183c2e343a387460daa492c02d01dd248e0c48838924313d401c491f84ba316230fc61f029e242a47cc08f065522d645a88f88a1313ac0e883af0a1124762798b3e923700740d081a703be101248cc3631685) (q (ReplayFast.packedGroup 6 0x173c6db42c988fe1c82111c22312c2214a111c3d711ba1f7435c84531a96145446c42078c821a942c3825b0256197c49c827f040e099c4308da3104228c20ddc4f30fc90286000808f014206ec111877b10421c8c4d58bed0efd09360c587228447023c050825b130506ee0008267011d028604785cd0ae200040508a33145a06ec4678cfd10c204d463382c8837700042e6860b10c21aa44ea40a1811e000412680a104ce06ec5238a4d13b2234c43281350d8e0e042828a4b09e6088a0ddc1bb14be21bc37b88da83770f5c0dd83eb10b61bdc45f43eb8d520f5c2c98841040a12cc4358c690b0222121d7c4f312d106ee4ee886911ae1884363820506ae141459a827f075e06ec67442678b9a15c467e40a1878202845238a4d13b22194133893d05023472133c5cd041209446db822709e604c45f68a4a814317341f580a113c621bc2e9894716660b6c53341bb830e13cc27440a18376081c1eb85cd1b6e13cc133885b01422782133c20707ae0a0468e886d08da15642c288628377174c2b885cd1252099c36381eb1b6e14142798b35128a09fc0c481bb0f290fae52f89dd0d5221a2126c5cd0ae2267c4d2898f07d622cc67e8859096604d412643ed881e095c31343eb87821aa442c43c18286195a1d8c641051e24d2190c49f1ae90b6e2798db6814311b40508da30ab2141433642d98ba233f2134c58f1221099e67e884a849b319c4d0423799de24e2111cce7091e061c23484e6840728d42cb857d144d0746280805703a107be3f9852c837701e40db40af94c203a42cd408f8b761e0a000c08f09860002047c1ef011e291c2588a28811f0004057808f037628c451a83591aa228bc28a84530872153c2cb41bb85e2207c53484131649023e0478001037628d46a88a2f0a2a1434094869908a60d5c13f81870872155c13441bb800212bc05782f1164a19a447140af811e00045168a6107ae02bc52e835919f63404229851514b615ec23782670dbd02be53083d7015e296c28a82030a1903a653084151475023e4cf89a71336265c178898b1649000604780011432265450a84b30375009632084408003000411b8223145200940744223846e023c111824c859312cc5174223903e0d646ac85050446111a126c2370002023c51883ef0cd212cc531423780022974523835914be29441a4807b0d85023e04781ef944a285444d857d142d04ae320858f0499023e000808f145228c45198a2d06b204ac517858d03de27546ac8505014a088e2298ceb144d07be1e081ef0a6104ae3258a3281d31a5c525408f800204ac07482f10d2e023c53440e994ba298452f8a4706b20f5c67d80b10166202c528841f0e3a0d24083804901d104ae4d1881f133d0006000822305b204ac50a8237143206ee1eb86608257088c000823705b206ec16d89d5145a28bc2c380b10086097c3208c67026204ac164826a85b706ec5168001044608dc5178a3314520b642e680b11362218447c84370d8e24e42ab8505064213320ddc001044608dc16d82f103760b6c1788223076213644dc43b185b60bc416c8001044608dc2e680b1076219a44ef43b185e219a4592840f11f21ad44a142db85b2000411180b1148e297c1d882d706ae0b6a1d8c9dd1372103c6aa8b2508a60b5c1f68446864309fc13542d98002088c11b8321132908de2c38571113e11fc04b80ff1a2215ba111c0010996132424e83eb04460ec416c8a251446274c11b893685b30ec400084c904460fac24e84cb05b228cc51a89d5127208de2bf82368763265c16c89948447146c23f858d02c2129c68284e51032263427a80fd053a088a16cc00109920ec416c84b1949e241451b42d981620b621f5c51b08fe16342e880a50b8a041404b861d1a22006c2b788230b5a13921d8c0b1148e0b6628d847f1aaa114c16b899106ae17b2095c201040a089c467408f8ce21992000c12b0abe15942b4856d05b217344a08001113e146c4b488370c56023c1d884b0800304ac16c83d3000219844ca400185b204ac2e689410abe00044d883ea886f19a41ec83750c410fae33b8b3519f200641f542db94be26cc16d84f510d10c864cf8437132d0b66095856d0ad215942af85b90a360b644b488370b56129c047832085b315a42b282d91a0a075c03980710cfa172c0b0821c8b73215c3eb85b89283159416c81d71acd1f5e09583d30fae0bc433483f311c7299420a8a3c8cc3287450f846b18ce04c432b88cd040a15642c08a168caf097411644d9881e2c9216dca5f136621a416d85050fda294216dcb3509d2139413f81870ad633a448f88d6837719a4524412b82560d5c0dd85710b9a12cc16d8a19142a0f5c2d784d9088e114c21c46218d8e108c21c42db8c8220fc2e68571008e0b6c4d888610b5e136459a827f0c421d1c4ea46219a3a28ca16dc2db0c42291a16dc65705b60bc42e689b113690b6e41f836b05b6161c2e6857114be26c443489b313ba16bc26c86610a7e238a32bc99f086f25244d041bb825634140dd8a25142a226c2bd857f143e24dc23f851b02c219f20ddc12b1a0a132423f851b0cfa05840dd8a451452293c6d7893c8377146c23f867d02c206ec51a89390afe01b42ca41bb87ae11fc28d867d02c206ec178806d07e506ee53089411b5e2942095c12b131a26bc2e689b10002) (ReplayFast.packedGroup 6 0x95c2598627011e1dec18e85cd000215d467e873707a2178427a87530b4a02f406084530ef218fc3b840c1888e1f7c4af8618817b08141b780c1017a0efc663877706b21dfa05eca1f143202f450b40c19472294c52280bd8b022602006c31d0966000418e808f0ef61d4c39b85870b9a030400683e1017a1c8c229800107c215d467e85e109ea0ffc20780d30162112c227856f117a0db2069c4dd0c7e0942006c08f0ef61cdc060872300020c7404785870b9a15d467e85e109ea003423d80970aea100423d8845062a03fc00380d28a17211418a400d8b0e173422387df001a183a060c1350c0e319c4a1408f863a161c00085d3011e114c23d809709be0ffc20780c113c6274c31f89da81830ffc20780b109ba0304128863f0f01137e5e9862d08ea0aac62d425191f224da060c3ff081e02c45e98575134a266431f8d6b132a266c3168475018211dc091825089bb267447c893e811f161c2e68157011e183a136c26d06290ebe1b183ae863b24bc050408f81fa0c72006c0710a4d0006000800d051a1f9c04784d984be12c21fcc28d0ba2204c1fc85c48143166c3c1400d801a130c050800d146a12bc26f40a18142130c00641218c820482046c641011900d6320803481ab190406a44d38c82179a266c64112ed027e320809e8277190409d44b18c82199a253c6410dd9127e320865e84eb190413a41f58c8207d224ec6410c3d0d4e3208352892319046ad448f8c8223da0f2c64103c911de32088fc8193190406444418c82222a21bc6410e9502ae32080aa884719043a3441f8c8235ca209c6410ffd1046320882887eb190436a43d38c8217d21e0c6410c250bb632085f28513190414442ab8c8216a2135c6410b41094632084dc848b190429e423f8c8218ea110c6410441085e3208216846f190468c42338c8234c2111c641047d081e3208b0e80eb190403a401f8c82007a0bec64119e9028600680010142088c03685cf0466290c51c82070fb2158409b817d11cd08ce213806d0466178c52c88dd115631ba119c5cf0fb2158409b817d04c22c62111c0a107d600320eec4f91b6d02861f7806d001a00040ee80a1148507761ea86db014228920bec5cf0b1e0a5c38b86bb0a2e1712050c6731a9633dc51e8233127500363b9875f0142003438487370ef2026c6378774801b1e04006800103ba05f43bc83ab0e45077638480a1801a15c400085cd0fb2077417080a10ee1080e06186fc83bb15c400085cd0fb2297c5288a1d077e28ec208852b084611820d5c2970df2136c59a418d85e21dc20bec20b123d059637e8091048902be303813111c20634644400d80da00343398782801b166c5214001801a130c101800d05da077427c800112121d4c057880d0a162372057c22314722354457865c8003000400682ed03ba05f43a985cf09f201b4057816514860f541fa88ad0b5d05960d58d4b046e17944eb88050d02059211bc4af14a506ae2e781ab0c1609ac111c5e5040f20142cf88d082fb190428785f706c624640968477032605f20eec75305da00342e784f907ae36dc05785bb083d04b627c850f06c6246448e812d0ac6077428941b7869a129a0b2cd4b19ee088a006c753011e00340db8a2d046e08bc430820702c908de0db8a2d001a023c3a985cd0ae233f443085eb146208dc1c088ce846f17342b88cfd10c206244ea898304a208da0dbc08f01061e0404781b7130509ae2098a391012026c6a341b7836e1d4c047826b0ff6142c12e88be836f1e0404785cd001a1d4c00081b704d6260c2b88cfd10b6097415788be84d71dd4047800d0b9a15c467e82ab08a609ac13f8b350a0a1b1c2968867054a1e1a155c15704fe09ae68e8722836f17342b88cfd13ba294443481eb07b20ee451d85cd0ae233f443484111a520aac16f81071a5a03c452e8049031206da08dc18909a100360068083011d02863738a41014228e2041c429137100363bd800d1466288c52b871f148100360418453001a285451582e10c7d00363bd800d13a6276c5ef86e713ad00363a9808f0ef6020c229800d0236285c50d8463078209fc15286a682371b9c31f8a388107023c2238505010628543f68a2a81070b8408d89d313b61b0c041871c823700043a9808f0ef6055c13f83c1142e055c13f82f107e60f4c2ab811b04d50f0668e86e710be1b9c1ea84b30782287c26988cc8763163c1d8441390ce182c46a42ed84060bb42dd8a2514b21c7c52143ef94a229842cc8a3a85db02bc516422f8a0200e2050c63f08461fb2000c001098602820b2c2af119d03a646f86b8816713e41f78d208003000405084f90b9e03a45168a35016621843458db7119d02ce00080a101d2265c1eb880300da28a40598a351a9605941768a2e84471454111886b14c6141434f42238b9e14542e1858f128503a600080a109f2173c6db86790446104c2ce822f055e03a2209c41309f2173c6db859b083f237415788708827166c53042238cf2028400083eb07ae088c52788d3148a167c403422380da088a1f7c6410bee143c2e7855b0aba07e428985c30b6214440828d1287af173c67e855b03f2238431b811f07ae06a60d4888d03ba17121ebc6410b9e33f40fc88c70c6e15742ad850f0a2614440c98d6f0b85088e1eb8b2505be088c02b81c501de0d5c24843eb89f2))) (q (ReplayFast.packedGroup 6 0x347c04582c68a23111c6628453063e1ef42888460846b141428384470f7a144411a44d184b604ac2c3843709660304132849f1a2e13422a7c6031ac2111a268c7ad0eb61cc43e5818908de0c7c2688c870a0a180c22345258f5e1f343c8831f077a0ba41a3440b8a4a32e2161c7a90e4e248c3ab41c3897e0002056c2590ba202b41618d1f022201bc07c8927038502b621482e10a7a189c149828f015a30943d787830f860f0c66583cf1a120e94205454d8ba2151e16082c70526044229ec6270fa511062e88441079d14b61dd8a8286671bc41998b5e8a2f145c26387d0811708b4045879d036514965b383371981145e3b585170d0e148e20785128a2f1dac3e885170f9d146668f83ce8a2f1dfc3df825b0baa0f0c3ed810718011456318897d0e69123617783f387e6154c246451384b617542d3841b8ace08a20f4c7c703d21f121bac3e10a260b3422741d591c207440ea88f083c7302420d8bf082a3078c2e2413f86ea165a090c849061204fc0a88120861f083418744fb89f6011402088c9039d126e665854719390e6e2b5820f041a126c17d830d003d0c3e2b3888d01a217120a7c1f50a9505361cd814f029a2f8c355830f0555094600e81f9027613ec128426b84d608a2289c3e10c0a138a288c7bd07861df2176c7a317a60bf4176450d8b9e1b12284c3c314f112760db840087b3114c30a4141829605020a6c65b093a242c2b5814c85ab1c4c358876685370cac16a83fc84d715b414d414184d62f4c0a0426f97a60f62068c26f01a111d61f1847489ef047c44c44df8a12139a253c215094d1046461841081931f9c064447d89ea11f2136c26d0f9910fe21f8550893b0e6c24e40ab8fce02aa0f4c58103d10bb6176822c8833074420c81c484d72f4c13544dd82fe238226cc2ef05d61e1211cc4ad0471106e17f842e8473163420d8209049e058411c44cd879e0e62121c58d047308e4121447b829208b222dc3710b35106e25a80010b36106c0d7874888970884116429b8c5a0aaa119c29b053208ca10fc2590ada0f941f1821e82a7165c2be857f0e91042e08587ba828324342008153028100d60778601006911061d383a90d6d08761d383a9043910ee0638415089a15b43374415818e113a1fcc7ab0da604421f6c3ed0b290fbe1ba859487db153c2bf857b0b6a254c36d898486eb15ec1ba408b811608a21ecc7a304520c1e18382f705550dee27b8573164d0de6116814906ef0aac11443758afa15fc4b74141828205f20c7c6e5031e147c1b5436f805a03c21b6c29d0a321fd206ac0d508910d0e0a5889c85731c5408487bc85670f1c03a426d8f3610543d442558d82048211cc239048d09460ca81cc8473082411c8228849b0e5c495839c845f0624646421b8d220ed429f4165852e05920e3c36909c906de5e984cc82532f4c26683fe818309640b340a1836e08c204bc515012e04a2006c45b02ae03f427140018002130c18e400180020284006858701821dec3bc825f09a61d4c3ba86d90eee0f84259840112621df20d5c25f09a504ae3488391025503a62c68ba0817b0b7c3f5400d87de0284000800d0f06166c2cb840f0a9a153c2bc857f0afa123416f8c4f0eee03a44cc881308a602f437f843a81d303a43a24105912a171205ec84f0b2d028600080a118120c74050877b017a1ddc313825709661cdc3a2877501c21df205ec0a10d5a0c72006c00d101a039440240a18ebe02f405040c1801a1c2205ec00d0e12103c3bc810908c60ae415440a1881e028204bc105102e0a82006c00d012e00042e885750fb200040068097017a030436b85750ba216bc20180f101a700bc0e340c1981204341ff856507f102f60068097051a1f9c26c842e812f03040698587001a00042ba85d10b5e2f4c0d580f101d6014c1ca838d0242100400c8097017906ae000800d01a6030410d822f021a06ac1f087e3051e1dec39b824d0e89027e2e882b3013d06ae000800d01a62f4c06085750ba216bc200839501de06ac2c3810d1042097c012845901da344434a856e8437096c37584de81cf039c10d837706ea2f0210dccb506f62f12073cbc7198e0de465b40c181a6003400080e707c20f9406080eb012e18740ab40c18002030420781070f021de438e877081cf161c2ba85d10b5e100407380f1005e0c540e382d1058a0b1c147825b1179039e20088470c222f4c2ba80e701de06ac2c385d10dc6116401a8423004a149459a825504b61484422821b017106ae2c385d10aea111c220883f0a3e148c05e8d351a75039e08685870ba216bc1a1802f0c52039c22783150fc60b4414782b1045a22f2069c00d000206ac06940bd817a171a0e1c5270b9106ae48185750ba216bc1f083e501da0e5441740ed8d7a03ba069c001085e030660483ff08060f941f1831504da00bc35e40bd8c321872047c42f181100363af8781063a00042e68575001a1f642f0808f0a0606ac3bd80c10e6e26b405e885f031624da060c00d0d5e0c72047c001001a0c742ba85cd0fb21dc42e685e10aea1f64060808f0eed030627a80c10162034a060c0ed018228fa069c0ef106603ac0e18684818303b46b58a54811f030c30485d90bd22c5a006c75f0f021dec3a9808f001a35c409a8722817b0efc1ec8722811f023c39b400d863a00341f6831d001a) (q (ReplayFast.packedGroup 6 0x54c104858f04da0d341b0836502d202a21b2c58f1a6a0d921a6c153064609b42c7820906c205241a6801306cb05a40ac434d841215dc1a6801b06ed09b611c826c86c322740a9426d8b36164c6a8826c869b163c087856f015205740be432d8ad21bca12cc08b10560962192c8510b890bde5e9849d05ee0c1c110822a85bb04a416e842e8647093c0a942c989e6163428d88f511720b2217cc5cf186d0bd60a4813d1186022c094849d080e0f4a176c7030b350b7617f849c85a72ad443e89b712ce2ccc4fb42cd8f42351c3d742c78f920bbc3d04235846a1c6a02ec05d005e03b20fec1fd047e3372161c42f025106363b9818d0ef50aae015803e84d309a44d4429398ce1ed202ec20f01da089c02e4291847e32e2144c7c90f423574000428780da1e8459287b884d327a44ab887316662a02132c14b11d509661bc82438906246c10f42238906088a0cec19d043d08fe11f8243155d06fe69981bf1569090e17482ef14f908fe17582ef14dd046e672811a83472f440d1844a846b1f0c084876e8463335c5b7833b19a5089e10582ab123608d2111c4ef0b1213920d1c01b0461022e2e88269011505ce3e887b90eba1f243c88dc10e65022e12c841b04b211c40a4826506ee0964132849f05260a442e884710286090c09e81a312660084263808b04de10ac0128323043a089c17a84b504b211c401084c704de052c38183ed04b5022e12c8265093e0a4c14884710042131c0b9808b08560a1c17a823f06aa0b4c191822307310a1e23880210286090c0a58577098a1744297425b8f5e1f0c3d087c90e3e1e42045c2590042099423885d10486127c149829105ee2fc425a8175011611742e184c50a4d05ce2e881730116108c160424384b2106c2388143027a099412c84d3093e33e41bc80250a3e0d940f442358ad6087c155423186d218d2117c2f5047e089c1918074844f05ec1aa421f86c235f20f4c48309d9077e63387c881cf011c02080e70d41077654f82e914f1069e17582ef14d902b6020804700ce1332045cd1f12fd008e00d83168043096416180210046022c12d80ad08522f4c060c2350f4502b6010808b0baa096c01180ad08522f4c3d1822d05da188c11488470c22168c2b580291b6e18a407680c102ea0be4160895903bd022e21780238a26008c12c808b04b202b4264824304ca07a400083f90fa61e843e18d070a29022e24c822c81032d74655833b194d008e12c8403004601b45b380811995008e0118259015a0f4427e814b0d9d008e2e88023080601b46db860b015a132412c8243034e00041bc867b0992120412c83cf01160e941d485650ada0fa41134023815a0f442bb85af09920964121826506f2008c0ba81430582140c1f78481003a0d3419281de804702b4264825904ca0de4240801d0bfa000419a834d094612940c281f70c9a008a08dca6b144a0efc52c40ad815a130c21740ad8236175c25d81dd084202b41ff41dd8976046c2eb81dd0621046e08d842f04b61e8c214411b84b21e8c170857719520dec33d80008043096401040ad87c600c44528314810f1e043b883bf0ef1008e276850280430b0c2bb802304620082014c47b008e0b341bb4021845a00a4010842f0296046c13281e8804308b405684bf00462084259831302ea189c1a880010042087c19d808716ad087e0438c96825708bc3e083bd0f1502b601480ad0256089c2b68830825702b4014814b0236099410f8830815b008c25984bf104202b440882270bfa252c2b5820d06a21344490864d08ae0d3421b40ad8052008c41084bf0966050c0a4813d02ea04ac0d3817d015a0ff41a88d1f065a115a121c1610485069e461804a8347068c0d3806f00e6104208dc4c902d2090a011c0230459022e1e883cf070e0e9416e402381160a1c01184728117046c045842c8237052c0008239023507960f2892e8117164c01482a30116145a117c3bb07861e3a0f2c371045d046e151811b0a2d00a612c822d02f600a20efc28919f213ac27685ab03ca0b1a014c0290aee077c118c5d7186d077e12c822d04b200a40a58149027a050c0ef8231000110b60a584c883bf0c4418b82cd09e6101424184eb03be1102118c02904b214441188149028613dc28c842d066913de1a6832d1ac2194403984e509da13dc487442d885a153c12c826a8a33052c11885110a3202b4264423184b208b401484ad04b2052409e81430a3a08c4000451d88fe0c4418b82cd09e635f428e84418c460682118c441028604f4259842d0052144412c8335069a11fc251823109da1ff4487451184b205d411644d18baa12cc199445784d6000221bcd6109d907f66728a83156e115c577415b89ce13a4023810e815b096c2ea82c6805311c4014825903fa02b4261806d02b50fbe19a800083fb02b4261842c82b707f40ad40ad815a164c03683f9047220741f743f98b2608e426442438412090a199c94f0581046e056808b02350be611a8b3d0a050b0e014822c84d71bec1998b9116c908d617c826a8237046c117c7c3082e1eba0f4c21f07fd046e12c85d1085e14f41fc854d023611046658ce5078627143058663045e223a08dcb3d0991022e29181c30966153c06084bf09a210dc16181e908da08d4045870502361c02045c58704b604ac132849f052212cc2ea85110a4e) (ReplayFast.packedGroup 6 0x133c1e2841f080a038a0dbc3630879069e3088847091d06760ce83f4833f0804098818c825706640a087f10a7609ec299812a833b067c055413786c624040f98569026d063e308882681b7163c06d418d8a7620941a740bd916202f42cd41738f1a1e64174877a82c713640c6415b80562fc20a5c01504a1052623f81ba828715d42f541418906087a09ec01b0bfd04de13988548257010c13a4129880200cc12a40fb833203ec34d4119833211f404a800700162fc4051856b02322dda051c90101460daa091c1a703b9039e13580e681ab0f0406a410f8982116a081c6490492141437740c1800e03b205fc48b0206090205cc28f0b1e127a054c5730d91025e0cc84de812b11f4017891680bb0b4402e408b930e075c4c6406b8f720d643c8405d824602e201ac5210a3e01d2014c363106a11342b485b71239006e05f8029096600d46a180290b1a025401a80a9011615dc04b806b10560de400e801b00160f9c257805d028612b406081d5096a0502060c51b09ea056a02ec029095e017204bc265012b02a401a80290aee163404a820902c212b404987c908d212da04ac08b015200a404b8035012a01ac415837901821f443d0822d0296043a060c029015212b428d8405018101ae045806a812b00d46a18035012a04a4137842e812b022c054836501520c8a01ac095006a04ac0a184dc825702a404a803500520b243e882dd0f4212b4087c7c90d6612d40004035815202545ac820f02c600a42578035018312d40b94035895a00a601a825d0c46043c014803504ba082425f8577047205a44a64029806a09742638627085200d404580290b0e173403183910c1d00a6014803504ba0302087c0350b9a0b6c0144035805215dc62e8034817f244c3114035806a063c01a813d001e00d4014808b027a082c09581b701522f2c0a48131085604dc461863d017e043c110819d045e0a220dbc20b05ea08aa09ec035027a063e0a18bca827b022c05487330e361dbc3e983ab0f8504ae01a8029118606da01ac13d005200d42bb81bf041222740c78343049e04aa0dfc08b0152063c14041b7829613f41cd822a831f04f4014818f006b022c0a18057006a23820c7c08b005204f4415825916b213cc2bb856d0ace15ac10782270706014c1b180ec82cf0c7c3c1413d80520fac0b3813c82f71c0c1664167811602a448a832e829b10fc43e848d112504f6054813d0262052c0ef413d913a0172068c1e70d990256045824f00d702a4197405d8152022c136402980520344311402981a2059c014857702f60172030c7df0a4d01764bc8095029604c405480290116018406887c900ba09bc381818e80bb018405481e5085e04a403581be805315dc17c805d00520344054813d0283260c0b9413d898e096a02ec02901a202a425f84c10e0610bc01bc7d307a21e0c6728cca805301840688577045a1e8c1378bd3036e050409e8143029208a40148847029a000418a822300ba159c1c185ab064a00dc28287a305be08b409884930f8e14ac1de850880c30344311806080d708fc03541a380020c44148418f837e09a417882d282e70c44000806d084e0f440fe414d8ad2120c18a840080c305cc03080d1029a12fc263862708522fc4006884d06e905360b980a904ca1c0c0a681e10f9105ce068816700c215dc0b9817b897e130c2e6852e82e703440b380a902e605360688b7e825705a411c406181a2018404a830704610256068822c80c30bdc107856d01a2068c04580d1031e189c17b820d0ace12fc263800109860d442a7809502ce0cb4116814900c205ec095826b00520c540f485050a56045c477814d0e31063e05482f7041a159c0688167065a063c116813103bd063e17e818e860f131c4c142f781a208a2161cc670f9908c60a581310152077e0ef87cc83c31e443d786e70f41058e12e82f7058505460b181e102a1053606c8c38827f225c34b889281a304fc0bc8bcb01a2173c183887b061e08aa068c0a904ba0c1c0a6825b011602a4127825d027e05e45e58307045605340c1842b0e0615ac0bf84ff0982242c45d83d10f060c4c0688230865f1dbc191c7c30e3607c46a0414d82f208ac2b6825d029a0c8c26442a185420412183c179179604fc127825d0152022c140c75d0e661d443b78b330fa109965f8834b181104fe140850d04ba05e4054822b027e083c197825b02f208ac09f825d041e0cbc05484c1069904fe140850d02f20a04115830702fe23a4465825d015204fc12d823d04c908c611881f10edd04fe0a6813f17e10c1e0bc8281045615ac0bf88e909ea0974054836106d20c1c12d43698a1e173c2a5838909c90c1e140825d06c205e4115817f11961324183890c86cb20044c989fb14021b6450343618502097405484c1097605341a6c06d0fa61e0c29287a0850315dc17c80a904ba022c3e9876f05021cca17ec2fd04c90cb60d08cf900de01cc290832c865f050417b84c8865b11742e5432589b60c92191c7f708410a060f588b70a61033e06780fd01fe171a136c76f0e661f4c68e81f18eba0a043a840a18a3611fc2c684f5096a05b4050403583e200d4078413f860e1322043c12b010d02a605484ad01520d0c09f42398b1e254469a809284470c5442383c10445071e196832e82b7056c022810f038e007a054c2390646)))) (q (q (ReplayFast.packedGroup 6 0x54c01140418986131427c821100820e2c1b6858f118a0acc047824c808313e400c800f0abe1bcc20a8295056625d2011c4f900aa01141ce8397005e0b7c02080190986131425780110716000418988a5062e008c00e83e701aa113c21e81bf03da35940fa842700da152c049813f01e602042e082a50b7d024e50886971419011626184c5003214dc1c5808f077213e40ea82b305320f64022408d9a06112202ac4f9002236dc0018445012631fa022c06d008a118452c404580da053423081a315861964572401180220d8c27c8055070a0d6c02280190b5e15842a282790cde066c15985c1029d015622285af0aee000a008c4f90b5e157c20a855b0ac2011402a8011056501562af843d003213e44ba401989f2047c00c843b0b9e18bc30584fb03f201540e68191011a0acc2a54055803213e42e785af0c5e182c27d843b023e01540c881c103e501560fc856109f613e413b82070a960f1c1194019823e13e4222835b00aa00642d740558ac219bc09b8278803307e400c835f008e13e409d81d3107601540ca801e8033047c1af835b088a00640038219019219bc09bc23704f9047e09b87550c8a11242af83e7023e01540a5411f887613e41ce81d7023e0aca09bc1370036000a0a3c9550b7902560a3809483670ee41ab8d2e834f130c39f41a58e7203943a041a1898e1cda018c031062a109418c416580ae05940e84155803a002c0aa4123834a0fc40d08aa10036048c47641a589660fc20d1c4c3154e068c00d88ec83471a2c25d8a9e834312fc54f41238dea19a46a88aa70ae204d443b84890b9a131c5158cfd02450626260878282131e5c084870a82df17342c3844718fa17120b4c5710b9a1f620b2c0ef030e12f20afc029001d00ce64484bb0602099c09080330bf601b42188b29093223840bf834080670834260803281a3042415680d10da105761f2813a80bf0fdc02f82bc814f11b405341598552041c190411f8322073a07cc1070e3903de1fd831681e703cc07b8b4b06722d3207bc33b067a31c2079cc6b168e0d1463640ed84221a241d840cf8ae617441414097861a23ac2d9409589fe11e40ed819911d6025c47f80948197001401f40c5801e0692020c041008e0e7205fcb6316d210d45a0402d89f20f2425c80ab060600b41d04053898a02fc28784bb018a014c05f84ef023e02ac0168b83034206f4642869c818b05d405f84ef0d3a12ec055800b00a602fc2778543074613942ae8c3680a702fc27784bb015600c401680530cd60e7c016800706de2494076880f082502fe00786388157047c00d8154814f1a5c5f682df02621062049c56104f9024628381ee80f713f42a440778ae604dc23c897b033203140a080ab042e2ddc4728617051501d639981890eb9016e07b80f902ad00de41e87a48047001c01140338c020f3a015c2cb0655003622d83b10b1e00040db800d095e12cc21781e50056056400080f300660b1c65c403396ce00dc0198057104e01ea019c077179100ae08b8c6503ba0b5424687a0801b163c006862703ca13242e7816702ba3302006c033076210bc05f829f001a00ac01383b6805700cc21780930852003420080bf053a0a7c2c781b7038a0ec40158847106618741db802f01aa116403a402b8126130c2b8858f036e0ec4133862d08ee0784107818509e6029a006c033085e02fc14f80930ae210a42c781b7001a016c5f880910056211c2538950817f163c05f8156801b00cc0e283b1022e10bc2a78093098615c4214858f036e0004200805b05be003404883d1108e183431a80cb042a069c0d9409188ea18b400f8245041e0244123405b885e1734019809308521004067802f00b60e542f040cf806610bc2c785cd038a033c1d88117000206cc38a870f0e2225c438640f3804e01fa03dc20b18e900ce0af81610066164c1b8842f099205bc5b3858f0b9e00040b3840b19820cec66585370fea170c14f83a7056611746048310806705841d88033098610bc0f2858f0b9e059c66080f302ca01ec1b983d7034501ee261816102de10bc0f2858f0b9e059c660800116ce102c19d849b1996155403d8bc882cf180c6b085c282bb1e0c3e6831f0f5d03ce0f2842f022e31943b787af02ce0ae2019c1610992189c019842880ff03c407980ee806705840af815d02de05ac0b484c900660f440438b6500fe326a019c54f0002189c2e68575043e05f41fd826b00660e4c2d7421f88ea17342c5857502860414243823a842b0b54109c6690e29083e10a8d36841b07dc0a388e0841722a43994209876a362a100c2bb080107fe45b87d280c3018422340d981b230e406c8bab17c903ce079811483fb04ec0e5404f809e1cca02fc2df026223aa027c79112aa017c027871a83e70acc1ce41e988f224720f0c58b036e024c413840083bf0d5c27541dd896a05662c881b702c210bc0ac817d07fd024e2c585710ad215b40494159800e0ffc2b68158838b163c0e2411b82362bbc2968a6a8297052c00f4091812220d20b2c58f04220592053c1ff014e23ea0ebc5410739014602880c083ab001400b83170e0d071614b85de836f0064109815d02b1014e02982b6805313cc0148d03036d00a606180288327015c0c980f0837f11643c941bb8b260bb20c9c10d0a02015c0fb86550c6e064c03a835d038a) (q (ReplayFast.packedGroup 6 0x1e840208119003a0ff202bc03b0f2201443e98045016a0254260873305ca024a029c09b007601443e9801b003212243c884b50dea024c03b820a80a312bc3e68045016a00ec3c88051012a1f245a7805680a312ec399801b00321a3c3e4404580761e4402287c900a61f340288b4f0fa6015e262878280a7006c00c8045000600ec6b8820b09ea04c4153875102c217c4682896880a314a4001803b0f2201143e487b90f9a19a45a7894905be1e0c3d080410805011601d879108f213c4029813111d60b7c25d87d30206062201dc0510e3601143e9803b0192000c3dc801b00320a8c3e1823512b61e8409b81e51806024a028c2a300a2015c03f405380360482028c03b0192006c00c814f00760324001801b003211e40288d71026223ac03d82df050d014623c801b003236f43f74045897600ec064801b0032143c02283d7029d0116022801b0032032410280030f7236d438d404584fe1fd40f8403b80360a8c01d80510fa612ec02c819900a6082c06d82f9008a2c2a02cc01b007601443e980850f92082c34c82c280a300ec27980030f7201443d0805900be1ccc02b863703ce2054078405f9a3a09fc13d8277016215ac0ef82d680b3000c01d801b0ca6061c0cc873303d606d468e8131041609fc475809705f60672028c65300a201643e440518036006424480510e66082c0f5864318ce0f6c0c3808b0f99014601d819903a20504098801b0032194c0ae81128077006c00c86530e3600ec3d0805f0fa602643e6806b0f9201546338733026201440c6406b80be1f4c01d87a10ca6016623c806b0fde1ccc09880588133026404dc4ad0f91026602f87d300361c6c00c80550ff21cca02fc03b0f4215d400d80190546017c25d87c904161bd202fc12b04fe04ea01dc71b0036006401d87c910361ccc6e1819f057900ee00d80190136017a014c4bb0fa5000e151801b00321f0c00180b5007602643d08703013a00a42158152813b00ec04c87030f42000c05a801b003202bc38d8dc30aae102204cc03b017a1f241f080ab114100ee3e18791000602d405e87c900360a8c132803b0422011408f80c30e0612ec07580f90fa500ee3d087c30546006c00c87030856054c00180b505461772001c265003600646bd8263017a1f24219801b00321e844aa80990136027401d80330e661c0c00187d100ea35e46b880b7026617e426087af0bb6024c1718d28800700cc39981e90006141436387d2807702f43e4803b0e6612ec3e981ff19e100ee13180bd0f921f0c32785cf0fa607fc09f827f03e2163c381803a817b1f0c092879104ca02f2092c1e30f86006c00c82a30f4204943e883af0f5e1c0c21587cd07aa11ac2c08d8d016a00a40a9c71b022e2f32092c4890036006426580df015e0324092813102ca082a057c01b0032080c00780af0ea1037e00d82a30e3608d44aa811f01be042c37f8044829f082c6b8414d895a1f320a5c4bb0f9104fe00d801902b21e8400d8019040a370c38d411f822e08d408f413b8ede08d41544137805a3152096c7c30f221f2409680bd817a1e82096c7c30fa21ebc0558c09007902f638f87ae81470e5407840518ada11d43168216803f02f42cd401d8ad20f941f083e3003a028c028801e807714ac01d8460824b35c43ae401d803a13d4242819709ce259427541219ae2006208fc95517d5043608682c4821f35c4064410b803235ec0644109871e0f4207bc6690f9902f605e810f021502f605e845e81e7016c08a40e582121d82064c0c90eb1035620b8176819302d426380c90eb602d42e68587012605dc20b875680ef13d403b40c9898602d2063c381003102d63ae80e50ead02ae016842e8127070c18e408f859e03da040c0710101000e001812c811b2224090408b8292022a040c073043901de34682eb08d2040a035c03300ed016667389070d8d015609a87d4808b006c130403d89961ee40088cec805b131458d8425005a103c01e81ff08c21f0a016c425005a0bfc58d87c30f5e103c5f880b50f7101062128b1b0f5e0f7401e87c30fa6103c31f879105fe13cc1be403d963610943e987c3005a114c3d784550f72006c00c85ef0eba00f43e8861906ae138c058864b1aea1f3413f84ab0b1a1f2433f85ca807b18641ab83e116921e441e5861a805b2c6c21287d30f86103c2ba871b005a1f2401e83e10082114c30c8357008a01543e884f5169234843c886830edd01566ac85050a0e1f342c680a50b9625b43b7404583c61ccc38d861906ae1f4c3e186dd0f21010601e8b1b084a103c3e1846103c607fa01ecb1b084a1ee458d84250e361f0c3d783dd08aa1ae43ae840f09ae1dbc21c846106ae0ee40ff8d6b05fe02c41cb8c4109e60bca016cb1b084a1f0c3e987af081e00b43dc83dd08aa18fc3c8843903661182016c30517e1008e00d801980321d040d081a70b9a161c39d882d02ed00662c981a4802301ac3e840038b9e00640af801109f236dc00c800306c600f429a80ab005a055409280228007004427c8db7003212ec0aa800300820cfc2d785611a4d010600c84bb002213e46db8155098a1784011c4f90046038c1cb400389f236dc001808c804713e41e480e300b20e7a008c4bb0022008c01ec4f906c6071c29c84e9018e0d4a011c4f90022008c59385610079008e00880550082) (ReplayFast.packedGroup 6 0x26228800881170d9c004408988b20022042c48902c501fe318809280f7045c16a863317e901de62f85a518d901d62c084a080db130c022406b8776024a032c6e1021901861f0800880bf2fc4004405d8892002202cc1ad1ae1015e65d8cb5086a312a02ac33506aa024a029c72d0cd21cba028c2130e25001e003850a809f001c02e404d800e17aa025c0070fb101060038844803f001c0934003803e131c001403d800e013409e403184d6024a012c3bd012500461778092801f30a4049400b800e33f2004c01f0006003c00840078ae2000c2ba81ba8003161c0d584c7137210a412f800b03ee001c4dc803d0966130c00484c70c060d4402d80410001002e01e85870966130c12f8009097e15c42e8804b0a06002c15a81048017161c03980248013086c29f80b900ca149a003c4471372055c15881010d22357c259803d098601841d98001096600f4261806100ce161c25f8157098e1a446af85d1108600fc0048007001606a40fe8503007100062c384bf098e00044dc85710ba2006c1358611108a00c4199403d807a01262598044807b00f412f8045803e000a01ec01f0006161c2e884c702ce00f400084d300b626e4261857100360d44214804104d6184443a83b1013e26240a8818f03090106421803f0222056c060403d897e007c26084bb085e0f4408d81e5199500ee2e383b50b8900d62638257001900ce019801f13ed00ce01d858f006a27d42e684c713aa1ad42078032807701144f7803b13ee010401e89f10036099c460868f10b9010601e89f1008a27bc02089d5169e279a022c03b097e27da01ec4b300790106263803d93ee00ee0d7892c806b12bc4f884c31aa227da019c1770245007607e80ff02ad003e261800e802312fc3d9400f8f6e00442e68587001e007409180d51509007600787b10b9a161c20e8176802300442e6800f12ba1e245a784b30f6900460118729026a12cc149400f92c61ee426381c28007003c13280110fa21f0c001803d0f5d000e001876f019e006c001876f001e15d416c8032801f006c007895502f5003e01a80110fa2003c03a80c90036006400e83570f421f0c6bc80b100761ee421a84a90036006400887d1006a003c06480750f8635e400e8357016200ec3dc84350e06118a01dc44d0e061a4a01ac0030ede02a412d801d06ae322408384cf07721f0c3818466803b00740c380110fa200d43e984bb008100d600e818700221f441738839029a1f2200ec0030ede00743d08035026207ec01d87c903ee369c0e5879103fe012408e403b80061dbc351801c806b007401a80030d461dba01ac0030ede00743e481f700221f443d0801b0032110c3c882250c6e255200ec0110fa2006c00c8733003a00ec03a81b1006900ee00887d1003600ec10584d508de053201dc01b003200ec087404185ce1f2200ec73300221f4400e8131008201d40dc4041826200ee008801b003200d600789550449007600d80190e6600443e880030ede00740078075006a0c6c06787c8806b1e843e180030ede1e441a487d306f6191c3e4401d8036051c027801b12aa000c3b78035071a007435f820a806b006c4aa8bfb04161304218806d182900ce39987c90022031c3e84029855e032200ec01b044a0062008c0030ede00443e4857309e23482008c0030ede006c00c84890ba200740148751002202d414680fb0416181a008c0290ea2007438d80030ede174400887d30066146c4c8858d0b8a09fc01d80350f2100ee019858d00061dbc2e8851b0b8a09fc00d80190fc2052201ac453003600643e183bf08ca35ec06b8624806700a43a887cd0036006400e871b0d1e1ccc27a801b003200cc24a87a08067000c33a876e8053000c3b7801b0032228c3e6868f04a61cca00ec0030ede194c1d8801b091200a410582c3003a000c3b785d10ca611fc28d89910b1a17142118209075a20da014c02900061dbc2e8865309ea00cc4c8858d11020092019c0030ede174427a85e10f42122432987cd1292064c3c8402980061dbc2e884890ca600a439984f50bc21e840c9879105e2028407b40298ea2006c0c58018803b000c3b785d10912006c329828d003a082c63380e90f99007614685d103321a6c3f8827b01fe00d2008c01100061dbc00d801d097602cc105401d8296000c3b785d7003a15d44c4873300360064257868f0f99007600e80030ede131404984ef0bae10c40368029048600cc25d85af161a038c58e403389760b1a014c00301661dba00ec0030ede03b43a8801b0c0e0062008c4bb095e1f3426287910f922d3c0494003803a1f4400887c9006604b4053801d0022000c3dc871b0f8604b406f813703ca135c3d74011802200a2019c0110fa6052c00e87d10e66006c0634011803a1f4400d801900221f2401d80330e66082c0f580550d961c6c00780b48077004400e812c806700cc00d801d0fa200443e4803b12aa04dc34b82df105d00ee00887c9003a029c3e8403380221f2400d8019003a1f44280810b02e21d4404887cd0b220584125401180360064020801100661c6c01d8225026213fc06887c2807700cc0468954802300743e88003002200ea020c733003a1f4425680890f9900ee325814c803b014c3e6803b0f22006c00187b900a2011405a865300ae1f242648c670cd22524098820b05be))) (q (ReplayFast.packedGroup 6 0x238400ec31107a2021466e401780561eea005c00500060b82004c05901910016001800f07fe0f8c2b684030056002405280050096029c18a80bb005e02240784005801e0ffc1f2809d000a00740664005801e0014041840305be012402f806d0056029400b800b066201445918887012a04e200bc08305be021c1e8823d01b20142004c02b00360064024800300ca003c00280170046015416f80170026003400488e1003e00a4029401f800601b400b800d0026002447080250e5a001c03780ad0a0a029400f8020804b001c00780a3014a00ec04e4023800e01b405180a500d235fc04d4009802e000c0098009001e001c03680a3014a027420183ff00760c2c2b4856d00c601bc038806902fa04bc056852709b613840cb8974802f001c05180a5000601b4002800f00ca006c1e8801705be010418a809d005e00ec02d801d00f61cf40284017800e01b405180a507fa015403083cd007500160c18004802705e4002400f806e0012006c17f000900260b68004800f00fc002c00300560014003801b00690016006806d009a010c0028017008e019c1e7802b011e0c5c1c8800f064e0022006c00d0026010c00b804700ce0e44065805d064e015a006c007003600ac00640218f8e012c014400f800e006c065800c8013025c00440078056000c036801b000e003c01883d1014a002c00c87490f4e062c393400f80da22d40078091004a2af44b58a71031602ac43f400f80da2b044b98ac700d6003a009c4290099003e539818b0156220a003c003000e0124026840f001e02c4027400f8006001c046804900ca01e45e1802700fa2d82003c003000e012401187a90e9e0294036800f005a1ef43e5809119e2002c397400f814a01b40078adf15e2024401883d1015602cc448400f804200440918ab3001e004a010c04d081e062c694801382462acc43c80910062002c1e84007813201cc0248075000601b400d800700ee006403f8081012200c4070800300da004c1e7400780da01342078033007a022c0498007012200c401c8021013d00e603683d1014a13cc01c403d807a013204dc143015100b6026802d07a2021c018407b8272221c04d80d880030004072403b800200ea022c00100f500d601a804481671aa4022401d803a0112058c00101e60112057c169008902b6000816f008902ae133804480b7016c02240a980020a82053c0010c7902962e680448147161c022409f8002282204cc0010ec500ce000803281270004505408b8002280a044c0010229020e0008116810300043b3407f80021db203bc0010ec901d6000876880e700043a140378b4a0112018c045098e01143138001008a302c0248065197e01cc018802701e62f1c63180dd01e200da039c04900ca32fc207807300ea023415f87bc80eb0afc3d24073850a2d9403e8c62806f000401b808d0e2901962a78044802701c403983a70025017e189829a809f01142a7808d00ed01363138044807f095c022403d881e029a01cc089079d00862c1850708de02342504015802219a2000c045098e01140008082800f11542c0808d08190006022825f002a00040038331008a000400a80070baa257411e4001808a1754010895d00023182010c045002a26e4010842500da042401c4021804200f402284c30e6100f602280210966011400a82df13721094207872f0e4e1cac04680910125008602284c3008a005401f830913721094010801909660b7c027805f008a26e42128007002a008400c83090b460c4c1fd84d3007a013438987150e1a1c4409a808d012231e2026c0451372032400a8309084a008400c8313055e1eec3d387c501220234026405f970e1f1a027c045000e016c088403f808a000401f8045002a001c4dc84250b0e134c00e84bf109901366078bcf01ba31aa01fc045137210940108015007e12fc0c7403f808a26e42128021003200542598313000e011426184bf010e036438987150e1a04d40468c78805712fc0224015808a26e400a81810b4a001c2ea8546802b011425989b90b461694003842500be130c25f801500d2022c26980a50192141400f87190f5a07641bf87c0802b011425989b90b4a109400a401389220172003c0450baa26e42d28425000e032c0138201030200fc0328d6309621ba2003c0450baa26e42d285a3098617840038425009e004c01583d1079e0e4c026804b001601cc04080c5058205ac0ba812880af026402b402b808a26e421280070b4a12cc00ac02b0061004e02284b3137216940038425002a004a027c0451372168c2d284c30966001c21283b1036e004e0028013002e019c0568329079e039a00fc07f0f7a1e9404687bb08d601d2003c0450072011425989b90b4616945e983fb084a0ec41558007003e027c07880a301a5001e02289b917a60ec424b84b30b4616941fd84250042175401e8145039224844ae83df000e03bc138804e803f01142ea801f0665026605f8099015100ee307803b16a603d2050cb0900220fca04bc0a1017e025c054ccc3189a10d465e401f803e061201dc03b01e902860508cc6810b02140b940a7802234a2050cccd086a314204ec06107fd022e1d380f480bb018402e40898a3e022c04488f281270d1c049409b8672024a04cc3370125025e19d8092812b0cf404940918786024a046c31f0125) (q (ReplayFast.packedGroup 2 0x229a002c0050f35000600280010016004c006806d0006003c01580190f3e1f1c00887e9160e1cc438c88e1010e0052000c00b002600340368003001e00040158081000a006401580450056001c3a680170122005405580af00121cb200ac00500560072000c005005600540198123012233c423380010e4a) (ReplayFast.packedGroup 0 0x3003600ac0248001000a00043e280010142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22241 : (runProg 6 (evenMask 217) (s22241,get4 s22241 0) p22241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22241 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4989,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1235,Z5630,Z1235,Z1235⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7109 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3495⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5281 u107 107),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1554,Z5748,Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z7592 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4298⟩,⟨⟨(R u71 Z748 71),(R Z5387 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,(R u126 Z2818 126),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5491 u112 112),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6871,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3032 57),(R (R Z4846 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5659,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z7251 u28 28),Z2256,Z2256⟩,Z3821⟩,⟨⟨(R Z462 u12 12),(R Z5318 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1600,(R Z5769 u112 112),Z1600,Z1600⟩,⟨(R (R Z2634 u52 52) u179 179),Z7701,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4472⟩,⟨⟨(R u65 Z845 65),Z5408,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z6713 u74 74),Z1779,Z1779⟩,(R u127 Z2866 127),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z1070,Z5527,Z1070,Z1070⟩,⟨(R Z1976 u110 110),Z6921,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3104,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5196,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1388,(R Z5677 u107 107),Z1388,Z1388⟩,⟨Z2332,Z7314,Z2332,Z2332⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z632,Z5342,Z632,Z632⟩,⟨(R Z1654 u94 94),(R (R Z5799 u107 107) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7750 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4560⟩,⟨⟨Z899,Z5448,Z899,Z899⟩,⟨Z1831,(R Z6769 u28 28),Z1831,Z1831⟩,Z2920,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z1108,Z5564,Z1108,Z1108⟩,⟨(R u8 Z2046 8),(R Z6993 u28 28),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u127 Z3257 127),(R (R (R Z4886 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z298,Z5248,Z298,Z298⟩,⟨(R Z1443 u76 76),Z5696,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7447 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4102⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5367,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1713,(R Z5839 u112 112),Z1713,Z1713⟩,⟨Z2761,Z7829,Z2761,Z2761⟩,(R Z4614 u107 107)⟩,⟨⟨(R u84 Z952 84),Z5468,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1903,(R Z6841 u28 28),Z1903,Z1903⟩,(R u121 Z2953 121),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u71 Z1172 71),Z5594,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z7061 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326,(R Z4945 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4995 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1265 121),Z5639,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R (R Z7131 u28 28) u74 74),Z2198,Z2198⟩,Z3503⟩,⟨⟨Z387,Z5290,Z387,Z387⟩,⟨Z1581,(R Z5755 u107 107),Z1581,Z1581⟩,⟨Z2560,(R Z7646 u28 28),Z2560,Z2560⟩,Z4332⟩,⟨⟨Z774,Z5392,Z774,Z774⟩,⟨Z1755,(R Z6150 u74 74),Z1755,Z1755⟩,(R (R Z2848 u23 23) u39 39),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1032,Z5503,Z1032,Z1032⟩,⟨Z1954,(R Z6885 u74 74),Z1954,Z1954⟩,(R u121 Z3046 121),(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5038 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5664,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7278,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3866⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5322,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5774,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2693 116),Z7718,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4482⟩,⟨⟨(R u65 Z853 65),Z5431,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,(R Z6732 u74 74),Z1814,Z1814⟩,Z2878,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z1075,Z5540,Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6926,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3200 126),(R (R (R Z4871 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z247,Z5206,Z247,Z247⟩,⟨Z1392,Z5682,Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),Z7347,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R (R Z4024 u12 12) u76 76) u112 112)⟩,⟨⟨Z644,Z5348,Z644,Z644⟩,⟨Z1659,(R Z5805 u107 107),Z1659,Z1659⟩,⟨(R u116 Z2713 116),(R Z7755 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4568⟩,⟨⟨(R u84 Z904 84),Z5452,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1849,Z6787,Z1849,Z1849⟩,Z2924,(R (R (R Z4804 u12 12) u76 76) u107 107)⟩,⟨⟨Z1121,Z5574,Z1121,Z1121⟩,⟨Z2068,(R Z6997 u28 28),Z2068,Z2068⟩,(R u127 (R Z3261 u125 125) 127),(R (R Z4892 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5252,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5703,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z7468,Z2507,Z2507⟩,Z4116⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5373 u107 107),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1723,(R Z5845 u112 112),Z1723,Z1723⟩,(R Z2769 u125 125),(R Z4652 u112 112)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5473 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1914,(R Z6845 u28 28),Z1914,Z1914⟩,(R u121 Z2961 121),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u8 Z1196 8),Z5606,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u121 Z2128 121),(R Z7070 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1274 121),Z5648,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,(R Z7154 u74 74),Z2243,Z2243⟩,Z3519⟩,⟨⟨(R u65 Z424 65),Z5298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1588 127),(R Z5759 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7660,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4344 u112 112)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u112 112),(R Z5397 u112 112),(R (R (R Z806 u72 72) u76 76) u112 112),(R (R (R Z806 u72 72) u76 76) u112 112)⟩,⟨Z1759,(R Z6538 u28 28),Z1759,Z1759⟩,Z2854,(R (R (R Z4744 u12 12) u76 76) u112 112)⟩,⟨⟨Z1051,Z5517,Z1051,Z1051⟩,⟨Z1963,(R Z6892 u74 74),Z1963,Z1963⟩,(R u121 Z3059 121),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5044,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1355,Z5668,Z1355,Z1355⟩,⟨(R (R Z2294 u76 76) u112 112),Z7296,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z599,Z5327,Z599,Z599⟩,⟨Z1638,Z5779,Z1638,Z1638⟩,⟨(R u116 Z2700 116),(R Z7737 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4506⟩,⟨⟨Z864,Z5435,Z864,Z864⟩,⟨Z1818,(R Z6742 u74 74),Z1818,Z1818⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z1082,Z5546,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z6936 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3242 127),(R (R (R Z4876 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z290,(R Z5213 u107 107),Z290,Z290⟩,⟨Z1424,(R Z5687 u112 112),Z1424,Z1424⟩,⟨(R Z2347 u125 125),(R Z7357 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z650,(R Z5354 u107 107),Z650,Z650⟩,⟨(R u65 Z1695 65),(R Z5819 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7765 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4578⟩,⟨⟨Z909,Z5458,Z909,Z909⟩,⟨(R u116 Z1861 116),(R Z6808 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u57 Z2941 57),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R Z1127 u94 94),Z5584,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z7037 u74 74),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,(R u127 (R u126 Z3294 126) 127),(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5256,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,(R (R Z5718 u107 107) u112 112),Z1485,Z1485⟩,⟨(R u57 Z2521 57),Z7479,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4248⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5377,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,(R u126 Z2803 126),(R Z4668 u112 112)⟩,⟨⟨(R u84 Z1007 84),(R Z5477 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1922,Z6856,Z1922,Z1922⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u84 Z1209 84),Z5612,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2151,(R Z7076 u74 74),Z2151,Z2151⟩,Z3422,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5016,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),Z5655,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z7167 u74 74),Z2248,Z2248⟩,Z3608⟩,⟨⟨Z450,Z5314,Z450,Z450⟩,⟨(R u127 Z1594 127),Z5764,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u116 Z2602 116),(R Z7691 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4446⟩,⟨⟨(R u1 Z814 1),(R Z5401 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z6554 u28 28),Z1763,Z1763⟩,(R u127 Z2860 127),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z1058,(R Z5523 u107 107),Z1058,Z1058⟩,⟨(R Z1972 u110 110),Z6913,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5049,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1373,(R (R Z5673 u107 107) u112 112),Z1373,Z1373⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7302,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5334,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1650,(R (R Z5789 u107 107) u112 112),Z1650,Z1650⟩,⟨(R u116 Z2704 116),(R Z7744 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z4540⟩,⟨⟨(R Z887 u20 20),Z5444,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1823,Z6758,Z1823,Z1823⟩,Z2913,(R (R (R Z4790 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5555 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z6942,Z2030,Z2030⟩,(R u127 Z3246 127),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5223,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1431 84),(R Z5691 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2441 127),Z7377,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z4082⟩,⟨⟨Z654,Z5358,Z654,Z654⟩,⟨(R u65 Z1703 65),Z5826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2748,Z7798,Z2748,Z2748⟩,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5464 u107 107),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1879,Z6832,Z1879,Z1879⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z4819 u12 12) u76 76) u112 112)⟩,⟨⟨(R u71 Z1165 71),Z5590,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z7054 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3317,Z4933⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5272,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5732 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7547,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4278 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R Z5383 u107 107) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5866,Z1743,Z1743⟩,(R u126 Z2812 126),Z4714⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5484,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1931,Z6864,Z1931,Z1931⟩,Z3018,(R (R (R Z4842 u12 12) u76 76) u112 112)⟩,⟨⟨(R u84 Z1221 84),(R (R Z5618 u107 107) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7083 u74 74),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3445,Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4992,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1239 57),(R Z5632 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7119 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3498⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R Z5282 u107 107),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),Z5750,(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,⟨(R u121 Z2550 121),(R Z7593 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4302⟩,⟨⟨(R u71 Z749 71),(R Z5388 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,Z6014,Z1751,Z1751⟩,Z2821,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5492 u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6873,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5660,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2259,(R Z7252 u28 28),Z2259,Z2259⟩,Z3823⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5319,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1606,(R Z5770 u112 112),Z1606,Z1606⟩,⟨(R u116 Z2645 116),Z7712,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4474⟩,⟨⟨(R u65 Z847 65),Z5410,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z6715,Z1792,Z1792⟩,(R u127 Z2868 127),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1072,Z5528,Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z6922 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z3105 116),(R (R (R Z4868 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5201 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1389,(R Z5678 u107 107),Z1389,Z1389⟩,⟨Z2334,Z7320,Z2334,Z2334⟩,(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z635,(R Z5343 u107 107),Z635,Z635⟩,⟨(R Z1655 u94 94),(R (R Z5800 u107 107) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7751 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4562 u112 112)⟩,⟨⟨(R u84 Z901 84),Z5449,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1833,Z6773,Z1833,Z1833⟩,(R u116 Z2921 116),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z1112,(R Z5568 u112 112),Z1112,Z1112⟩,⟨Z2047,(R Z6994 u28 28),Z2047,Z2047⟩,(R u127 (R Z3258 u125 125) 127),(R (R (R Z4887 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5249 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1447,Z5698,Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7448 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4106⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5368,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1714,(R Z5840 u112 112),Z1714,Z1714⟩,⟨Z2764,Z7845,Z2764,Z2764⟩,Z4636⟩,⟨⟨Z969,Z5469,Z969,Z969⟩,⟨Z1905,(R Z6842 u28 28),Z1905,Z1905⟩,(R u121 Z2955 121),(R (R (R Z4829 u12 12) u76 76) u107 107)⟩,⟨⟨(R u71 Z1174 71),Z5595,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z7062 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4996,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1268 121),Z5640,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R (R Z7132 u28 28) u74 74),Z2207,Z2207⟩,Z3505⟩,⟨⟨(R u1 Z389 1),(R Z5292 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1582,(R Z5756 u107 107),Z1582,Z1582⟩,⟨Z2570,(R Z7647 u28 28),Z2570,Z2570⟩,(R Z4336 u107 107)⟩,⟨⟨(R u8 Z778 8),Z5393,(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1756,(R Z6362 u28 28),Z1756,Z1756⟩,(R (R (R Z2849 u23 23) u39 39) u63 63),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5504,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1957,(R Z6889 u74 74),Z1957,Z1957⟩,(R u121 Z3048 121),(R (R (R Z4852 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5039 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5665 u112 112),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7283,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3868⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5323,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5775,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2695 116),Z7723,(R u116 Z2695 116),(R u116 Z2695 116)⟩,(R Z4486 u112 112)⟩,⟨⟨(R u65 Z854 65),Z5432,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z6733 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R Z4777 u12 12) u76 76) u112 112)⟩,⟨⟨Z1076,(R Z5542 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6927,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3201 126),(R (R (R Z4872 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5210,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1393,Z5683,Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7354 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z646,Z5350,Z646,Z646⟩,⟨(R u65 Z1689 65),(R Z5812 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2719,(R Z7759 u28 28),Z2719,Z2719⟩,Z4570⟩,⟨⟨(R u84 Z905 84),Z5454,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1858 116),Z6788,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2928,(R (R (R Z4806 u12 12) u76 76) u112 112)⟩,⟨⟨(R Z1123 u94 94),Z5575,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2078 u72 72) u112 112),Z7003,(R (R Z2078 u72 72) u112 112),(R (R Z2078 u72 72) u112 112)⟩,(R u127 (R Z3263 u125 125) 127),(R (R Z4895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5253,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5705,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z7469,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4212⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5374,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1724,(R Z5847 u112 112),Z1724,Z1724⟩,(R Z2770 u125 125),(R Z4654 u112 112)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5474 u107 107) u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1919,(R Z6847 u28 28),Z1919,Z1919⟩,(R u121 Z2962 121),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z1197,(R Z5608 u107 107),Z1197,Z1197⟩,⟨(R Z2131 u107 107),(R (R Z7072 u28 28) u74 74),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3415,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5012 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),Z5650,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R Z7158 u74 74),Z2244,Z2244⟩,Z3521⟩,⟨⟨(R u65 Z428 65),Z5301,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u127 Z1589 127),(R Z5761 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7666,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4422⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z5398 u112 112),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1760,(R Z6542 u28 28),Z1760,Z1760⟩,Z2855,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1053,Z5519,Z1053,Z1053⟩,⟨Z1966,(R Z6894 u74 74),Z1966,Z1966⟩,Z3071,(R (R (R Z4859 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5045,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1358,Z5669,Z1358,Z1358⟩,⟨Z2295,(R Z7297 u28 28),Z2295,Z2295⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z609,Z5328,Z609,Z609⟩,⟨Z1640,Z5780,Z1640,Z1640⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7741 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4508⟩,⟨⟨Z869,(R Z5436 u112 112),Z869,Z869⟩,⟨Z1819,(R Z6743 u74 74),Z1819,Z1819⟩,Z2908,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z1088,Z5547,Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6937,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3243 127),(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,(R Z5215 u112 112),Z291,Z291⟩,⟨(R u84 Z1425 84),(R Z5688 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,(R Z7359 u28 28),Z2401,Z2401⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z651,Z5355,Z651,Z651⟩,⟨(R u65 Z1698 65),(R Z5821 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7778,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4582⟩,⟨⟨Z910,Z5459,Z910,Z910⟩,⟨(R u116 Z1863 116),Z6812,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2945 57),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z5587,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z7038 u74 74),Z2083,Z2083⟩,(R u126 Z3301 126),(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5266,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,(R Z5722 u107 107),Z1487,Z1487⟩,⟨(R u57 Z2524 57),(R Z7526 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4256⟩,⟨⟨(R u71 Z733 71),Z5378,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1730,Z5855,Z1730,Z1730⟩,(R u126 Z2806 126),Z4688⟩,⟨⟨(R u84 Z1008 84),(R Z5478 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1923,Z6858,Z1923,Z1923⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z1212,Z5613,Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7077 u74 74),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3425,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5017,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,(R Z5656 u112 112),Z1282,Z1282⟩,⟨Z2250,Z7176,Z2250,Z2250⟩,Z3613⟩,⟨⟨Z459,Z5315,Z459,Z459⟩,⟨(R u127 Z1595 127),Z5765,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2611,(R Z7692 u28 28),Z2611,Z2611⟩,Z4454⟩,⟨⟨(R u1 Z817 1),Z5403,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z6602,Z1764,Z1764⟩,(R u127 Z2862 127),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1060,Z5524,Z1060,Z1060⟩,⟨Z1973,Z6918,Z1973,Z1973⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1378,(R Z5674 u107 107),Z1378,Z1378⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7303,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z628,Z5336,Z628,Z628⟩,⟨Z1651,(R Z5790 u107 107),Z1651,Z1651⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7745 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4548⟩,⟨⟨(R u84 Z891 84),(R Z5445 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,Z2914,(R (R (R Z4792 u12 12) u76 76) u112 112)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5556 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2041,Z6971,Z2041,Z2041⟩,(R u127 Z3247 127),(R (R (R Z4883 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5235,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1433,Z5693,Z1433,Z1433⟩,⟨(R u127 Z2443 127),Z7383,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4084⟩,⟨⟨Z657,Z5360,Z657,Z657⟩,⟨(R u65 Z1704 65),Z5833,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2749,Z7799,Z2749,Z2749⟩,(R Z4600 u107 107)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5465,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1899,Z6833,Z1899,Z1899⟩,(R u121 Z2949 121),(R (R Z4823 u12 12) u76 76)⟩,⟨⟨(R u71 Z1167 71),(R Z5591 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R Z7056 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3321,Z4935⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5273,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5736 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7570,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4286 u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5384 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5869,Z1744,Z1744⟩,(R u126 Z2813 126),Z4716⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5486,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1937,Z6865,Z1937,Z1937⟩,(R u57 Z3020 57),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z1223,(R Z5623 u107 107),Z1223,Z1223⟩,⟨Z2164,(R Z7089 u74 74),Z2164,Z2164⟩,Z3446,Z4979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4993 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1242 57),(R Z5634 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z7122 u74 74),Z2194,Z2194⟩,Z3500⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5283 u107 107),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),(R Z5753 u107 107),(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,⟨(R u121 Z2551 121),Z7637,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4306⟩,⟨⟨(R u71 Z751 71),(R Z5390 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z6110 u74 74),Z1752,Z1752⟩,Z2825,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u84 Z1017 84),Z5494,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1951,Z6874,Z1951,Z1951⟩,(R u57 Z3034 57),(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5036 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5661,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R Z7253 u28 28),Z2282,Z2282⟩,Z3825⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5320 u112 112),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1614,(R Z5771 u112 112),Z1614,Z1614⟩,⟨(R u116 Z2649 116),Z7713,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4476⟩,⟨⟨(R u65 Z849 65),Z5413,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6716,Z1803,Z1803⟩,(R u127 Z2869 127),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1073,Z5529,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6923,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z3117 116),(R (R (R (R Z4869 u12 12) u76 76) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5203,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1390,(R Z5680 u112 112),Z1390,Z1390⟩,⟨Z2336,Z7332,Z2336,Z2336⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z638,(R Z5345 u112 112),Z638,Z638⟩,⟨(R Z1656 u94 94),(R Z5803 u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7753 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R Z4564 u112 112)⟩,⟨⟨(R u84 Z902 84),Z5450,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1836,(R Z6783 u28 28),Z1836,Z1836⟩,(R u116 Z2922 116),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z5570 u112 112),Z1114,Z1114⟩,⟨Z2057,(R Z6995 u28 28),Z2057,Z2057⟩,(R u127 (R Z3259 u125 125) 127),(R (R Z4889 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5250,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1461,Z5700,Z1461,Z1461⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7449 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4108⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5369,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1717,(R Z5841 u112 112),Z1717,Z1717⟩,(R Z2766 u125 125),Z4644⟩,⟨⟨(R u84 Z997 84),Z5470,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1909,(R Z6843 u28 28),Z1909,Z1909⟩,(R u121 Z2956 121),(R (R (R Z4831 u12 12) u76 76) u112 112)⟩,⟨⟨(R u71 Z1175 71),Z5596,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z7063 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1270 121),Z5641,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u171 171),(R (R Z7134 u28 28) u74 74),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3506⟩,⟨⟨(R u1 Z392 1),(R Z5294 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u127 Z1583 127),(R Z5757 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7648 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4340⟩,⟨⟨Z787,Z5394,Z787,Z787⟩,⟨Z1757,Z6386,Z1757,Z1757⟩,Z2852,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5506,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1960,(R Z6890 u74 74),Z1960,Z1960⟩,(R u127 (R u121 Z3055 121) 127),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5666,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7293,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5324,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5776,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7735 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4492⟩,⟨⟨(R u65 Z856 65),Z5433,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R (R Z6738 u28 28) u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z5544 u112 112),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6928,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3204 126),(R (R (R Z4873 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z265,Z5211,Z265,Z265⟩,⟨Z1421,Z5684,Z1421,Z1421⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7355 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z647,Z5352,Z647,Z647⟩,⟨(R u65 Z1692 65),(R Z5814 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z7760 u28 28),Z2735,Z2735⟩,Z4574⟩,⟨⟨Z907,(R Z5455 u107 107),Z907,Z907⟩,⟨Z1859,Z6789,Z1859,Z1859⟩,(R u57 Z2939 57),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z5579,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2080 u72 72) u112 112),Z7011,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u127 (R u126 Z3291 126) 127),(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5254,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5710 u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z7470,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4228 u112 112)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5375 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1725,(R Z5848 u112 112),Z1725,Z1725⟩,(R Z2771 u125 125),(R Z4658 u112 112)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5475 u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1920,Z6850,Z1920,Z1920⟩,(R u121 Z2963 121),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R u8 Z1198 8),(R Z5610 u112 112),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2136,(R Z7073 u74 74),Z2136,Z2136⟩,Z3417,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5014 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),Z5653,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z7159 u74 74),Z2245,Z2245⟩,Z3522⟩,⟨⟨(R u65 Z430 65),Z5305,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1590,Z5762,Z1590,Z1590⟩,⟨Z2596,(R Z7689 u28 28),Z2596,Z2596⟩,Z4430⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5399 u112 112),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨Z1761,(R Z6546 u28 28),Z1761,Z1761⟩,(R u127 Z2856 127),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z1054,Z5521,Z1054,Z1054⟩,⟨Z1969,(R Z6897 u74 74),Z1969,Z1969⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5047,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1361,Z5670,Z1361,Z1361⟩,⟨Z2310,Z7300,Z2310,Z2310⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5330,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1642,Z5784,Z1642,Z1642⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7742 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4516⟩,⟨⟨Z882,Z5439,Z882,Z882⟩,⟨Z1820,(R Z6744 u74 74),Z1820,Z1820⟩,(R u116 Z2909 116),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5548,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6939,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3244 127),(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,Z5218,Z292,Z292⟩,⟨Z1427,(R Z5689 u112 112),Z1427,Z1427⟩,⟨Z2402,Z7364,Z2402,Z2402⟩,Z4062⟩,⟨⟨Z652,(R Z5356 u112 112),Z652,Z652⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7782,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4584⟩,⟨⟨Z915,Z5461,Z915,Z915⟩,⟨Z1866,Z6823,Z1866,Z1866⟩,(R u57 Z2946 57),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),Z5588,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z7041 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3303 126),Z4931⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5268 u107 107),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1490,(R Z5723 u107 107),Z1490,Z1490⟩,⟨(R u57 Z2525 57),(R Z7527 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4266⟩,⟨⟨(R u71 Z736 71),Z5379,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,Z5858,Z1739,Z1739⟩,(R u126 Z2807 126),Z4702⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5479 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1925,Z6859,Z1925,Z1925⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4840 u12 12) u76 76) u107 107)⟩,⟨⟨(R u84 Z1215 84),Z5614,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7078 u74 74),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3427,(R Z4972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5019,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1288,Z5657,Z1288,Z1288⟩,⟨Z2253,Z7182,Z2253,Z2253⟩,Z3753⟩,⟨⟨Z460,Z5316,Z460,Z460⟩,⟨(R u127 Z1597 127),Z5766,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2613,(R Z7693 u28 28),Z2613,Z2613⟩,Z4462⟩,⟨⟨(R u1 Z823 1),Z5404,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z6614,Z1768,Z1768⟩,Z2864,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z1064,(R Z5525 u112 112),Z1064,Z1064⟩,⟨(R Z1974 u110 110),Z6919,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u116 Z3102 116),(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5054,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1379,(R Z5675 u107 107),Z1379,Z1379⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7308,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z629,Z5338,Z629,Z629⟩,⟨Z1652,(R (R Z5796 u107 107) u112 112),Z1652,Z1652⟩,⟨(R u116 Z2706 116),(R Z7748 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4554 u107 107)⟩,⟨⟨(R u84 Z892 84),Z5446,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,Z6760,Z1827,Z1827⟩,(R u116 Z2916 116),(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z5557 u107 107),Z1103,Z1103⟩,⟨Z2042,(R Z6972 u28 28),Z2042,Z2042⟩,(R u127 Z3255 127),(R (R (R Z4884 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5237,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1435 84),Z5694,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7438,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,(R Z4094 u112 112)⟩,⟨⟨Z663,Z5361,Z663,Z663⟩,⟨Z1706,Z5835,Z1706,Z1706⟩,⟨Z2757,Z7808,Z2757,Z2757⟩,(R Z4608 u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z5466 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1900,Z6835,Z1900,Z1900⟩,(R u121 Z2951 121),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R u71 Z1169 71),Z5592,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z7057 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3323,Z4940⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5275,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5741,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7582,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4290⟩,⟨⟨(R u71 Z745 71),(R Z5385 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R Z5990 u28 28),Z1746,Z1746⟩,(R u126 Z2815 126),Z4722⟩,⟨⟨(R u84 Z1013 84),(R Z5488 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6869,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3021 57),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R u84 Z1226 84),(R Z5625 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2183 u110 110),(R Z7095 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3447,(R Z4984 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),(R Z5636 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R (R Z7130 u28 28) u74 74),Z2196,Z2196⟩,Z3501⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5285 u112 112),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1580,(R (R Z5754 u107 107) u112 112),Z1580,Z1580⟩,⟨Z2556,(R Z7645 u28 28),Z2556,Z2556⟩,Z4330⟩,⟨⟨Z758,Z5391,Z758,Z758⟩,⟨Z1753,(R Z6126 u74 74),Z1753,Z1753⟩,Z2826,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z1953,(R Z6884 u74 74),Z1953,Z1953⟩,(R u127 (R u121 Z3045 121) 127),(R (R (R Z4850 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5037 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1336 u94 94),(R Z5663 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7268,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3854⟩,⟨⟨(R Z540 u76 76),Z5321,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5772 u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z7714,Z2665,Z2665⟩,(R Z4478 u107 107)⟩,⟨⟨(R u65 Z851 65),Z5415,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z6725,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2874,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩,⟨⟨Z1074,Z5530,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6925,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3120,(R (R (R Z4870 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5204,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1391,Z5681,Z1391,Z1391⟩,⟨Z2339,Z7334,Z2339,Z2339⟩,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩,⟨⟨Z641,Z5347,Z641,Z641⟩,⟨(R Z1658 u94 94),(R Z5804 u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7754 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z4566⟩,⟨⟨(R u84 Z903 84),Z5451,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6786,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u116 Z2923 116),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z1118,Z5572,Z1118,Z1118⟩,⟨Z2059,(R Z6996 u28 28),Z2059,Z2059⟩,(R u127 (R Z3260 u125 125) 127),(R (R Z4891 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5251 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1464,Z5702,Z1464,Z1464⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7455,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4114⟩,⟨⟨Z680,Z5371,Z680,Z680⟩,⟨Z1720,(R Z5843 u112 112),Z1720,Z1720⟩,(R Z2767 u125 125),(R Z4650 u112 112)⟩,⟨⟨(R u84 Z998 84),Z5471,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1911,(R Z6844 u28 28),Z1911,Z1911⟩,(R u121 Z2957 121),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z1182,Z5598,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z7064 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355,Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5007,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1271 121),Z5645,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R Z7153 u74 74),Z2242,Z2242⟩,Z3517⟩,⟨⟨(R u1 Z398 1),(R Z5296 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1586 127),(R Z5758 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7656,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4342 u112 112)⟩,⟨⟨(R (R Z805 u72 72) u76 76),Z5395,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1758,Z6510,Z1758,Z1758⟩,(R u127 Z2853 127),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5509,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1962,(R (R Z6891 u28 28) u74 74),Z1962,Z1962⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5043,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,Z5667,Z1341,Z1341⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7295,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z545 u107 107),Z5325,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7736 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4498⟩,⟨⟨Z859,(R Z5434 u107 107),Z859,Z859⟩,⟨(R Z1817 u107 107),(R Z6741 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z1079,Z5545,Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6934,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R (R (R Z4874 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z267,Z5212,Z267,Z267⟩,⟨(R u84 Z1422 84),Z5685,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7356 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨Z649,Z5353,Z649,Z649⟩,⟨(R u65 Z1694 65),(R Z5817 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7763 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4576⟩,⟨⟨Z908,(R Z5457 u112 112),Z908,Z908⟩,⟨(R u116 Z1860 116),Z6800,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2940 57),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5582,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2081 u72 72) u112 112),Z7017,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,(R u127 (R u126 Z3292 126) 127),(R (R Z4898 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5255,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨(R u57 Z2518 57),Z7474,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4244⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5376,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1726,(R Z5850 u112 112),Z1726,Z1726⟩,(R u126 Z2800 126),(R Z4666 u112 112)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5476 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1921,Z6852,Z1921,Z1921⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u8 Z1202 8),Z5611,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2140,(R Z7075 u74 74),Z2140,Z2140⟩,Z3418,(R Z4959 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5015,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R Z5654 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,(R Z7163 u74 74),Z2247,Z2247⟩,Z3524⟩,⟨⟨(R u65 Z431 65),Z5308,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u127 Z1592 127),Z5763,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u116 Z2598 116),(R Z7690 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4440⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5400 u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1762,(R Z6550 u28 28),Z1762,Z1762⟩,(R u127 Z2859 127),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1056,Z5522,Z1056,Z1056⟩,⟨(R Z1971 u110 110),Z6901,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R Z4861 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5048,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5672 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2313,Z7301,Z2313,Z2313⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5333 u112 112),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1649,Z5786,Z1649,Z1649⟩,⟨(R u116 Z2703 116),(R Z7743 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4520 u107 107)⟩,⟨⟨(R Z885 u20 20),Z5443,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,(R Z6754 u28 28),Z1822,Z1822⟩,(R u116 Z2910 116),(R (R Z4787 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5549,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2024,Z6941,Z2024,Z2024⟩,(R u127 Z3245 127),(R (R Z4880 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5220,Z293,Z293⟩,⟨(R u84 Z1429 84),(R Z5690 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u63 63),Z7371,(R (R (R Z2427 u15 15) u39 39) u63 63),(R (R (R Z2427 u15 15) u39 39) u63 63)⟩,Z4074⟩,⟨⟨Z653,Z5357,Z653,Z653⟩,⟨(R u65 Z1701 65),Z5825,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2745 u61 61) u181 181),Z7787,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,(R Z4592 u107 107)⟩,⟨⟨Z917,Z5462,Z917,Z917⟩,⟨Z1871,(R Z6829 u28 28),Z1871,Z1871⟩,(R u57 Z2947 57),(R (R (R Z4817 u12 12) u76 76) u107 107)⟩,⟨⟨(R u71 Z1163 71),(R Z5589 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z7044 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3305 126),Z4932⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5270 u112 112),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5730,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7535,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4274⟩,⟨⟨(R u71 Z739 71),Z5380,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1740,Z5860,Z1740,Z1740⟩,(R u126 Z2809 126),Z4704⟩,⟨⟨(R u84 Z1010 84),(R Z5481 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,Z6863,Z1928,Z1928⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u84 Z1219 84),Z5615,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7081 u74 74),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3428,Z4973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5025 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5658,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,Z7242,Z2254,Z2254⟩,Z3756⟩,⟨⟨(R Z461 u12 12),Z5317,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 Z1598 127),(R Z5768 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2632,Z7699,Z2632,Z2632⟩,Z4470⟩,⟨⟨(R u65 Z843 65),Z5406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6638,Z1773,Z1773⟩,(R u127 Z2865 127),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z1067,Z5526,Z1067,Z1067⟩,⟨(R Z1975 u110 110),Z6920,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3103,(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5193,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1386,(R Z5676 u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7309,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z631,Z5340,Z631,Z631⟩,⟨(R Z1653 u94 94),(R (R Z5798 u107 107) u112 112),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7749 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4556 u107 107)⟩,⟨⟨Z897,(R Z5447 u112 112),Z897,Z897⟩,⟨Z1829,Z6764,Z1829,Z1829⟩,(R u116 Z2917 116),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z1105,Z5562,Z1105,Z1105⟩,⟨Z2044,Z6977,Z2044,Z2044⟩,(R u127 Z3256 127),(R (R (R Z4885 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z5247,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1438 84),Z5695,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2463,(R Z7446 u28 28),Z2463,Z2463⟩,Z4098⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5366 u112 112),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1712,(R Z5838 u112 112),Z1712,Z1712⟩,⟨Z2758,Z7823,Z2758,Z2758⟩,(R Z4610 u107 107)⟩,⟨⟨(R u84 Z948 84),Z5467,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1902,(R Z6840 u28 28),Z1902,Z1902⟩,(R u121 Z2952 121),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u71 Z1171 71),Z5593,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R (R Z7058 u28 28) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3325,Z4942⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5278 u107 107) u112 112),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R Z7591 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4294⟩,⟨⟨(R u71 Z746 71),(R Z5386 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,(R u126 Z2816 126),Z4724⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5490 u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6870,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3022 57),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R Z1232 u72 72),Z5628,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7107 u74 74),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3491,Z4986⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22241 ok22241)
