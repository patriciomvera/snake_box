import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s10046 : Store4 := (node (node (node (node (node (lf 286739) (lf 3178761) (lf 138003608223786) (lf 286739)) (node (lf 35738356162593) (lf 918820092736274460) (lf 35738356162593) (lf 35738356162593)) (node (lf 16174915785) (lf 918839883811356736) (lf 16174915785) (lf 16174915785)) (node (lf 61029942616135) (lf 1144026463994839116) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 900805692213133336) (lf 1130534361507938372) (lf 3288473609)) (node (lf 117111747322053) (lf 900822184887795756) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332287332425) (lf 1080969471739166784) (lf 53332287332425) (lf 53332287332425)) (node (lf 16108069068) (lf 119854821310554) (lf 16108069068) (lf 16108069068))) (node (node (lf 2147721228) (lf 112156897542168) (lf 6980042760) (lf 2147721228)) (node (lf 13490503876) (lf 864793390150582330) (lf 13490503876) (lf 13490503876)) (node (lf 1126020867820175514) (lf 981894677043822664) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 811091) (lf 8053932132) (lf 811091) (lf 811091))) (node (node (lf 90068884532267569981440010) (lf 139646433263640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 9371927876426256826426) (lf 7449731147) (lf 7449731147)) (node (lf 17114587355) (lf 109959216709704) (lf 17114587355) (lf 17114587355)) (node (lf 140754267504860) (lf 1130514566540247052) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 9740205138888510980100) (lf 3244303) (lf 138001997414448) (lf 9740205138888510980100)) (node (lf 17181450400) (lf 1008892085149630492) (lf 17181450400) (lf 17181450400)) (node (lf 16175079625) (lf 981890278594658368) (lf 16175079625) (lf 16175079625)) (node (lf 66528037642343) (lf 116555078467668) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1736860) (lf 8053424152) (lf 1130534361642156102) (lf 1736860)) (node (lf 1468229558850871302) (lf 109957874253868) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 48933972287513) (lf 918844282260521032) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826572574823) (lf 123152416669792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 4228112411) (lf 116554944118808) (lf 10737762336) (lf 4228112411)) (node (lf 58829979639883) (lf 8265042167208377647162) (lf 58829979639883) (lf 58829979639883)) (node (lf 14832853149) (lf 8855446071655795523656) (lf 14832853149) (lf 14832853149)) (node (lf 8121147495) (lf 8053932134) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228259887) (lf 139646433427480) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 102262635266106) (lf 1695947) (lf 1695947)) (node (lf 6510329944) (lf 8855392030659290234956) (lf 6510329944) (lf 6510329944)) (node (lf 69826908110910) (lf 137999447097376) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 10470162573) (lf 3277119) (lf 138004682096688) (lf 10470162573)) (node (lf 1859783) (lf 85769021325340) (lf 1859783) (lf 1859783)) (node (lf 6107603027) (lf 1008911877701107776) (lf 6107603027) (lf 6107603027)) (node (lf 62129454227529) (lf 1080980466318491732) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 85232590957989897410068490) (lf 105559827677208) (lf 1130534361910591562) (lf 85232590957989897410068490)) (node (lf 40136939708425) (lf 116556286296108) (lf 40136939708425) (lf 40136939708425)) (node (lf 66526963769369) (lf 8265096218100487585864) (lf 66526963769369) (lf 66526963769369)) (node (lf 17047617775) (lf 1080987063388258400) (lf 17047617775) (lf 17047617775))) (node (node (lf 53330676293661) (lf 119853613269016) (lf 891820484265033796) (lf 53330676293661)) (node (lf 119860593524939) (lf 8855337977568157040698) (lf 119860593524939) (lf 119860593524939)) (node (lf 14832738461) (lf 1080973869248708680) (lf 14832738461) (lf 14832738461)) (node (lf 8121139304) (lf 131949449314410) (lf 8121139304) (lf 8121139304))) (node (node (lf 7449600047) (lf 864776897207730204) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 1080966173204283450) (lf 14966972619) (lf 14966972619)) (node (lf 1859683) (lf 1008918473562914892) (lf 1859683) (lf 1859683)) (node (lf 140754603163886) (lf 1130534359092019232) (lf 140754603163886) (lf 140754603163886)))) (node (node (node (lf 1687696) (lf 3285391) (lf 138003608223806) (lf 1687696)) (node (lf 55531042054213) (lf 1080949679992913948) (lf 55531042054213) (lf 55531042054213)) (node (lf 5906276420) (lf 105560230641728) (lf 5906276420) (lf 5906276420)) (node (lf 60480320979018) (lf 1080980466855444564) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14631256219) (lf 1008916274136809496) (lf 107758045659144) (lf 14631256219)) (node (lf 57730333745221) (lf 8053882924) (lf 57730333745221) (lf 57730333745221)) (node (lf 51683154083866) (lf 8855392028460266979400) (lf 51683154083866) (lf 51683154083866)) (node (lf 62129789796400) (lf 7114375268) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 3422904355) (lf 6845923352) (lf 130849266532440) (lf 3422904355)) (node (lf 8707854107422429315212) (lf 918836586618650682) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15101321435) (lf 1080973869248725064) (lf 15101321435) (lf 15101321435)) (node (lf 2056411) (lf 16845045768) (lf 2056411) (lf 2056411))) (node (node (lf 2048187) (lf 900805694092541980) (lf 2048187) (lf 2048187)) (node (lf 13893214409) (lf 900825485301841984) (lf 13893214409) (lf 13893214409)) (node (lf 57181383442500) (lf 112157300408396) (lf 57181383442500) (lf 57181383442500)) (node (lf 17249067233) (lf 138001863180330) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 872488965) (lf 3178765) (lf 138004682096682) (lf 872488965)) (node (lf 4362584096) (lf 918820093944234012) (lf 4362584096) (lf 4362584096)) (node (lf 13758963857) (lf 918839883945574464) (lf 13758963857) (lf 13758963857)) (node (lf 62129454243941) (lf 1008922871475208276) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187981) (lf 85768618082328) (lf 1130514570432561222) (lf 1187981)) (node (lf 116561924391109) (lf 1144016568389681196) (lf 116561924391109) (lf 116561924391109)) (node (lf 66526963769429) (lf 8043699260418551283784) (lf 66526963769429) (lf 66526963769429)) (node (lf 1957999) (lf 1080983764853375066) (lf 1957999) (lf 1957999))) (node (node (lf 10537361549) (lf 112157031759896) (lf 87970325725196) (lf 10537361549)) (node (lf 1663051) (lf 7527172404258653405242) (lf 1663051) (lf 1663051)) (node (lf 15101305051) (lf 981894677983346760) (lf 15101305051) (lf 15101305051)) (node (lf 64877763379250) (lf 131949449314404) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 26941055131661) (lf 7114375192) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1008908577824047162) (lf 6375989319) (lf 6375989319)) (node (lf 17114587343) (lf 1144024264971468872) (lf 17114587343) (lf 17114587343)) (node (lf 69826975227967) (lf 1130525561656688652) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 221195) (lf 3260687) (lf 138002265882672) (lf 221195)) (node (lf 1663173) (lf 1008892085283848220) (lf 1663173) (lf 1663173)) (node (lf 16174882961) (lf 981890278728876096) (lf 16174882961) (lf 16174882961)) (node (lf 62129454243913) (lf 1080980466318475348) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1269787) (lf 102261292744728) (lf 138002265997386) (lf 1269787)) (node (lf 1646791) (lf 109958008471596) (lf 1646791) (lf 1646791)) (node (lf 66526426865689) (lf 8855355999663247949896) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438324327) (lf 1080987063388242016) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6375596059) (lf 116555078336536) (lf 10738139168) (lf 6375596059)) (node (lf 12175328519692063694858) (lf 900822186766958650) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15101305045) (lf 1008916275747618888) (lf 15101305045) (lf 15101305045)) (node (lf 8523800679) (lf 131949449314406) (lf 8523800679) (lf 8523800679))) (node (node (lf 7449485359) (lf 7379535384781250838556) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 102262635282490) (lf 1695943) (lf 1695943)) (node (lf 53332622901280) (lf 954875279242330188) (lf 53332622901280) (lf 53332622901280)) (node (lf 69826907979838) (lf 137999447212064) (lf 69826907979838) (lf 69826907979838)))) (node (node (node (lf 112160656195725) (lf 3227975) (lf 138001997414462) (lf 112160656195725)) (node (lf 1859787) (lf 1080949679992897564) (lf 1859787) (lf 1859787)) (node (lf 1744981) (lf 105559962189888) (lf 1744981) (lf 1744981)) (node (lf 66527500738633) (lf 116556286443604) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12483526811) (lf 105559961894936) (lf 138004682096728) (lf 12483526811)) (node (lf 57730333745223) (lf 123152013983788) (lf 57730333745223) (lf 57730333745223)) (node (lf 66526426767385) (lf 954873078876897352) (lf 66526426767385) (lf 66526426767385)) (node (lf 139654084813006) (lf 123153356210272) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 53330676293657) (lf 123152013983768) (lf 891820485338775620) (lf 53330676293657)) (node (lf 1679437) (lf 900822188109135930) (lf 1679437) (lf 1679437)) (node (lf 1826911) (lf 109959216660552) (lf 1826911) (lf 1826911)) (node (lf 8121139288) (lf 139646433427562) (lf 8121139288) (lf 8121139288))) (node (node (lf 62126769446957) (lf 864776898415689756) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 9372026955618059157562) (lf 16040714443) (lf 16040714443)) (node (lf 6913040483) (lf 1008918474770874444) (lf 6913040483) (lf 6913040483)) (node (lf 140754603163870) (lf 16844718122) (lf 140754603163870) (lf 140754603163870)))) (node (node (node (lf 1187857) (lf 3252619) (lf 138004682096702) (lf 1187857)) (node (lf 55531042086981) (lf 85769960865820) (lf 55531042086981) (lf 55531042086981)) (node (lf 14765695172) (lf 105561170165824) (lf 14765695172) (lf 14765695172)) (node (lf 60480320978986) (lf 1008926170010091610) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1286173) (lf 109957874253848) (lf 107759119400968) (lf 1286173)) (node (lf 48933166948361) (lf 139646433427500) (lf 48933166948361) (lf 48933166948361)) (node (lf 50033282596890) (lf 954873080219074632) (lf 50033282596890) (lf 50033282596890)) (node (lf 7584153648) (lf 131948912361572) (lf 7584153648) (lf 7584153648))) (node (node (lf 6644129827) (lf 7114358808) (lf 6644129827) (lf 6644129827)) (node (lf 1695823) (lf 8265096210403906191418) (lf 1695823) (lf 1695823)) (node (lf 140202833862875) (lf 109959216676936) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056379) (lf 137998104870924) (lf 2056379) (lf 2056379))) (node (node (lf 16778748058) (lf 900805694226759708) (lf 16778748058) (lf 16778748058)) (node (lf 16174932173) (lf 900825485436059712) (lf 16174932173) (lf 16174932173)) (node (lf 6980149346) (lf 112158239932492) (lf 6980149346) (lf 6980149346)) (node (lf 17249067201) (lf 138001997414442) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 4630585349) (lf 3162383) (lf 16844832816) (lf 4630585349)) (node (lf 4362469408) (lf 981870487385358364) (lf 4362469408) (lf 4362469408)) (node (lf 16175079629) (lf 918839885153534016) (lf 16175079629) (lf 16175079629)) (node (lf 66527500755045) (lf 1008922871609426004) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1319057) (lf 85768752300056) (lf 138001997561926) (lf 1319057)) (node (lf 1630279) (lf 105561169854508) (lf 1630279) (lf 1630279)) (node (lf 53332287332377) (lf 918844281857867848) (lf 53332287332377) (lf 53332287332377)) (node (lf 62129856929895) (lf 119854821326938) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 990879889489084556) (lf 112158239719448) (lf 87971265249306) (lf 990879889489084556)) (node (lf 50033081294923) (lf 7822320309438543102010) (lf 50033081294923) (lf 50033081294923)) (node (lf 14832853205) (lf 1008916274405441608) (lf 14832853205) (lf 14832853205)) (node (lf 2048226) (lf 1144046255204073572) (lf 2048226) (lf 2048226))) (node (node (lf 3221594154) (lf 131948912361496) (lf 3221594154) (lf 3221594154)) (node (lf 7449731143) (lf 1008908577958264890) (lf 7449731143) (lf 7449731143)) (node (lf 1144037465621479630) (lf 1080973869785677896) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 69826438225983) (lf 1130534357749841932) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 42334217805837) (lf 3195163) (lf 16845045808) (lf 42334217805837)) (node (lf 1859781) (lf 1008892086491807772) (lf 1859781) (lf 1859781)) (node (lf 1080987069697327304) (lf 1008911876358930496) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 66527500755017) (lf 116556286427220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 50031738724379) (lf 102261426962456) (lf 1130525565817438282) (lf 50031738724379)) (node (lf 48933166964805) (lf 109958276907052) (lf 48933166964805) (lf 48933166964805)) (node (lf 66526963769417) (lf 918844283200045128) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438324303) (lf 123153356193888) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 35736342732825) (lf 116556286296088) (lf 909815091565248544) (lf 35736342732825)) (node (lf 14698520779) (lf 900822186901176378) (lf 14698520779) (lf 14698520779)) (node (lf 15101304989) (lf 109958008701000) (lf 15101304989) (lf 15101304989)) (node (lf 66528440295513) (lf 1144046255204073574) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 4228243499) (lf 7379562406379015110684) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 1144016568390041658) (lf 1827023) (lf 1827023)) (node (lf 6510280736) (lf 981896877006602316) (lf 6510280736) (lf 6510280736)) (node (lf 69826371108926) (lf 1130512368859136032) (lf 69826371108926) (lf 69826371108926)))) (node (node (node (lf 81605370723245044590002182) (lf 3195211) (lf 138002265882686) (lf 81605370723245044590002182)) (node (lf 46734412161093) (lf 85769960849436) (lf 46734412161093) (lf 46734412161093)) (node (lf 48384216547396) (lf 105560230625344) (lf 48384216547396) (lf 48384216547396)) (node (lf 66528037642313) (lf 1144030862041202772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14631010459) (lf 105561169854488) (lf 1130534363252768862) (lf 14631010459)) (node (lf 48933166964745) (lf 123152148201516) (lf 48933166964745) (lf 48933166964745)) (node (lf 52232909840411) (lf 954873079011115080) (lf 52232909840411) (lf 52232909840411)) (node (lf 17047609550) (lf 1144037459110969440) (lf 17047609550) (lf 17047609550))) (node (node (lf 123708011454621) (lf 123152148201496) (lf 107759119564868) (lf 123708011454621)) (node (lf 5167988804) (lf 9371846811632964010042) (lf 5167988804) (lf 5167988804)) (node (lf 69825498701915) (lf 1144024264971419720) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121024600) (lf 1144046255204139120) (lf 8121024600) (lf 8121024600))) (node (node (lf 34638576050203) (lf 8043681221830785957916) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966972615) (lf 7527172407557188288576) (lf 14966972615) (lf 14966972615)) (node (lf 7181475939) (lf 112157031956556) (lf 7181475939) (lf 7181475939)) (node (lf 140204511707358) (lf 2056234) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1140957193) (lf 3187075) (lf 1130512371275055172) (lf 1140957193)) (node (lf 14295834821) (lf 1144000075715772444) (lf 14295834821) (lf 14295834821)) (node (lf 1827015) (lf 1144019866924924992) (lf 1827015) (lf 1827015)) (node (lf 58830449360938) (lf 119853613351002) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 18143888236557) (lf 109958008471576) (lf 108857557303304) (lf 18143888236557)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126021967399051466) (lf 981894676641169480) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 974947) (lf 8053899364) (lf 974947) (lf 974947))) (node (node (lf 58827831877675) (lf 131948912345112) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 954865383637680186) (lf 5302214727) (lf 5302214727)) (node (lf 17114603743) (lf 1144024264971436104) (lf 17114603743) (lf 17114603743)) (node (lf 2105595) (lf 137998105034764) (lf 2105595) (lf 2105595))) (node (node (lf 69823350956091) (lf 900805695434719260) (lf 69823350956091) (lf 69823350956091)) (node (lf 16174932169) (lf 8855337980866691924032) (lf 16174932169) (lf 16174932169)) (node (lf 6778798148) (lf 112158239965260) (lf 6778798148) (lf 6778798148)) (node (lf 17248952513) (lf 138002265882666) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 73735) (lf 3211535) (lf 138001863180336) (lf 73735)) (node (lf 2097345) (lf 981870487519576092) (lf 2097345) (lf 2097345)) (node (lf 16174915729) (lf 954868680964603968) (lf 16174915729) (lf 16174915729)) (node (lf 57731273498697) (lf 1008922872817385556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1745053) (lf 85769960259608) (lf 1130525565549002822) (lf 1745053)) (node (lf 1468216364308684806) (lf 918844280247222316) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 66526426865737) (lf 918844281992085576) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826572574827) (lf 123152148234336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214846491) (lf 1008922871206674456) (lf 7453205266386399789082) (lf 2214846491)) (node (lf 58829979623499) (lf 8043681238323460374586) (lf 58829979623499) (lf 58829979623499)) (node (lf 14832853197) (lf 1008916274539659336) (lf 14832853197) (lf 14832853197)) (node (lf 8523817079) (lf 139646433427556) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288719403) (lf 139646433280024) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 102261427306554) (lf 7449862223) (lf 7449862223)) (node (lf 53332690018337) (lf 9372026963314640552008) (lf 53332690018337) (lf 53332690018337)) (node (lf 69826908110942) (lf 16845586458) (lf 69826908110942) (lf 69826908110942)))) (node (node (node (lf 81000834017446539126980612) (lf 3195179) (lf 138003608223792) (lf 81000834017446539126980612)) (node (lf 1663175) (lf 85768752889884) (lf 1663175) (lf 1663175)) (node (lf 1080987069563076752) (lf 1008911876493148224) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 66528037642341) (lf 116555346919508) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 85232590957989897477251082) (lf 900825483422728216) (lf 138002266128458) (lf 85232590957989897477251082)) (node (lf 57729259987013) (lf 109959216431148) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332287234073) (lf 8043735289215570313288) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203907735759) (lf 123152416686176) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 53328528777241) (lf 119853479051288) (lf 107758045659178) (lf 53328528777241)) (node (lf 14698537163) (lf 900822187169611834) (lf 14698537163) (lf 14698537163)) (node (lf 14832804045) (lf 109958277136456) (lf 14832804045) (lf 14832804045)) (node (lf 66528373178456) (lf 139646433427558) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 7449468971) (lf 864776897073512476) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 1144016568390074426) (lf 1958095) (lf 1958095)) (node (lf 15101321377) (lf 1008918473428697164) (lf 15101321377) (lf 15101321377)) (node (lf 1153061709118554334) (lf 1130514567882424352) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1695889) (lf 3277151) (lf 16845045822) (lf 1695889)) (node (lf 55530505183301) (lf 85769021341724) (lf 55530505183301) (lf 55530505183301)) (node (lf 5906276434) (lf 105561170149440) (lf 5906276434) (lf 5906276434)) (node (lf 61030076604459) (lf 116556286476372) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 119859250954395) (lf 954873077803057176) (lf 891820483057057800) (lf 119859250954395)) (node (lf 57729259986953) (lf 6845923372) (lf 57729259986953) (lf 57729259986953)) (node (lf 50033349713947) (lf 954873079279550536) (lf 50033349713947) (lf 50033349713947)) (node (lf 7584202856) (lf 1144037459111116896) (lf 7584202856) (lf 7584202856))) (node (node (lf 123158188531868) (lf 123153356161048) (lf 108858631192646) (lf 123158188531868)) (node (lf 13758980237) (lf 918836585679126586) (lf 13758980237) (lf 13758980237)) (node (lf 12913288357382577569822) (lf 109958277152840) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 2089211) (lf 2056200) (lf 2089211) (lf 2089211))) (node (node (lf 32439015923739) (lf 8265042150715703230492) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040845519) (lf 8265042170506912530496) (lf 16040845519) (lf 16040845519)) (node (lf 7181492323) (lf 112158239916108) (lf 7181492323) (lf 7181492323)) (node (lf 17249067249) (lf 16844832810) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2214731785) (lf 3219847) (lf 138001863475268) (lf 2214731785)) (node (lf 14295867589) (lf 864793387331960876) (lf 14295867589) (lf 14295867589)) (node (lf 1818822) (lf 105561170198592) (lf 1818822) (lf 1818822)) (node (lf 16175177933) (lf 1080983764853358682) (lf 16175177933) (lf 16175177933))) (node (node (lf 2147721242) (lf 109959216431128) (lf 108858631045128) (lf 2147721242)) (node (lf 57730333745161) (lf 8043645209526441345082) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126021967399051418) (lf 981894676775387208) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 974931) (lf 139646433280100) (lf 974931) (lf 974931))) (node (node (lf 90067113590792198824411146) (lf 8053882904) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 981886980462428218) (lf 6375989323) (lf 6375989323)) (node (lf 14967070927) (lf 1080973869248757832) (lf 14967070927) (lf 14967070927)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413))) (node (node (lf 96114251527134608856825886) (lf 918820092602056732) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101173961) (lf 900825486644019264) (lf 15101173961) (lf 15101173961)) (node (lf 65428391796839) (lf 1080976068808933452) (lf 65428391796839) (lf 65428391796839)) (node (lf 17248821441) (lf 16845045802) (lf 17248821441) (lf 17248821441))))))
set_option maxRecDepth 524288 in
private def p10046 : Prog := (q (q (ReplayFast.packedGroup 6 0x7e40f0400582820592001c3d7000300e40008021003e0014001800700b2011c2074007800200841f9400381de000400d80188003000400281d903ae07740ed80030016038c003800900ea0b7c17081ad086a05bc04483f101020afa004c0010016038c1f3841b0832023c07280088017000406d805a8007000400180e70805001e237841080070004001847301be0074200400380fe0092000c049000a002c003800f00d20054103821f041a083c10a83ef07ea000c000841b0826023c06584148023008c0094001808a01a4007800b03b2076c03a82df006200bc000803b00be018c1ef80110096065c09b803c80070fd41f7800f0016001c0248069002a081c10f8215040a0874101800503b2018420d80cb082a11ac074800307b901861fa83ef001e002c003804900d20054104821b0426081c10f820f041a00140ec81d703b601d416f82e1006200bc000803b00be018c00881ab015100461f28023002101260058007080a01241f7841100e200541058219042e0184204840508220124002811d02ae103a030c40500920fcc03080b508190186005800700ce01ba023c40500961042007c04900da11d4007404581da03bc022804700c2012c01e406181d6104a025c1d903ae076c03a81e505c1011e07780eb0851011607583fa807b07640ed8427080210d4047807508f210b2007c04900961062004c1d901b6075c0b280050056077c23880d108d6022c0b780ff008a107401e8425017609d2002c009000a003c00f8060801f003c0048005023a104a007c009001e0014005800700b6106c0728405082e018403580b5008e01be00a82090436084c053406d808e0faa030c47507d500160048005003e008402cc1d903ae0fa2007c0ed0011001600481d903ae076c037807500b2030c04780f101a20594002800f08120f7c06e80f500c6119c0d682a2801f001402c806f00ea039407981d9001203c404581d702ca034401581df03b6108406b847b016205bc07f83f1008a0182002c1d900120164078808b01a2034c047806f00da01240058007002a0814104821d0436080c10980a5083a001420483df00c6003a052c00707c2029a02cc00900b2029409b800900de016405281d903ae036c0b2807503b6038406280c905ae037407b40f583b2075c0ee81db081205bc1f6808901020b0206ec1d7020a06ca052c0a501ba0a7c238405980de01b402480090016001c00a8207043e083c09a80f500b204de08e842281eb04d400480f500b603de08e842881eb03d407b8428826b01bc036800b0092001c00a82090436084c103821f041e04d402c80a7016a10aa02cc07500da002c02c413580de01b40058049000e0054104821b0426002400381d701da029c05a81b5086501fe061847301ca03cc201406f80120074037807f01cf0394100407f80de01c402480090016001c00a82090436084c03f811d07f501fe00383ff014d01be004801d0805009606e83fc803b075c07b81b480130fbc004802500fe106400e800b009201ba00ec01d08f901be21a806f03b2023c21380e5000e0054102821d0406103c23580e900060f8a03fc0090801009600480250042103a012c009085a10641f78009086a03840058007009201c400a8207043e083c135840080130fbc012800900fe04d400483ef004a01fc20d806f01c6012c005800703b20054102821d0406101409b83da8007018c001407f8096002c03a807f003611b203fc06d03b2023c071800703ae076c00a820b043208440c081e500fe022c07480e701a2006417982a3020601cc20382d5016210220c0c0e300da001c00a8205043a080c20881d908f604de03180e9000704dc0014135803a0f6a073c0e9090100261fb802507de038c025800b000e04d40f180e7002a022c00483f8826b007417740038006003a012c1350302009420a418187de04d421883fd082a01d40f280eb0846075c0ed842f03020bb2079c0f303ae12040d943ef81de016a1f0c0b70162107a14fc0ef004b006420583fd03ba076c012802307de02241f08063053d12060ec80d1020f041c00c447d88d60f8a1edc41907ba04d423e42ef88020f6c09a846b07f900f61f68471007a0f7a135c07500b3075c0ed819700b1080623980e10805078e23981350801055e0f28156826f034c068405980b20bba065c1970195039e03680e68013081410e8201000e0014058800880c300f4135405980c2078c09b805880b7075c0da405980b601640e1447f80ee070a238c47108520374218447d88d6105214fc08100ea0a7a034c06700d20fda23dc46b07c911e60cb82de80cf01b4033840481cf01c420140e381ce038a1bac39d018e0dd223bc1110256045a02ac05501110f9e20a80e1083500e601c83e688eb07640eb816e88e70ff404783fa87bf076404780d101ae0f7a1ffc0b507fd11ae074846a88e30384072842288d70764235446f81c20394205808f08110fa60b783e888db03a400c446b81ae0342234c175033100e60ed81d90071038e07180df08cf10a4047843088cb072c0f44463838e0742050c0a1029f053c08d4461809e05aa0f8c02d007d07ae0e381ea8273044409c410f80a2020a086c1d703e1005e0868017021d01ee0ed807a82df05bc22fc0ed02c911760a881e088b7031c09d41bb80e606ea032c07300c9) (q (ReplayFast.packedGroup 6 0x3bc09081d480930114037804900e60d940948141037901ce00d80c9065a053c1a580d50186049c13e8121016d012617a82ff0152012417b406f81de006a022c3330036011417c808b068a04dc0d34045808a0d1409b816d00a608ea022c35100f201bc0d180730551010e16580430089022e0ad808a80870b4c05c8043058502e6162809b0171012604d8049017902e6166816b059d01160228077803605840454045857a0b4c06582a103760b4200dc0bf003601dc199401f81a60cd200dc01f008a045406f819d0242006c19e81770685006e0ba801a811302e415583570346040a00dc1f7055209e4016813902a60d3400d81a301120d3a0cec045003e05fe0cf81f703ae117209bc137068905de069833e82eb075c0fb819f08ba05d417f827d016e0d2a0bac17501a60bea0bac1d7033e07dc22e80d304f602dc1a34115808a007c165804305a5037e0228105003d010e082804301a60b32065c2cb031e0b4200fc0bf003d032609080f4803f007c19c83330676063c0538336803f01e4064801f014e0d8200fc0c9003e0bf407a812b045d007e00f81d5004a050200fc0c9019603d400f81208197068c03980a7055903261a88079036e0d4c0d180df03a902a617e818f05fd0116022832d064a0c9c0c280a706510116022833d065e0d0c0f183410196061419f40458192045402280778676031419a4045822202a4022836106b605d4063819d08d2116c03b817f0385011602281a8822b0324199835302220d3c063845b069a07240bb847f01ed037e09b801f0689032616582d3058e0b1404d82cf018e037c0648468808b05d4063811101360454065845b008a073423f40a98136032c05483608193068c0d240a9819202a20d2c01f0085053e19d81e506a501be0ad806e813f027c0a74183834a06da0b5c185019504ce1e783d503060f1a097c133025d03be0ad80ee8067014c0df816a802700cc00941ab844209b40298276824b00cc0e540e181c204920d4c18506ad03c60b0814501e2023c00541a7836605a20cdc15302d104ce09983cb03560f42099c1a703520f22097c3cf07aa06941e9412d83d6017c0b380828253066c19c809706d103a6055811e817f07ec043400f8066003a03cc07901d202fc0c9818d077502fe07483c301d207ba03fc1cf03f101e603c807f017e0d92090c121025e04a4099812d048d05560f481c702a907f609581310705038e07183bc82c701440f8403f809a00fa0a6c02d088d001e0a6800682070174081402f82c600ba0fcc3850262092a0e7c123039d019602e806483db0a2c112805304e1079e1d3838902460ef20e5c1450025049e0b081f4821b07dc08640af816202ba01ec149007a0062021c0430592049c16d4043824604b4162400580860012097c12f046e04c4198412f8256048c11c412583ce07b40e582eb00fa0c6a090c125024204bc1c3415583da11941d28155076507d60a4800a827b01f409e41f38042046a0f7c1870795079604d80990659078e04d8099064507860c180a683a3071c03041cf825609520e0c1fd010d06e60a9816a809704c4025401d834600720cdc09b01320caa081c175033503e607c810280db061c036412f825e0cea039c073037106460638190837f054c00a411d818e04720dec1d3037e0452092c125024104a60918127025608e2092c12502520d2a090c257047e048412641b582ee06940cd41b382a6022a0d7c12f009501060068040810b01cc04241ad825a02da0ccc145023505e604b8178832f026c08a41958392074a042c051010906460bb81ab0331034e0c280d28317023c08f4181834611a20b7c1d703890596027816c82bf04b4098823a82af071c0334103820600620a1c1c7024e074a08ec11d033905060918127069101060288040827f069c0d5835881cb03941af413d8352119209dc07d010504de090812306a503160c280ba816b025c06240b1816202d203fc18500fd04d60c1806c823b070409d40f782ee067207ac18f03a903ce0b0801a81e3058408f401382c2004a077c1f9002903b60c7818905cd03ae04d807081d306440c581950779039e072835d034a0d8a072c1a9034e0d5a071c39301360dea05fc1830322063c1ad407986a601e41a640bd8246073a05dc1c903a1001e0eb8006817307dc00d40b780a205b2059c0b3017210da05ac0b508a202fc22940b5817602f2058c0b1016e02d422a40ad887e02b421d40af887a10e40578440817b02f422b40e1838e079a06fc111022900be0fb802e8127024c0e240dd809a020a06dc15d0115035e006804081a707240e740cb82ea05e2064c1bd03a103160c3817302f102a604d8178814f05d40bd40a58246016a048c1250101022e0fd8014811305dc02e819a8103044408b407f8326063c1ac4079831206340c2835080e305d40be406f83f2006a036c17302f501ae0a5811a80d3048c0e940678256074a02ac1ff00a9018e091805e80c304c40e9405f838e074a02dc11700b306fc0e9404b80a605b2024c1bd02f1011e0b08014808b05d40ce403d82be002a01cc14302b2002a018c091038900be0d7801a804b07e4011c15d0029008604681c4803f07e40ae801a803b075c0fa401b83ae07ba00ac1d703e5004e0ec813e801f07640a0400b83b204f2004c1db00f1000600083d8800f) (ReplayFast.packedGroup 6 0x10c06b400b80fa0552001c01b0016000c0cc806b0236077c018845f023d002e011800b03ae008401880388037008c029800b0035014e01181d7001607140188171023e05740bd805a803702ec231801a807300e40608012809b014c026828c80af0f041bb83bd078e06441d04035806a01ea021c235008609ca02ac1e1063d00be08c802e80970ba402e82b8805f0e5c01782dc808b0114025838c80a30ba41e18317078e04f41de404f808a01b403883c88097025404c8376808b025c04c836a803f007c0994043809e0134188403f814e04d41e4403d87a2029c1e1401f803e06240c783be802f021c0ee803d002d00ae04e802a807b0084015403787420eb4048838c80670aec14e803701ae0e0200cc019007900ae05580c0802f005c02a80170002070400b8027004202fc01881b1024201e4019802a802f005c0ff8086802f00a404f81c1002d00060138121000100ce05780b1016600e200cc0cf003100ae22c802b01ce00ca01cc0b1015900de13483b7009e0a72019c13f06cd00be02e82b0805703941b140238016075200fc3c5030a0f3200dc3950256099a008c02f0055003601c808f0035002e008800d003a002a008c00d002200560358003811a000c0e240118022002c084800c8023004400a818d06aa0ccc02f812b0475005600883bf069a050c1c440118326061419a800b001a0d5c08280eb064d00360088027002a010c005800d002a06141c2802306e201fc02c8196802b004401380150096065400a80a5071100560c2800b001a008c00a807f00660e3c00f83788067061400581f70066092c0758242802b002c0068185004600fc183831901d60c0a008c00b001a00fc00a803700220e9c0c6801307520a24186802f014203c4129805706de00d41cd80d1009a01ec063814d05c500460068015008a0a3c0c6801300160a440308037007e00bc05080f101a2015c111827f050a04c40298010808b018c09881cd001a005401f8061035a004c0288037001600bc05080f100ae09640228241049e00d406880c700f6043c07b844700ea08aa031c00d002a00fc03081ad0026014401b800b005e028402b80f101a211340ca83750771018600a803f00160034189818d00260c541378037005e0284078805704620c0418480d10262013c0084037806e0054021c3a70392094c0fe81d2806f00dc0e4801500d2010a022c06104b5010e0308248806f005401f8313051e079c05b4023805e041a00ac03f030a00541d7830f0516095402b804d056a002401182e4802b00fc02b8029001a064c0098185001600bc05080f101a2005411281ed05020a1c14b8131002100560c281930026028400580f1006e02dc098824304c6005412840378326004c0c2800b007e08cc1388131009e00bc0508303063203c418580d10023031c226400d808a009c0218063006e06341a2803f061a011402b828904a60134050836f05660034008844280c700dc0e4804300c6018413040638012018c021805f026208ac03e812c80c70114021803f004e08c4098816504dd012e0fe804a808b010c022805b83fa094c025c123049101160ca803780860e9c01b804300be0efa021c009030a00fc02182e5061e0ed412a807d00be01fc06e80270515010e0c2803f0086099c025831c80870614021805f026208b403e808302ce07aa021c185007e0744119403f8382002a007c145001d00ee07e802b82160062011c05d0891002e0058079004606140c7802b00760e42015c185031e0994095805a804701e4005818f030a0ec4132802302620e440138299009e06e40744023822600a40058185031e0ec4091802301020e8a011c1d90126066c0fa400b8016008c03c803b04ba0eec0e480670715008e0058079004600ac01dc14b013a046a015c18901b60efc12c81570711008e0c482590016008c189804d004a0efc01f802b027601ec07640238312002c03c828f04b2008c1ce8477004e0e22011c0ab0037056408f400b8046006c005825d004e0e2c0318477078a01241cf400b80360624013838900fe045c0888169073a054c0ec81490126002a01bc13104b1006e00d829303120a3a00dc01b00470eac0c483a68037006c1dd81c903a604c412e401b83120adc00d80850625006e0c480bf077e074412c4013817e004a00ac0c703020432009c013047e004c11d80c50479004e0048023002a0bfc026803b0026049416981f10685005600d81f7006e008c01280c5002a0d1c0a9813108c100de011803b004a015c00982f9009a0494165803b067a00dc0168444804700940098027008a015c0d5844a803702fc0378023004a006c0b7807902e205ea00dc043003501be11782fd05f20bfc01282f7026203d2022c27d044204c413b404386a6057c1a24023804e004a00fc09b023100760fb802280270024009401b868a02dc13c4013803600740a380730025007600d801d06660cec0778121003d007603b801d03ee010c00d807300de022c0b080f303460114044810306c1022609080d30111022e17c834504f204dc05b4073803601260b0818b024d011615782a7055a0aac04d816a803b006c022804900e605840a3800b003a0d82039c01b02c201cc00d8049028e0114005835f003b030c00e846880e701bc09080f50089012603b80450036012419c833b031e))) (q (ReplayFast.packedGroup 4 0x5600b800300460054009c03d007e004a00ac00701fe01e2007c003000e00440bf81d7001e012401281c502e200dc0bd80f900f1004e17482b900ca0f02008c029001f027c003400d85d60ba409a82f0800f0024003800f004e000c00b800d002200ac08580e90032117a008c1090055003602080a3005a0034090802f089d001e0078003004e012c01d800f000e000c01381d700420104090844f0026010a003c00f000e00740d0400f8052003c0ed8011028a07ca008c035001f00a400881d9001d00460148011002a0274035845f01d1005600880170006015c00a801b007200cc026804702e601140c38054808f0bac14d81f1074901161b0832d03220d0a020c045029d00b602080568057014c0284011805607dc02380108027013c0094011805600b40088012805b075c0e28171002e00940018039005a016402a8187035e0eca02cc31b016a0c1202ac17906e60a0c16c816306d900ae001804b0056000c09281d7038a05c4016801300f205e41bf837b03060df2025c04b00a70104071813507a20dfc075839880970f041e183bd008606d2016c37707820ba414a83a1008600b408e404380960f02007c093001d00de01b825e808305f40388173079100e611a8229048a089c020825680470c8418b80550635006e1528273060a) (q (ReplayFast.packedGroup 1 0x24c018811f01b203ec002400b820a001a001c011001e001c0018017002a002c06681f502a604bc011801301c2007a005c12f0046004c00f800b0019) (ReplayFast.packedGroup 0 0x48007002205440078003033e002c08080010042))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10046 : (runProg 5 (evenMask 217) (s10046,get4 s10046 0) p10046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h90 h91 h94 h95 h104 h107 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u91 (R u90 (R u84 Z1422 84) 90) 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u124 := (R (R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122) u123 123)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u81 := (R u91 (R u84 (R u83 Z945 83) 84) 91)
  have u87 := (R u91 (R u84 (R u83 Z948 83) 84) 91)
  have u115 := (R u91 (R u84 (R u83 Z952 83) 84) 91)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u88 := (R u84 (R u83 (R u82 Z997 82) 83) 84)
  have u68 := (R u84 (R u83 (R u82 Z999 82) 83) 84)
  have u85 := (R (R (R (R (R Z1072 u69 69) u81 81) u86 86) u87 87) u117 117)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u105 := (R u121 (R u107 (R u97 Z2123 97) 107) 121)
  have good : Claims4 f s10046 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R Z6484 u85 85),(R u1 Z15 1)⟩,⟨Z1614,(R Z5007 u115 115),Z1614,Z1614⟩,⟨(R u104 Z2068 104),(R Z5602 u114 114),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2619,(R Z5752 u124 124),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),(R Z4739 u76 76),Z6628,(R u7 Z340 7)⟩,⟨Z1749,(R Z5223 u86 86),Z1749,Z1749⟩,⟨Z2253,(R Z5650 u124 124),Z2253,Z2253⟩,⟨(R (R (R Z2821 u86 86) u114 114) u117 117),(R (R Z5826 u114 114) u124 124),(R (R (R Z2821 u86 86) u114 114) u117 117),(R (R (R Z2821 u86 86) u114 114) u117 117)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R Z4853 u76 76) u114 114),(R (R (R Z6879 u68 68) u108 108) u116 116),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5517 u117 117),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2346 u105 105),(R Z5683 u117 117),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R u57 Z2945 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z1049,(R (R Z4893 u76 76) u114 114),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5565,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u107 Z2439 107),(R (R Z5703 u117 117) u124 124),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6080,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3385,(R Z6508 u88 88),(R Z164 u20 20)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u95 95),(R Z5036 u114 114),(R (R (R Z1656 u88 88) u94 94) u95 95),(R (R (R Z1656 u88 88) u94 94) u95 95)⟩,⟨(R u104 Z2073 104),(R Z5626 u114 114),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2671,(R (R Z5774 u114 114) u115 115),Z2671,Z2671⟩⟩,⟨⟨(R (R u74 (R (R Z488 u66 66) u73 73) 74) u76 76),(R (R (R Z4782 u76 76) u86 86) u124 124),Z6652,(R (R u74 (R (R Z488 u66 66) u73 73) 74) u76 76)⟩,⟨(R (R Z1791 u33 33) u43 43),(R (R Z5252 u86 86) u114 114),(R (R Z1791 u33 33) u43 43),(R (R Z1791 u33 33) u43 43)⟩,⟨Z2257,(R Z5659 u117 117),Z2257,Z2257⟩,⟨Z2830,(R (R Z5839 u114 114) u117 117),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4862 u76 76) u114 114),(R (R (R Z7424 u28 28) u85 85) u92 92),(R u7 Z719 7)⟩,⟨Z1885,Z5525,Z1885,Z1885⟩,⟨(R u126 Z2384 126),Z5690,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u57 Z3020 57),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z1137 7),(R (R Z4903 u76 76) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5575 u114 114) u124 124),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z5714,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6308 u88 88),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3610,(R Z6532 u88 88),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u97 (R u65 Z1701 65) 97),(R (R Z5043 u114 114) u117 117),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨(R u57 Z2089 57),(R Z5636 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2678,(R Z5780 u115 115),Z2678,Z2678⟩⟩,⟨⟨Z625,(R (R Z4832 u76 76) u114 114),Z6672,Z625⟩,⟨Z1822,(R (R Z5275 u86 86) u124 124),Z1822,Z1822⟩,⟨Z2261,Z5665,Z2261,Z2261⟩,⟨(R (R (R Z2873 u87 87) u115 115) u117 117),(R Z5844 u115 115),(R (R (R Z2873 u87 87) u115 115) u117 117),(R (R (R Z2873 u87 87) u115 115) u117 117)⟩⟩,⟨⟨Z774,(R (R Z4878 u76 76) u115 115),(R Z7799 u108 108),Z774⟩,⟨(R (R Z1921 u69 69) u117 117),Z5529,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 Z2394 126),(R Z5695 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5869 u117 117) u124 124),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z1149 7),(R Z4986 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5584 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2507,(R Z5733 u115 115),Z2507,Z2507⟩,⟨(R (R Z3259 u95 95) u123 123),Z6348,(R (R Z3259 u95 95) u123 123),(R (R Z3259 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),Z3823,(R Z6592 u95 95),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨Z1726,(R Z5048 u115 115),Z1726,Z1726⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R Z5643 u115 115) u117 117),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5786 u124 124),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z4842 u76 76),(R (R Z6859 u68 68) u108 108),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z1832,(R (R (R Z5301 u86 86) u114 114) u124 124),Z1832,Z1832⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5669,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z5853 u114 114) u115 115) u117 117),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4889 u76 76) u114 114) u115 115),(R (R Z7851 u108 108) u116 116),(R u1 Z828 1)⟩,⟨Z1975,(R Z5540 u124 124),Z1975,Z1975⟩,⟨(R u107 Z2428 107),(R Z5699 u115 115),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6016 u68 68) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u95 95),(R Z4996 u114 114),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u95 95),(R (R (R (R Z1495 u85 85) u89 89) u94 94) u95 95)⟩,⟨(R u104 Z2057 104),(R Z5592 u114 114),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5743 u115 115) u117 117),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R u126 Z3293 126),(R Z6464 u85 85),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3372,(R Z6492 u85 85),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5010 u124 124),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2069 104),(R Z5603 u115 115),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2667,(R Z5768 u114 114),Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4745 u76 76) u114 114),Z6632,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z5234 u86 86),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,⟨Z2254,Z5655,Z2254,Z2254⟩,⟨Z2825,(R Z5829 u115 115),Z2825,Z2825⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4854 u76 76) u115 115),(R (R Z6936 u28 28) u92 92),(R u74 Z683 74)⟩,⟨Z1871,Z5521,Z1871,Z1871⟩,⟨(R u126 Z2377 126),(R Z5685 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5860 u114 114) u124 124),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z1079,(R (R (R Z4894 u76 76) u115 115) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5566 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u107 Z2444 107),(R Z5704 u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3229,Z6092,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3386,(R Z6512 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u97 (R u65 Z1692 65) 97),(R Z5037 u115 115),(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨(R u104 Z2075 104),(R Z5627 u115 115),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2672,(R Z5776 u114 114),Z2672,Z2672⟩⟩,⟨⟨Z599,(R (R Z4820 u76 76) u114 114),(R Z6660 u108 108),Z599⟩,⟨(R u107 (R u97 Z1793 97) 107),(R (R Z5253 u86 86) u115 115),(R u107 (R u97 Z1793 97) 107),(R u107 (R u97 Z1793 97) 107)⟩,⟨Z2258,Z5660,Z2258,Z2258⟩,⟨Z2836,(R Z5840 u114 114),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4863 u76 76) u115 115),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u7 Z720 7)⟩,⟨(R Z1897 u33 33),(R Z5526 u114 114),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u126 Z2386 126),(R Z5691 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u57 Z3029 57),(R (R Z5866 u115 115) u124 124),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z1139 7),Z4967,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5579 u115 115) u124 124),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5715 u124 124),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6316 u95 95),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),Z3645,(R Z6576 u95 95),(R (R Z297 u69 69) u86 86)⟩,⟨(R u97 (R u65 Z1704 65) 97),(R Z5044 u114 114),(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨Z2136,(R (R Z5638 u114 114) u115 115),Z2136,Z2136⟩,⟨Z2680,(R (R Z5781 u115 115) u124 124),Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z4833 u76 76) u115 115),(R Z6700 u108 108),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z1826,(R (R Z5292 u86 86) u114 114),Z1826,Z1826⟩,⟨Z2262,(R Z5666 u114 114),Z2262,Z2262⟩,⟨(R (R Z2875 u87 87) u117 117),(R (R Z5845 u115 115) u124 124),(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩⟩,⟨⟨Z777,(R (R Z4883 u76 76) u114 114),(R Z7801 u116 116),Z777⟩,⟨Z1924,(R Z5530 u124 124),Z1924,Z1924⟩,⟨Z2401,(R (R Z5696 u114 114) u124 124),Z2401,Z2401⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5871 u117 117) u124 124),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z1197,(R Z4989 u124 124),Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z5585,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2509 57),(R Z5736 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z3260 u95 95) u123 123),(R (R Z6452 u85 85) u88 88),(R (R Z3260 u95 95) u123 123),(R (R Z3260 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z334,Z3854,(R Z6600 u95 95),Z334⟩,⟨Z1729,(R (R Z5049 u115 115) u124 124),Z1729,Z1729⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R Z5645 u115 115) u124 124),(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5817 u114 114),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z652,(R (R Z4843 u76 76) u114 114),(R (R Z6861 u68 68) u116 116),Z652⟩,⟨Z1833,(R (R Z5312 u86 86) u124 124),Z1833,Z1833⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5670 u124 124),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z5854 u114 114) u115 115),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1977,Z5544,Z1977,Z1977⟩,⟨Z2430,(R (R Z5700 u115 115) u124 124),Z2430,Z2430⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6056 u85 85),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z1498 u85 85) u89 89) u94 94),(R Z4997 u115 115),(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R u104 Z2059 104),(R Z5593 u115 115),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R Z5745 u115 115) u124 124),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,⟨(R u126 Z3294 126),(R Z6468 u85 85),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3382,(R (R Z6500 u88 88) u95 95),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5030 u114 114),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u104 Z2070 104),(R Z5606 u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2668,(R Z5769 u115 115),Z2668,Z2668⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4746 u76 76) u115 115),(R Z6640 u108 108),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1765,(R (R Z5245 u86 86) u124 124),Z1765,Z1765⟩,⟨Z2255,(R Z5657 u114 114),Z2255,Z2255⟩,⟨Z2826,(R (R Z5830 u115 115) u124 124),Z2826,Z2826⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4857 u76 76) u124 124),(R (R Z7297 u28 28) u92 92),(R Z702 u94 94)⟩,⟨Z1873,Z5522,Z1873,Z1873⟩,⟨(R u126 Z2380 126),(R Z5687 u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R (R u121 (R (R Z2964 u89 89) u105 105) 121) u122 122) u123 123),(R Z5861 u114 114),(R (R (R u121 (R (R Z2964 u89 89) u105 105) 121) u122 122) u123 123),(R (R (R u121 (R (R Z2964 u89 89) u105 105) 121) u122 122) u123 123)⟩⟩,⟨⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R Z4895 u76 76) u115 115),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z5567 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2451 u79 79),(R Z5705 u124 124),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3231,Z6100,Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z267,Z3443,(R (R Z6520 u88 88) u108 108),Z267⟩,⟨(R u97 (R u65 Z1695 65) 97),(R Z5040 u124 124),(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R u104 Z2077 104),(R Z5632 u114 114),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2674,(R (R Z5777 u114 114) u124 124),Z2674,Z2674⟩⟩,⟨⟨Z609,(R (R Z4821 u76 76) u115 115),Z6664,Z609⟩,⟨Z1820,(R (R Z5254 u86 86) u117 117),Z1820,Z1820⟩,⟨Z2259,(R Z5661 u124 124),Z2259,Z2259⟩,⟨Z2839,(R (R Z5841 u114 114) u124 124),Z2839,Z2839⟩⟩,⟨⟨Z770,(R (R Z4866 u76 76) u124 124),(R Z7475 u108 108),Z770⟩,⟨(R u97 Z1902 97),(R Z5527 u115 115),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨(R u126 Z2390 126),(R (R Z5693 u114 114) u115 115),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3079,(R Z5867 u115 115),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z1143 7),Z4979,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5580 u115 115),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z5730 u124 124),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6324,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),Z3663,(R Z6580 u95 95),(R u7 Z317 7)⟩,⟨Z1723,(R (R Z5045 u114 114) u124 124),Z1723,Z1723⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5639 u114 114) u117 117),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z2683,(R Z5782 u115 115),Z2683,Z2683⟩⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z4836 u76 76) u124 124),Z6708,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z1827,(R (R Z5293 u86 86) u115 115),Z1827,Z1827⟩,⟨Z2310,(R Z5667 u115 115),Z2310,Z2310⟩,⟨(R (R (R Z2877 u87 87) u115 115) u117 117),(R Z5846 u115 115),(R (R (R Z2877 u87 87) u115 115) u117 117),(R (R (R Z2877 u87 87) u115 115) u117 117)⟩⟩,⟨⟨Z800,(R (R Z4884 u76 76) u115 115),(R (R Z7813 u108 108) u116 116),Z800⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5531,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2404,(R Z5697 u114 114),Z2404,Z2404⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5872 u124 124),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z1461,Z4994,Z1461,Z1461⟩,⟨(R u71 Z2021 71),Z5587,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2512 57),(R (R Z5738 u114 114) u115 115),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3263 u95 95) u123 123),(R (R (R Z6456 u28 28) u85 85) u92 92),(R (R Z3263 u95 95) u123 123),(R (R Z3263 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3866,Z6604,(R u7 Z335 7)⟩,⟨(R u97 Z1740 97),(R Z5056 u124 124),(R u97 Z1740 97),(R u97 Z1740 97)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5646 u115 115),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5823 u114 114) u115 115),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z654,(R (R Z4844 u76 76) u115 115),(R (R Z6865 u68 68) u108 108),Z654⟩,⟨Z1834,Z5509,Z1834,Z1834⟩,⟨(R Z2342 u105 105),(R Z5681 u114 114),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u57 Z2939 57),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z1032,(R (R Z4891 u76 76) u114 114),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5549 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u107 Z2433 107),(R Z5701 u115 115),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R u126 Z3195 126),(R Z6068 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1557,(R Z5000 u124 124),Z1557,Z1557⟩,⟨(R u104 Z2062 104),Z5595,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R Z5748 u117 117) u124 124),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩,⟨(R u126 Z3305 126),(R Z6472 u85 85),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3384,(R Z6504 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95),(R Z5031 u115 115),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u95 95)⟩,⟨(R u104 Z2072 104),(R Z5612 u115 115),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2669,(R Z5772 u124 124),Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4749 u76 76) u124 124),Z6644,(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1787 u33 33) u43 43),(R Z5247 u86 86),(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,⟨Z2256,(R Z5658 u115 115),Z2256,Z2256⟩,⟨Z2827,(R (R Z5838 u114 114) u115 115),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z707 7),(R Z4861 u76 76),Z7301,(R u7 Z707 7)⟩,⟨Z1879,Z5524,Z1879,Z1879⟩,⟨(R u126 Z2382 126),(R Z5688 u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u57 Z3019 57),(R (R Z5862 u114 114) u124 124),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z4897 u76 76) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R (R Z5572 u114 114) u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2461,Z5706,Z2461,Z2461⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z6256 u28 28) u92 92),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨Z270,Z3519,(R Z6524 u88 88),Z270⟩,⟨(R u97 (R u65 Z1698 65) 97),(R (R Z5042 u114 114) u115 115),(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨(R u104 Z2082 104),(R Z5633 u115 115),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2677,(R (R Z5779 u115 115) u117 117),Z2677,Z2677⟩⟩,⟨⟨Z623,(R Z4826 u76 76),(R Z6668 u116 116),Z623⟩,⟨Z1821,(R (R Z5256 u86 86) u124 124),Z1821,Z1821⟩,⟨Z2260,Z5664,Z2260,Z2260⟩,⟨Z2859,(R (R Z5843 u115 115) u117 117),Z2859,Z2859⟩⟩,⟨⟨Z771,(R (R Z4877 u76 76) u114 114),(R (R Z7663 u85 85) u108 108),Z771⟩,⟨(R u97 Z1908 97),(R Z5528 u117 117),(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨(R u126 Z2391 126),(R (R Z5694 u114 114) u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5868 u115 115) u124 124),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z1145 7),(R Z4985 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5583 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u104 Z2489 104),(R Z5732 u114 114),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R Z3258 u123 123),Z6328,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3754,(R (R Z6588 u95 95) u108 108),(R u71 Z322 71)⟩,⟨Z1724,(R (R Z5047 u115 115) u117 117),Z1724,Z1724⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R Z5641 u114 114) u124 124),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z2735,(R (R Z5784 u117 117) u124 124),Z2735,Z2735⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4839 u76 76),(R Z6856 u68 68),(R (R Z649 u69 69) u79 79)⟩,⟨Z1828,(R (R (R Z5298 u86 86) u114 114) u115 115),Z1828,Z1828⟩,⟨Z2313,(R Z5668 u117 117),Z2313,Z2313⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z5852 u124 124),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4887 u76 76) u124 124),(R (R Z7828 u108 108) u116 116),(R (R Z807 u76 76) u79 79)⟩,⟨(R u104 Z1954 104),(R Z5538 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2427 u43 43),(R (R Z5698 u115 115) u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R (R Z5992 u28 28) u68 68) u92 92),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z1464,Z4995,Z1464,Z1464⟩,⟨(R u71 Z2023 71),Z5591,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2518 57),(R (R Z5741 u114 114) u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R u126 Z3292 126),(R (R Z6460 u85 85) u95 95),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3868,(R Z6624 u116 116),(R u7 Z339 7)⟩,⟨(R u97 Z1743 97),(R Z5222 u86 86),(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R Z5648 u117 117) u124 124),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u105 105) 107) u108 108) u123 123)⟩,⟨(R u126 Z2812 126),(R Z5825 u114 114),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z4847 u76 76) u124 124),(R (R Z6867 u68 68) u116 116),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1838,Z5513,Z1838,Z1838⟩,⟨(R Z2344 u105 105),(R Z5682 u115 115),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u57 Z2940 57),(R (R Z5856 u114 114) u115 115),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z1044,(R (R (R Z4892 u76 76) u114 114) u124 124),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5562 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u107 Z2438 107),(R Z5702 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R u126 Z3198 126),Z6076,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z1577,(R Z5006 u114 114),Z1577,Z1577⟩,⟨(R u104 Z2067 104),(R Z5596 u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2618,(R Z5750 u124 124),Z2618,Z2618⟩,⟨(R u126 Z3306 126),(R (R Z6480 u85 85) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10046 ok10046)
