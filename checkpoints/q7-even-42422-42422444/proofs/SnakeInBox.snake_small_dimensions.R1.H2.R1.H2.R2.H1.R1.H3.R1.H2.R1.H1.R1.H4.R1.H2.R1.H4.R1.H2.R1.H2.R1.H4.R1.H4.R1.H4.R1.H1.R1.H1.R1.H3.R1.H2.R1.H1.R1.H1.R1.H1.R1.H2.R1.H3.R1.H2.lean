import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31323 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 229383) (lf 8781695118660283990078) (lf 57349)) (node (lf 56628540203047) (lf 8265096202707324796972) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 8265105225299742343240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 134701583630378) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 981890281211904064) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8412670159695316156468) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 9150593984532266614870) (lf 1728595) (lf 1728595)) (node (lf 206716307046488) (lf 1130525566220091472) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (node (lf 16577388695) (lf 1008906379203444790) (lf 16577388695) (lf 16577388695)) (node (lf 6510288969) (lf 137997836664840) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 6051198665889813790732) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 112157300195356) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 8456585274) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 1130517865746268182) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 855766398478565398) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138823) (lf 1116987274648551468) (lf 1044957166320730182) (lf 1138823)) (node (lf 1908903) (lf 123156845821996) (lf 1908903) (lf 1908903)) (node (lf 114912724082829) (lf 126457259802696) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 134701986283568) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 963882479503720524) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 12080463924) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 126458467762266) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 7010429355525432049672) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087049461892) (lf 918833285130780700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414162721943142426) (lf 954868679756480570) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 1130493675819008012) (lf 15101305051) (lf 15101305051)) (node (lf 3244337) (lf 8560027917512914272268) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 1117010363385823260) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 8486421113790339317824) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099005867796758692) (lf 1130531060154433562) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309929) (lf 765696604954247194) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 12080734260) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 819754095341912116) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 9150593979034708475980) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130531062570352702) (lf 2056403) (lf 2056403))) (node (node (lf 1302663) (lf 1117010364392734806) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1117015861346893920) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 738665111585325064) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551422750854) (lf 1116992771199516700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565935550638) (lf 954875276826345530) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025195735) (lf 1130485979774369812) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 6051225691885624573972) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 126452293746716) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 8265123235300205346880) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 134701180977188) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506553) (lf 8781505954281794551846) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 116557561364538) (lf 73735) (lf 73735)) (node (lf 3288703013) (lf 7527172400960118521908) (lf 3288703013) (lf 3288703013)) (node (lf 101553310987325458780586000) (lf 8265123246295321624660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 134705073340486) (lf 8523800663) (lf 8523800663))) (node (node (lf 663569) (lf 15301959780) (lf 663569) (lf 663569)) (node (lf 1387137825643986964) (lf 8412634131997808754742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 1130484879457419272) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 882780299661443080) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 981890277923356700) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1008926169741606970) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315920) (lf 1130531059751780372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 882786896731209748) (lf 3227975) (lf 3227975))) (node (node (lf 10773132750418740527108) (lf 94566456180780) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035209) (lf 12885770304) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 1103496269055787046) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 98965375057948) (lf 999895880608301104) (lf 98965375057948) (lf 98965375057948))))) (node (node (node (node (lf 286727) (lf 136348770959388) (lf 1044942872669372484) (lf 286727)) (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 8265123239698251857992) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438324303) (lf 1130531061228175402) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 12886007872) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 8412679166894570913844) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 126458199326806) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 134705073340504) (lf 2056411) (lf 2056411))) (node (node (lf 1946329107) (lf 1032203) (lf 1946329107) (lf 1946329107)) (node (lf 1581239) (lf 125356540198966) (lf 1581239) (lf 1581239)) (node (lf 52232909905947) (lf 1130517864806744072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309861) (lf 7010429357724455305228) (lf 3309861) (lf 3309861))) (node (node (lf 778271) (lf 981901273039798300) (lf 778271) (lf 778271)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264549) (lf 1130531059885998102) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391835) (lf 882787996242837526) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 819754097288069172) (lf 1044949469739286608) (lf 1204363)) (node (lf 1351817) (lf 9150611975841031946284) (lf 1351817) (lf 1351817)) (node (lf 121510062301325) (lf 13422805064) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1130531061630828592) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 13691347020) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1116991672091082804) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 136354072559706) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249018081) (lf 666607517547266056) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691175955) (lf 1026919677798285340) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 1026926274868150330) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 855760900920426508) (lf 3391797) (lf 3391797))) (node (node (lf 532511) (lf 1117012562409111580) (lf 532511) (lf 532511)) (node (lf 98531217821735768226848774) (lf 7896161332227578953792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 1103478676735262756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244399) (lf 1044919782925189146) (lf 3244399) (lf 3244399)))) (node (node (node (lf 78582687194285503361908741) (lf 100059450884103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 90068884532267569981440010) (lf 864790088797077556) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1130517868833275972) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 14630838362) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 8412580088802280210486) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470487) (lf 136354743648356) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 747672310840082440) (lf 3514795) (lf 3514795))) (node (node (lf 188425) (lf 112155286781980) (lf 188425) (lf 188425)) (node (lf 105015575691422) (lf 1035940071326974010) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099727) (lf 1130496974890811412) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277119) (lf 693635712381304852) (lf 3277119) (lf 3277119))) (node (node (lf 3422871587) (lf 136347898544156) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 9150566950839874437184) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 1130531060825522212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3416479) (lf 936839987864404006) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 123154631229498) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 1008922873220038740) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986667575) (lf 134706147213382) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 15435874311) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 954863183674900534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1103472077786349576) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 999873890375745544) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 12885426204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681115943860034904130) (lf 14630469690) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958095056) (lf 1130493676490096662) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162443) (lf 909808494495481876) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 7527172396562072010796) (lf 125905692565667) (lf 125905692565667)) (node (lf 127556839309448) (lf 12885934144) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181459499) (lf 1103503965637296166) (lf 7181459499) (lf 7181459499)) (node (lf 105557411463175) (lf 882809985267433534) (lf 105557411463175) (lf 105557411463175))))) (node (node (node (node (lf 548883) (lf 954857688062918700) (lf 1071964470836396100) (lf 548883)) (node (lf 15503581351) (lf 8412679162496524402732) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1008916274808094792) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 1103489672657010736) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000833945388945089052676) (lf 954873081225707592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 9150566944242804670516) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 136353804124246) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 1103509466953613406) (lf 2105589) (lf 2105589))) (node (node (lf 5704491029) (lf 900814488306286620) (lf 5704491029) (lf 5704491029)) (node (lf 2040001) (lf 1035927978309894198) (lf 2040001) (lf 2040001)) (node (lf 1558297154224209946) (lf 1130525561388253192) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 666609716570521612) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 14227767324) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 900825485704495168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 1130496975293464602) (lf 6778560549) (lf 6778560549)) (node (lf 3277151) (lf 1044917583901933590) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 954862086109429812) (lf 8781695136252470034526) (lf 1597587)) (node (lf 1908913) (lf 136350985551916) (lf 1908913) (lf 1908913)) (node (lf 990904631520952460) (lf 954875279644983372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 138001460543550) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 14228185172) (lf 1187979) (lf 1187979)) (node (lf 1369121227842879504) (lf 963870381587251254) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 125359358771296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 6493929528659879837704) (lf 3187075) (lf 3187075))) (node (node (lf 47832447049751) (lf 100059450884124) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823350956079) (lf 1116998268757737530) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 1103492968776024076) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 5682272796012252938260) (lf 3522869) (lf 3522869))) (node (node (lf 794653) (lf 123152416636956) (lf 794653) (lf 794653)) (node (lf 48933166964805) (lf 954868681233039424) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 1103489671851704356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359091) (lf 8560081973902582349860) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 963870384875814966) (lf 13221568645) (lf 13221568645)) (node (lf 95668988559498) (lf 98964502691892) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 13691076684) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 1103509465208782916) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 119856096591962) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 9150449851752004452406) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 15436071014) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 792708307113869320) (lf 3211529) (lf 3211529))) (node (node (lf 729109) (lf 125351036928028) (lf 729109) (lf 729109)) (node (lf 12953575601) (lf 963886874261880890) (lf 12953575601) (lf 12953575601)) (node (lf 1008928926708908190) (lf 1103489670777962516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7010528441314304147476) (lf 3408193) (lf 3408193))) (node (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 9150593972437638709312) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 1103478676869480486) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441023) (lf 8781650069469870669862) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4899020805) (lf 475147) (lf 4899020805) (lf 4899020805)) (node (lf 103915460010125) (lf 8265060178308352278580) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 126458065109076) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781975) (lf 138002265997386) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8486466144289054965814) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 1130496974085505032) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 8191291192222633558024) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 981894675969933340) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 123153758814266) (lf 117111478853827) (lf 117111478853827)) (node (lf 140752589652176) (lf 1103478675795738646) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178833) (lf 1071938082557329428) (lf 3178833) (lf 3178833))) (node (node (lf 15369412773) (lf 109962706092076) (lf 15369412773) (lf 15369412773)) (node (lf 50032947060803) (lf 7896161336625625464904) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164155175485482) (lf 1103512761730449446) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 116553869918215) (lf 999903577189695550) (lf 116553869918215) (lf 116553869918215))))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 1044949469739221062) (lf 1138821)) (node (lf 15637733541) (lf 119858310889516) (lf 15637733541) (lf 15637733541)) (node (lf 5167996997) (lf 8486529204579442917448) (lf 5167996997) (lf 5167996997)) (node (lf 16040902830) (lf 1103492971191943216) (lf 16040902830) (lf 16040902830))) (node (node (lf 774698310208405636) (lf 1035937874518523976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 125356405981236) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1008926170412744794) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 1130534363923857512) (lf 2007229) (lf 2007229))) (node (node (lf 117110136283269) (lf 1116987273641295900) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1130534357481406472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 5682272791614206427148) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1008923970718318620) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 7822338327135587500096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909316706469) (lf 137999044624410) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 1044917583902081046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 1035926879402246196) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7084369478396991160372) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 119860458373196) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 134702925807678) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 1008923973335646294) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 1035927976698921014) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 15033253984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 7674521149379438624776) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1026920777309929500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672799) (lf 981894675969933370) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 1130525561656688652) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473719) (lf 675621312663830548) (lf 3473719) (lf 3473719))) (node (node (lf 794689) (lf 15301640220) (lf 794689) (lf 794689)) (node (lf 57729796874311) (lf 8412679173491640680512) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 1103492970386636836) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408249) (lf 1071946878650351652) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 1116992772206690358) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 864790091615698996) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 134704133701702) (lf 8121147495) (lf 8121147495))) (node (node (lf 139273) (lf 1035953267681312868) (lf 139273) (lf 139273)) (node (lf 1482805) (lf 900819988146356278) (lf 1482805) (lf 1482805)) (node (lf 135254360342678) (lf 16644030584) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178765) (lf 855758701897170952) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 900825483422728220) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033730115) (lf 1008923970718318650) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 1103496267847827476) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 7453340371076686266388) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 864785690750566444) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 1026926276613275712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 1130511269750145062) (lf 136904835899593) (lf 136904835899593)) (node (lf 117656804573195) (lf 909820589123387434) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 900799099506311300) (lf 9060728890) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 9150503893848021368884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 941365585509941392) (lf 9150566962934502342742) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 1130534361910591562) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1106026) (lf 10403094675) (lf 10403094675)) (node (lf 12282388631) (lf 8486484158687564480566) (lf 12282388631) (lf 12282388631)) (node (lf 66526426865737) (lf 1130507969201946632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 1071931485487562760) (lf 3277083) (lf 3277083))) (node (node (lf 1946378261) (lf 954875276826345500) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182403) (lf 126450951569466) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 1130511268676403222) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 747680007421476886) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 116561655005256) (lf 58829979607107) (lf 58829979607107)) (node (lf 827469) (lf 1130511270018580522) (lf 827469) (lf 827469)) (node (lf 119852807454727) (lf 8191291221909447508030) (lf 119852807454727) (lf 119852807454727)))))) (node (node (node (node (node (lf 155653) (lf 1105948) (lf 936856480001867844) (lf 155653)) (node (lf 10846928735012479320070) (lf 8412670155297269645356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 117661166649416) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 138000118513706) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 1035933476740448320) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1026938369899003990) (lf 5839167571) (lf 5839167571)) (node (lf 16712130793) (lf 1103509466014089296) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 16643981323) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 123157516910646) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 1103492968507588616) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 6124985642184786214924) (lf 3178789) (lf 3178789))) (node (node (lf 253979) (lf 13690830876) (lf 253979) (lf 253979)) (node (lf 117111478853765) (lf 16643981370) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 134700241453078) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 8191210135125922136086) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1071978764487606342) (lf 1204359)) (node (lf 15637733513) (lf 9150593961442522431532) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 13422641224) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 138000521166896) (lf 974931) (lf 974931))) (node (node (lf 139271) (lf 1026932874287022156) (lf 139271) (lf 139271)) (node (lf 16040452263) (lf 98964503085108) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1035947769519194202) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640382) (lf 7231790284410349322248) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087049461892) (lf 954862082686615580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 963875879145439290) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 1130494775330652172) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 8560054939110678544396) (lf 3260721) (lf 3260721))) (node (node (lf 253981) (lf 117656200593436) (lf 253981) (lf 253981)) (node (lf 98530627489893313900199942) (lf 918839884214009920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1130534358689366042) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 792718202718519322) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 1116991672695062580) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 100067638165556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1008918475173527628) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1130534361105285182) (lf 2056371) (lf 2056371))) (node (node (lf 1433735) (lf 1117010364661170262) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 7896071254737473241142) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 126459138850916) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 6272640657369000624136) (lf 3350935) (lf 3350935))) (node (node (lf 188437) (lf 100064014286876) (lf 188437) (lf 188437)) (node (lf 105565935550622) (lf 963882476215304250) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195679) (lf 1103472078591655956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 6272586620770541846548) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 868380) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 8412697187890150195264) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1103503965503078436) (lf 1908841) (lf 1908841)) (node (lf 3539321) (lf 882796792335859750) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 117657073008698) (lf 188423) (lf 188423)) (node (lf 3288702989) (lf 7896107282434980642868) (lf 3288702989) (lf 3288702989)) (node (lf 12396576851988690042896) (lf 119860995244116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 138003608223814) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 1117018060974129252) (lf 5436219409) (lf 5436219409)) (node (lf 169328347742228) (lf 918834386655871030) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882133) (lf 1103464381204840456) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 8560172030501967134728) (lf 3326221) (lf 3326221))) (node (node (lf 50029859659795) (lf 1026926274868150300) (lf 50029859659795) (lf 50029859659795)) (node (lf 1017928978064244931) (lf 1026940568519524410) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025212113) (lf 1103512760522489876) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293511) (lf 936830091722801172) (lf 3293511) (lf 3293511))) (node (node (lf 10773348923200854310916) (lf 7822284272944942678060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557309112516) (lf 1116998268758081600) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449960547) (lf 1130517866820010022) (lf 7449960547) (lf 7449960547)) (node (lf 100064886702108) (lf 936845485422542896) (lf 100064886702108) (lf 100064886702108))))) (node (node (node (node (lf 286731) (lf 9329164316) (lf 936856480538820676) (lf 286731)) (node (lf 12282290339) (lf 9150539918246993887276) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300426) (lf 119860189937736) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826438324271) (lf 1103512761998884906) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 12885426187) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 117659824472116) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 1035945570495938646) (lf 5839151171) (lf 5839151171)) (node (lf 2105595) (lf 134705744511064) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 136348502573176) (lf 29139004465171) (lf 29139004465171)) (node (lf 2039991) (lf 1026920779055136822) (lf 2039991) (lf 2039991)) (node (lf 52232909840411) (lf 134699301928968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 1008922871206674460) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 7896107289032050409536) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806309) (lf 1130534358420930582) (lf 6778806309) (lf 6778806309)) (node (lf 3440987) (lf 936831191234428950) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 98965375107124) (lf 1071971067906162768) (lf 1335435)) (node (lf 1908901) (lf 126455380754476) (lf 1908901) (lf 1908901)) (node (lf 121509793800333) (lf 8265096220299510841420) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 1103512762401538096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 1117004866834595916) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 864791188308705334) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531270608053633044) (lf 14630764634) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 5682272789415183171592) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838659603) (lf 12080021532) (lf 5838659603) (lf 5838659603)) (node (lf 35738356244535) (lf 1035933474257109050) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1130507969470382092) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 76971720097804) (lf 3424565) (lf 3424565))) (node (node (lf 794655) (lf 119855223881756) (lf 794655) (lf 794655)) (node (lf 98531217821735768159698950) (lf 8043735284817523802176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365607) (lf 1130500274499485732) (lf 61029808365607) (lf 61029808365607)) (node (lf 3285391) (lf 909811793030365210) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 100064886734902) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 918833285130829876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1026932873683042380) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 134703328460868) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 14630871130) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8486367065097252634678) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 15301853284) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567))) (node (node (lf 729111) (lf 116553870163996) (lf 729111) (lf 729111)) (node (lf 1581121) (lf 112157300195386) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 1103478675661520916) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 738671708655091732) (lf 3309887) (lf 3309887))) (node (node (lf 6644097059) (lf 7527082324569524437036) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 981890280339488832) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 1103512761596231716) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359103) (lf 999890383050309670) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1237127) (lf 7114014727) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 9150485879449511854132) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 1026937270387376212) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 138004682096710) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1130493675550572552) (lf 6510288983) (lf 6510288983)) (node (lf 3260687) (lf 1044909887320539144) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 1116998268757737500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 119855223881786) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589668572) (lf 1103473178237517846) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195211) (lf 936830092259754004) (lf 3195211) (lf 3195211))) (node (node (lf 12148121765) (lf 7822320301741961707564) (lf 12148121765) (lf 12148121765)) (node (lf 127557309112456) (lf 1116998269160849472) (lf 127557309112456) (lf 127557309112456)) (node (lf 7181262891) (lf 1130525563401519142) (lf 7181262891) (lf 7181262891)) (node (lf 105562176487452) (lf 882809986475393086) (lf 105562176487452) (lf 105562176487452))))) (node (node (node (node (lf 548899) (lf 954857688331354156) (lf 111056580591686) (lf 548899)) (node (lf 15503646887) (lf 963864885371519020) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 123158724870216) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538449985582) (lf 1130511270421233712) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81000834017446539126980612) (lf 963880280480464968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 8412724202890844700724) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 14362329174) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 1103512765488545886) (lf 2105565) (lf 2105565))) (node (node (lf 5704687637) (lf 963864884028997660) (lf 5704687637) (lf 5704687637)) (node (lf 136352328237236) (lf 12214681654) (lf 136352328237236) (lf 136352328237236)) (node (lf 122610379350171) (lf 1103509461182251016) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 8191020978444014092300) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 1117009263874179100) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134550210374361710628) (lf 1130500273828397082) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3318163) (lf 1071939182068809750) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 954862086377865268) (lf 1597603) (lf 1597603)) (node (lf 15637815433) (lf 11543756844) (lf 15637815433) (lf 15637815433)) (node (lf 990906280989720716) (lf 8265105227498765598796) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 1130514569895690302) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 981884780365168694) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 1026943868799320160) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 7010438362724686807048) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 864791188308672540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 105561572507706) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701911) (lf 1130514566540247052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 6051207677487115059220) (lf 3359031) (lf 3359031))) (node (node (lf 4362313745) (lf 15033171996) (lf 4362313745) (lf 4362313745)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 1130511269615927332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391859) (lf 855774095059959844) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 1026920779659116598) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 7527136372163099492404) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 112158642618444) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 1103512763743715396) (lf 2007221) (lf 2007221))) (node (node (lf 139277) (lf 15033491552) (lf 139277) (lf 139277)) (node (lf 12148170899) (lf 864791192469504054) (lf 12148170899) (lf 12148170899)) (node (lf 135254830145746) (lf 1117019159881777254) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227913) (lf 7231979435594699227144) (lf 3227913) (lf 3227913))) (node (node (lf 5972860937) (lf 475164) (lf 5972860937) (lf 5972860937)) (node (lf 1153027620231151792) (lf 1008922871206674490) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1008928926440472734) (lf 134700107087892) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 765693306419363860) (lf 3440961) (lf 3440961))) (node (node (lf 15235063971) (lf 810742499382820908) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1008911878103760960) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257893) (lf 1130500274633703462) (lf 15638257893) (lf 15638257893)) (node (lf 3506559) (lf 8560081977201117233194) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9740205138888510980100) (lf 1138746) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 8412634130898297126964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085556881) (lf 14227947604) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 1130525565817438282) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 126452897923174) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 963870382929657910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 1103478674856214536) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 8560226073697495678984) (lf 3293463) (lf 3293463))) (node (node (lf 119857371897994) (lf 1008916274136809500) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907571876035) (lf 125351439925306) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 1130500273559961622) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 693636811892932630) (lf 3211601) (lf 3211601))) (node (node (lf 15369281669) (lf 8265060173910305767468) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 8265096218100487585864) (lf 58829979623499) (lf 58829979623499)) (node (lf 876645) (lf 1130534359494672422) (lf 876645) (lf 876645)) (node (lf 116557292929052) (lf 1044939574134489150) (lf 116557292929052) (lf 116557292929052))))) (node (node (node (node (lf 1204357) (lf 94567328989228) (lf 122052099637318) (lf 1204357)) (node (lf 1450151) (lf 981879285223211052) (lf 1450151) (lf 1450151)) (node (lf 42336231399437) (lf 1026930673317609544) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407076245678) (lf 1130514568956166192) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918813498284261508) (lf 13422878792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 123159932829786) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 5460866824533992112136) (lf 1810621) (lf 1810621))) (node (node (lf 98966046916740) (lf 819754091852234780) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414164371814629418) (lf 12214845494) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029609626) (lf 1130485979237498892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 675616915825278988) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 1026938369496236060) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 7896125303430559924288) (lf 56629748359235) (lf 56629748359235)) (node (lf 1099005867797004484) (lf 1130514567479771162) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391845) (lf 1071939182068957206) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 12080021511) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 7822239241346715402292) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 8412724216084984234060) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 138001460691006) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1026938371845161046) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 100062672142390) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1117015860944126048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 675614716802023432) (lf 3285391) (lf 3285391))) (node (node (lf 963857191810515078) (lf 1035927976698888220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96111964126363120197550110) (lf 1008916274136809530) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105784551419033653416149022) (lf 1103509461450686476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 7453160227091591118868) (lf 3522871) (lf 3522871))) (node (node (lf 6510092305) (lf 1117018059967332380) (lf 6510092305) (lf 6510092305)) (node (lf 44535120453641) (lf 963875880487796800) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 1130514568150859812) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424633) (lf 855775193363628070) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 1116992772475125814) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 117661971955796) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 138002668585030) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 15301640199) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 109963377180726) (lf 29140480991253) (lf 29140480991253)) (node (lf 135254830145686) (lf 1103458883646619656) (lf 135254830145686) (lf 135254830145686)) (node (lf 3195149) (lf 8560145008904202862600) (lf 3195149) (lf 3195149))) (node (node (lf 50029859676187) (lf 918839882200645660) (lf 50029859676187) (lf 50029859676187)) (node (lf 5033746499) (lf 1026938369496236090) (lf 5033746499) (lf 5033746499)) (node (lf 6510338137) (lf 1130517865612050452) (lf 6510338137) (lf 6510338137)) (node (lf 3227973) (lf 855765298966937620) (lf 3227973) (lf 3227973))) (node (node (lf 55528894275619) (lf 981879282807029804) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035269) (lf 126456722931776) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 134701315047462) (lf 16712016101) (lf 16712016101)) (node (lf 1105931) (lf 855780692129726512) (lf 1105931) (lf 1105931)))) (node (node (node (lf 106507) (lf 8456192011) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 918833288486420532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1008921229322190992) (lf 981902374967394390) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264484952) (lf 134704133767248) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013707411) (lf 1138794) (lf 12013707411) (lf 12013707411)) (node (lf 12819292327) (lf 119858981978166) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1103489669972656136) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 8781695088973470040072) (lf 3293467) (lf 3293467))) (node (node (lf 1946378253) (lf 963882476215304220) (lf 1946378253) (lf 1946378253)) (node (lf 117111747322053) (lf 15435874362) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 137998776188950) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 765694405930991638) (lf 3391829) (lf 3391829))) (node (node (lf 8412526040113556504708) (lf 9150503889449974857772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827437) (lf 138000118366250) (lf 827437) (lf 827437)) (node (lf 119852807454731) (lf 999903577189843006) (lf 119852807454731) (lf 119852807454731)))))) (node (node (node (node (node (lf 286725) (lf 229387) (lf 107758045675588) (lf 286725)) (node (lf 10847144907794593103878) (lf 8486457131592242069548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 9150548940839411433544) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076833871) (lf 1130525563669954602) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1269899) (lf 105560230330379) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 954862085505450036) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 125358687682646) (lf 6107603027) (lf 6107603027)) (node (lf 17249018089) (lf 1130531063778312272) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1008906380545622070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1130514566271811592) (lf 8120901705) (lf 8120901705)) (node (lf 3195173) (lf 6272559594774731063308) (lf 3195173) (lf 3195173))) (node (node (lf 253975) (lf 1117004865827602460) (lf 253975) (lf 253975)) (node (lf 125907571875973) (lf 1032250) (lf 125907571875973) (lf 125907571875973)) (node (lf 1035953273856082082) (lf 1130525562327777302) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 8560145016600784257046) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335431) (lf 94566456066055) (lf 1071967769371279434) (lf 1335431)) (node (lf 1450149) (lf 1026915280154820652) (lf 1450149) (lf 1450149)) (node (lf 121510062301381) (lf 109959619362888) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 1130525564072607792) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1035940073541779532) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 14630600794) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563509310) (lf 666607516339306504) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 116560313360516) (lf 981883680853491740) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953559213) (lf 981890277923356730) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1130496974353940492) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 792710506137124876) (lf 3309873) (lf 3309873))) (node (node (lf 4362330141) (lf 1008926169741606940) (lf 4362330141) (lf 4362330141)) (node (lf 98531217785703672605851654) (lf 112163071557696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1130494776941264932) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391851) (lf 855768597501820954) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 1116991672963498036) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 9150404814656219037748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1026932872340865100) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 134703328313412) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 117656804900950) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 8043645207327418089526) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 15301689444) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 747672309632122888) (lf 3449251) (lf 3449251))) (node (node (lf 1543675913) (lf 105557411708956) (lf 1543675913) (lf 1543675913)) (node (lf 105565935485086) (lf 1008918473160097850) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025162959) (lf 1103473178103300116) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 6493947549655459119124) (lf 3522875) (lf 3522875))) (node (node (lf 6644080675) (lf 16643981340) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874309) (lf 981890278997311552) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 1130525563267301412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3187075) (lf 91265371258918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 119855827861562) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 8265042163909842763828) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 123159530176596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 134705744511046) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 125352782102539) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 112162400469046) (lf 12148170901) (lf 12148170901)) (node (lf 5973401685) (lf 1130485978969063432) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 936823494653034504) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1035933474257109020) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1035947767908483130) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 1130534358286712852) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 81369766608916) (lf 3342663) (lf 3342663))) (node (node (lf 11611185315) (lf 864785693569187884) (lf 11611185315) (lf 11611185315)) (node (lf 114362699776136) (lf 105561572851776) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449960523) (lf 134701315194918) (lf 7449960523) (lf 7449960523)) (node (lf 3892543495) (lf 999895880608448560) (lf 3892543495) (lf 3892543495))))) (node (node (node (node (lf 548875) (lf 810742500255236140) (lf 999906875724726340) (lf 548875)) (node (lf 15503515811) (lf 954857687458938924) (lf 15503515811) (lf 15503515811)) (node (lf 981896882577490058) (lf 981894678385999944) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438291535) (lf 1130534359763107882) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 105561572507659) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 981883681927544884) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 14362165334) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 134706147213400) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122323) (lf 136348771008632) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581237) (lf 1035927976967716918) (lf 1581237) (lf 1581237)) (node (lf 1558297154224275530) (lf 137997836812296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 666609715362562060) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1026937269984591900) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 8043681241621995257920) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 1130493676758532122) (lf 7047258149) (lf 7047258149)) (node (lf 3490139) (lf 82469278236694) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 1044957166320730200) (lf 1597579)) (node (lf 15637717129) (lf 11543593004) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769924) (lf 116561923440716) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023669) (lf 1130534360165761072) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 963886877550231636) (lf 647215) (lf 647215)) (node (lf 11215908654132681342992) (lf 900819985864540214) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522401300) (lf 1117012562812010586) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 141303889002688) (lf 6051207670890045292552) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3691241495) (lf 1116991671687872540) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956091) (lf 105560230330426) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 134699570216972) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 1044912086343794700) (lf 3473717) (lf 3473717))) (node (node (lf 6510092319) (lf 1026943867054456860) (lf 6510092319) (lf 6510092319)) (node (lf 1646665) (lf 8265096213702441074752) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 1103486373316771876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 8781695098869074690074) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 900819990092513334) (lf 10000343173) (lf 10000343173)) (node (lf 95669055742090) (lf 954862082686664756) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966989007) (lf 126457528238156) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 138001863344196) (lf 2040053) (lf 2040053))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840803) (lf 864791191127326774) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 15435907174) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 8781397851398063046664) (lf 3383707) (lf 3383707))) (node (node (lf 5972877321) (lf 119852807700508) (lf 5972877321) (lf 5972877321)) (node (lf 4362592305) (lf 13690830906) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926708973774) (lf 1130500273425743892) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 7010510426915794632724) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 810742498040643628) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1008911876761583680) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 1130534359360454692) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3383707) (lf 1071947978161979430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 9329000506) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 900818889976905780) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 125358553464916) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130775) (lf 1130517869235929162) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027202705) (lf 15435874315) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 9150539923744552026166) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1103473177297993736) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 1071931485487415304) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 105561572507676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 15033172026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1130494776001740822) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293515) (lf 999880487445659668) (lf 3293515) (lf 3293515))) (node (node (lf 11611185285) (lf 8412616112101741101100) (lf 11611185285) (lf 11611185285)) (node (lf 1044949476249731208) (lf 918844282260521032) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076801067) (lf 1103509463195516966) (lf 61030076801067) (lf 61030076801067)) (node (lf 105562444922908) (lf 936853181466984510) (lf 105562444922908) (lf 105562444922908))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864887586111532) (lf 114355115524166) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448843) (lf 9150593976835685220424) (lf 5436448843) (lf 5436448843)) (node (lf 13503584176538181550126) (lf 134701986136112) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552868493) (lf 981894678989979720) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 123157382692916) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8412724223781565628506) (lf 14295916691) (lf 14295916691)) (node (lf 2105533) (lf 1130534363252768862) (lf 2105533) (lf 2105533))) (node (node (lf 46732801187861) (lf 981879282806915100) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 1116992771199942710) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 1130531058946473992) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 8559955859918876213260) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 116556688949276) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425541) (lf 1130507970409906202) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440993) (lf 936831191771381782) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 963869285364187188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908873) (lf 1116987274044571692) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 117661435084876) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1103496270666399806) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1302673) (lf 1302673)) (node (lf 1369129474381430800) (lf 1008906378532044854) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1098999269653364932) (lf 126458870415456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3219847) (lf 7231799291609604079624) (lf 3219847) (lf 3219847))) (node (node (lf 100615985488019) (lf 954863182198259740) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705567) (lf 954873077803057210) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701903) (lf 1130517865075179532) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408183) (lf 6272568606372032331796) (lf 3408183) (lf 3408183))) (node (node (lf 6510092317) (lf 123153758814236) (lf 6510092317) (lf 6510092317)) (node (lf 40136939708425) (lf 9150539929242110165056) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 134701180829732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 936838888352776228) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 1035927978913873974) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 7822284277342989189172) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 136353133035596) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 7527172402059630149686) (lf 12282388643) (lf 12282388643)) (node (lf 122060220809366) (lf 16643981418) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293449) (lf 855758700689211400) (lf 3293449) (lf 3293449))) (node (node (lf 729097) (lf 136347495383068) (lf 729097) (lf 729097)) (node (lf 1597507) (lf 1026937269984591930) (lf 1597507) (lf 1597507)) (node (lf 1004422578034032798) (lf 137998641971220) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522881) (lf 792714904183635988) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1026926275271098432) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016103) (lf 1103486373450989606) (lf 16712016103) (lf 16712016103)) (node (lf 3539327) (lf 882798991359115306) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13490004101) (lf 136348502523962) (lf 13490004101) (lf 13490004101)) (node (lf 792728653582860428) (lf 918833287144243252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322191048) (lf 136353669906516) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577650871) (lf 1103509465611436106) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 126452293746699) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 117659958689846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 1130500272620437512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 999873890375893000) (lf 3162395) (lf 3162395))) (node (node (lf 119857170497674) (lf 109958276907036) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 15301640250) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1130507970141470742) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 738672808166719510) (lf 3244369) (lf 3244369))) (node (node (lf 99517413499013) (lf 8412634126500250615852) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174300739) (lf 8412670170690432434248) (lf 58829174300739) (lf 58829174300739)) (node (lf 876621) (lf 1130500274902138922) (lf 876621) (lf 876621)) (node (lf 116557561364508) (lf 1071961172301365310) (lf 116557561364508) (lf 116557561364508))))) (node (node (node (node (lf 1335429) (lf 11543830572) (lf 127550328864838) (lf 1335429)) (node (lf 15637815463) (lf 8412724198492798189612) (lf 15637815463) (lf 15637815463)) (node (lf 5167996941) (lf 125357748158536) (lf 5167996941) (lf 5167996941)) (node (lf 16040706222) (lf 1103496269726875696) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046280383705464964) (lf 13422911560) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1026919679543509044) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1008926171754922074) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936684220) (lf 5534689829625983565832) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 116558232961156) (lf 98959939239964) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814629402) (lf 900825483422728250) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224362949183415074970) (lf 1130488178260787212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178801) (lf 6272586616372495335436) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 117654858416156) (lf 12819095703) (lf 12819095703)) (node (lf 56630151028807) (lf 8265060184905422045248) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099005867797004452) (lf 1130517866014703642) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457383) (lf 8560289131788860375062) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 7896026217641687826484) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1008918473831350348) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1035945571099918422) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 12214288438) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653250196) (lf 136354475212896) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293443) (lf 8191029983444245594120) (lf 3293443) (lf 3293443))) (node (node (lf 963870385950048390) (lf 100062672109596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251527134608856825886) (lf 13422362682) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424664121374) (lf 1103512759985618956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 675621313871790100) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207314882576) (lf 125352782102556) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108013067185963174) (lf 1103496268921569316) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3449251) (lf 855775194571587622) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 105557411708935) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 9150449850652492824628) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395977) (lf 9150548947436481200212) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 16442392646) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 15301927012) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856932) (lf 900819989488533558) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951382) (lf 1130480481410842632) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 882780298453483528) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 954868679756480540) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 117654858416186) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 134700107235348) (lf 6510338129) (lf 6510338129)) (node (lf 3162439) (lf 8191210134026410508308) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 94565114003500) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455598217) (lf 9150620994035402981440) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 137999849930790) (lf 15638241481) (lf 15638241481)) (node (lf 94567328481308) (lf 936845484885590064) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 221195) (lf 963875882433953856) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8043735278220454035508) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 8412724221582542372950) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161192) (lf 138002668650576) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 9329164394) (lf 14161191059) (lf 14161191059)) (node (lf 12819292311) (lf 9150566945342316298294) (lf 12819292311) (lf 12819292311)) (node (lf 8120901717) (lf 1130511267736879112) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 5534689831825006821388) (lf 3490077) (lf 3490077))) (node (node (lf 1946329101) (lf 1008918473160097820) (lf 1946329101) (lf 1946329101)) (node (lf 125907840344261) (lf 126452293746746) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 1130514567211335702) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 792716003695263766) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 918828890439909420) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 954873080621727816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 630829) (lf 1130514568553513002) (lf 630829) (lf 630829)) (node (lf 123151744991239) (lf 1044939574134636606) (lf 123151744991239) (lf 123151744991239)))))) (node (node (node (node (node (lf 548869) (lf 136348502523932) (lf 999906875724578884) (lf 548869)) (node (lf 10847144912193109417990) (lf 954857686116761644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 963880279876485192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076833839) (lf 1103509463463952426) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1400971) (lf 105562445267008) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8265105214304626065460) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 1035945569153761366) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284712) (lf 1130534362313244752) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 1106046) (lf 1220629) (lf 1220629)) (node (lf 1499317) (lf 1026920777712959542) (lf 1499317) (lf 1499317)) (node (lf 1794139) (lf 1103496267042521096) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 6493920523659648335884) (lf 3227941) (lf 3227941))) (node (node (lf 516127) (lf 112158642372636) (lf 516127) (lf 516127)) (node (lf 125908377247941) (lf 7527172407557188288576) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1103509462121775126) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 882787995034877974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 94567329153068) (lf 999913472794493008) (lf 1597575)) (node (lf 11879620745) (lf 125355869110316) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 136352864600136) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1103509463866605616) (lf 811059) (lf 811059))) (node (node (lf 253959) (lf 13691314252) (lf 253959) (lf 253959)) (node (lf 8781505959783715651750) (lf 12080627764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 119855224012890) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884026638398) (lf 7674512142180183867400) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1237015) (lf 1008905279020367900) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1008911876090232890) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1103478675124649996) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 8560081960708442816524) (lf 3375413) (lf 3375413))) (node (node (lf 6509813789) (lf 14630469660) (lf 6509813789) (lf 6509813789)) (node (lf 98531217821732469624815622) (lf 9150503900445091135552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616103) (lf 1130496975964553252) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178861) (lf 84668301492250) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630814725) (lf 98965107228724) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 819754096684089396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 125358016593996) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 138001863196740) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 1035947767908483083) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 8265006136212335362102) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470535) (lf 125352782151780) (lf 52232641470535) (lf 52232641470535)) (node (lf 3457285) (lf 7453232278088559411208) (lf 3457285) (lf 3457285))) (node (node (lf 5972877333) (lf 109955995090972) (lf 5972877333) (lf 5972877333)) (node (lf 864796144030826654) (lf 1026932871938015290) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 1130494775867523092) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 7010456383720266088468) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 1032220) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 119859653066816) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 1103509463061299236) (lf 57731273498697) (lf 57731273498697)) (node (lf 3219847) (lf 999890383050162214) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 119856096297018) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8412616116499787612212) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 9150593983432754987092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 138004279394374) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 126453166194790) (lf 11879456909) (lf 11879456909)) (node (lf 12685058197) (lf 8043735279319965663286) (lf 12685058197) (lf 12685058197)) (node (lf 53332287348809) (lf 1130488177992351752) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 74772696842248) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 105560230330396) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 119853881704506) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 1130488178931875862) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457353) (lf 999880487445512212) (lf 3457353) (lf 3457353))) (node (node (lf 15369281699) (lf 105564659515436) (lf 15369281699) (lf 15369281699)) (node (lf 1044949476249731208) (lf 136352327729216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960491) (lf 137999850078246) (lf 7449960491) (lf 7449960491)) (node (lf 9328607260) (lf 1071953475720118320) (lf 9328607260) (lf 9328607260))))) (node (node (node (node (lf 286739) (lf 819749699509993516) (lf 1044942872669519940) (lf 286739)) (node (lf 12282355879) (lf 8265105209906579554348) (lf 12282355879) (lf 12282355879)) (node (lf 981897982089117834) (lf 8412724213885960978504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438291503) (lf 1130507971886301232) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 80999653353768227677749252) (lf 105562445430848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 119858847760436) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 1117010363385987158) (lf 14430150867) (lf 14430150867)) (node (lf 2056381) (lf 138004682096728) (lf 2056381) (lf 2056381))) (node (node (lf 3557007381) (lf 94561892663324) (lf 3557007381) (lf 3557007381)) (node (lf 2039989) (lf 126456051843126) (lf 2039989) (lf 2039989)) (node (lf 1558297154224275482) (lf 1103503963624030216) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 7674512144379207122956) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 116555346771996) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 8265042170506912530496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 1130494776270176282) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 999881586957139990) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 918833289090400308) (lf 1071978764487606360) (lf 1335443)) (node (lf 1450121) (lf 94566456573996) (lf 1450121) (lf 1450121)) (node (lf 990906280989769868) (lf 9150539935839179931724) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056437) (lf 1130511271360757822) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381430828) (lf 954863182198292534) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330785989) (lf 1026943867457142880) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162371) (lf 6124994647185017716744) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 98964502642716) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956087) (lf 12885426234) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034775) (lf 137998105100300) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 999876089399148556) (lf 3506485) (lf 3506485))) (node (node (lf 532509) (lf 1035951066443415580) (lf 532509) (lf 532509)) (node (lf 44535120453701) (lf 8412670166292385923136) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798918) (lf 1130507971080994852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3482023) (lf 8560054952304818077732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 918834388602028086) (lf 11074084997) (lf 11074084997)) (node (lf 94569476931722) (lf 12080070708) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040730831) (lf 1035940072937799756) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 1130525565414785092) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 119855828156506) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 136354877866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 765686709349597192) (lf 3178761) (lf 3178761))) (node (node (lf 172041) (lf 123151745237020) (lf 172041) (lf 172041)) (node (lf 175926223028272) (lf 112158642372666) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973726) (lf 1130507970007253012) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375425) (lf 747678907909849108) (lf 3375425) (lf 3375425))) (node (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 123158187999296) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621361843598311496) (lf 1130496976098770982) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3408255) (lf 8560289140584953397286) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122313) (lf 1105978) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 7896125296833490157620) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085556937) (lf 1026937271729553492) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 134703731114058) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 15436177510) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 8412679167994082541622) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401673) (lf 1130494775062216712) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 936823495189987336) (lf 3326223) (lf 3326223))) (node (node (lf 86871821664394) (lf 963880277192015900) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342723) (lf 1117015860944044090) (lf 112713432342723) (lf 112713432342723)) (node (lf 140752589668560) (lf 1130496975025029142) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342667) (lf 1044916484390453268) (lf 3342667) (lf 3342667))) (node (node (lf 15369347237) (lf 900814490588217388) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1130531060959739942) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223064092) (lf 104459510792254) (lf 109960223064092) (lf 109960223064092))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 999913472794427462) (lf 1106053)) (node (lf 1368229) (lf 963864886713696300) (lf 1368229) (lf 1368229)) (node (lf 44535388921869) (lf 1008916276150272072) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040902862) (lf 138000521019440) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552835717) (lf 1008916276754251848) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1026919678201331764) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8486511200076538052698) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 1103512766159634536) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283283) (lf 11543085084) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 100064014712886) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1103512759717183496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 8781316788803793485836) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 981902372551442460) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 900825487046672448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425509) (lf 1130511268944838682) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490145) (lf 999881586957287446) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 1026919680147488820) (lf 1089541) (lf 1089541)) (node (lf 1044931881714614408) (lf 819754092120686644) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465227) (lf 9150548943038434689100) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 1130517868430622782) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 1026920777309962294) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 9150621011627589025888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227907) (lf 675614715594063880) (lf 3227907) (lf 3227907))) (node (node (lf 118209782145171) (lf 981884780365135900) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216672815) (lf 963880277192015930) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 134699570364428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 7010438369321756573716) (lf 3424567) (lf 3424567))) (node (node (lf 532497) (lf 125351439925276) (lf 532497) (lf 532497)) (node (lf 48933703852103) (lf 954868682575216704) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996386) (lf 137999715713060) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375481) (lf 999889283538681892) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 12214919222) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 8265006135112823734324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978771065200842) (lf 13691240524) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523817079) (lf 138002265882694) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 123154363039840) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1032298) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 7674701293364533772296) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 8456192028) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 14227767354) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130514567077117972) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 855765297758978068) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 100067101294636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485877828) (lf 125357211287616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 1130507971215212582) (lf 15638257865) (lf 15638257865)) (node (lf 105562176487435) (lf 93464394514474) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 13490069641) (lf 136348770959418) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580123788) (lf 112162266251316) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8265082710607389065360) (lf 14228111444) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1117028512710705334) (lf 1130531063375659082) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10134659219) (lf 868359) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 963870384271835190) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 1103486371437723656) (lf 6510288981) (lf 6510288981)) (node (lf 3195163) (lf 1044909887320686600) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 13422362652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 125352782102586) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 1103489670912180246) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 747680006213517334) (lf 3342673) (lf 3342673))) (node (node (lf 125906229502117) (lf 918828889097732140) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 954873079279550536) (lf 58829979639883) (lf 58829979639883)) (node (lf 876589) (lf 1130507971483648042) (lf 876589) (lf 876589)) (node (lf 117656804573212) (lf 936853182003937342) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 130849266401350) (lf 1597573)) (node (lf 1368201) (lf 1008900881645305900) (lf 1368201) (lf 1368201)) (node (lf 114912724082885) (lf 9150611991234194735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 1130517867491098672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918828891648401546) (lf 1117002667811340360) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452267) (lf 126455917625396) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 125358956118106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438225983) (lf 5682263782215928414216) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 116560313360530) (lf 864790088797028380) (lf 116560313360530) (lf 116560313360530)) (node (lf 1414164371814563866) (lf 918839882200645690) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956382669815962) (lf 1103472078054785036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211569) (lf 693631314334793740) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 14362001436) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 8412634137495366893632) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 1130525562596212762) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178857) (lf 738675007189975066) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630585349) (lf 12080021515) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488291) (lf 8043600170231632674868) (lf 32438747488291) (lf 32438747488291)) (node (lf 5302214727) (lf 123158993305676) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1103509464806129726) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 14362402902) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 1116992771199549494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 15033417824) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 8559964864919107715080) (lf 3318163) (lf 3318163))) (node (node (lf 963870386419851398) (lf 12214255644) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 96114251522628260181950494) (lf 109959619084346) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658223678075989245982) (lf 1130534357749841932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 8191029990041315360788) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 15435874332) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 963875881829974080) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787996326) (lf 1130517866685792292) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473785) (lf 8560145025396877279270) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 105562444922938) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 864790092957876276) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 963886876946251860) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 16845045830) (lf 8523800679) (lf 8523800679))) (node (node (lf 401425) (lf 15301640203) (lf 401425) (lf 401425)) (node (lf 169328347856916) (lf 8265060179407863906358) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287348821) (lf 1103463281693196296) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 7674728314962298044424) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 963875879145439260) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 117656200593466) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 1103509461987557396) (lf 6510288977) (lf 6510288977)) (node (lf 3211591) (lf 882786895523250196) (lf 3211591) (lf 3211591))) (node (node (lf 55528894275589) (lf 11543199788) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595131529) (lf 1035933475868033088) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 1130514568285077542) (lf 16712016073) (lf 16712016073)) (node (lf 98965106622492) (lf 96762929397808) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 352267) (lf 981890277923356679) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8265096207105371308084) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 123159664394326) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 206716307161176) (lf 1103503968455868496) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (node (lf 12282290327) (lf 981884782781349942) (lf 12282290327) (lf 12282290327)) (node (lf 66526963769417) (lf 134699301781512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 5682263784414951669772) (lf 3178785) (lf 3178785))) (node (node (lf 1279038238836817932) (lf 1026932871938015260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 868410) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 1103496267982045206) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 855766397270605846) (lf 3490133) (lf 3490133))) (node (node (lf 56628540137507) (lf 7896161321232462676012) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 8043744296414825070664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1639368545190641708) (lf 1130517867088445482) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 9329000476) (lf 8560289153779092930622) (lf 9329000476) (lf 9329000476)))))))
set_option maxRecDepth 524288 in
private def p31323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b41338e0d050e01fc03281a11d2a429c05786e90d721c3c48a82eb219d434615e8e2d01b208bc68c50cf86a20d0215ec26d1b9a37cc0e090ad01060904129868f055209cc14e8251005e166c6d1807d057a432e06f8576857b0a74856808304a2009415e8435214e03340d08e948aef0a0403280af215e1ba41a586b906821c3c175820284db42b4120825304d209b47068e2d00fe09fc2bb81810342067474a8d8b214e018c06f80af0dd21ae438790cb1be642bc866c91506960bac1a050cb8aee0604856824104d2383403f826d1c5a09fc0d08e95214e06746c5806301be02bc37286b10e3a094c156834b21930bec1a050c785421aee17d83488aef15dc1148d188aef42fc06186bb0aed4176156905d040543163e2870aa17f0d241848344a15b42b405d90c4a15b090451a868f215a09e4862819d1b16052485f50c5848228d4861c297217142fe1138d18a1730d441a250ad9a7e090451a80d320860a5c03d82530d1209941288dcd005e00cc021859b1b4605ec04786d90d621bd48568345019206840ce840f1d2a362c73c80f30a1605aa856c24106a228d6347827704f6021c14e9054857b090434780b1016a02dc1a282bd146a09dc850c27b20ab073c1284a35848202d405b8345057a38b41a590a5017202c41298689012a03a4072840b1d0e346473c904305f601840408df3050242aa50cc4110d12108c2108e6b1caa3a1c033843906ae0ebc4e98e9508a215442aa8557097e415250bc7c50eb9274e21c8067031e02bc37286e90d621ae43b8876108c214bc1d149138dee209e3e386e6904b02bc85686fe8483090471686f386a20d0417e8d8b045e052468c42419426383412082551b9a095c69f8055010608a468c8099214a1aee17e81491b15166e0cc909e8aef053c0a48d651b1603dc09c424184821a2450c4241a086284c706807f1226209441389e1145e090450b85770696428405b80cb052e1aec716457786820bf45098e0d1226285c1a08a2f13c2410c2cd8a271b161bcc1858307091228d44e9865b02e20b142bb87b70f9a1ec250bc6410c6e06840ce8e951b16285c73550a19426383448983510696284c70689e1145e0904412904300fe38b485f81a11d2a429c06f90ae942f13742668a169427021c85c4913a1420d2c5098913208601fc86080b7017a032c13e82a1052e37cc71680650d75430617e8348a177108420550a1a176284e48990430d12362c5098e9521820d14065829d0aaa383425f86f38de603bc07990a0a183362c031891320860d2c86080b7017a032c13e8297053a38b4706807f0d75430648990bf86120d22379c06306820d14175827d054204cc6f986f3038e080c854c6bf0e21284e29b852d0b36289c320863709ba17cc50949138c8218dc05a80bb034206740cc8e951b4614dc85484dd12251e963e487a4a17b1c4405786bf0dd942ee17e8340a1671a2485950b9853a093285bc689216302140b9504383021a240c181851b46362c04290b2814f02a40538915838e080a2cdc68920860d041a590a50b3602f406380cb04fa0a8414b829d1be638b47068065038e01fc85880a5055a1c743588715048642d46d1816502b2245285ac68902e542ce07f8176a1630d2c35d50af855a02bc38e90ad8f8a1b92855c0e3055a1c7435886e5015e10e473546bb8d12037c156871d0e461ac435d86e50e0202bc8538e950aa2155c0de90a902e6368a2cdd043214a1a2431f862f069202ec06481a103323a548558e79081e0d742cd822b0b3d42ae6d190a90d12142c48a50a982f205ec6b28d3f00a60262853c4451cd5429605a80b70691428e81f867aa143427c6d1504385fa410a84fc689010a05da821ce8f0c8218dc6c584d9142a131473543438cae410a1a0c343018e0d0239dc65106f614ac25a46cb8d961cea83ed07d0e7915ce2b985c0a13b129c84dc77f0cfe1b2636487c0a1334204366c6cd0f95425e18e86290a1d425632c85c90cf5424e3bf82c50d921cbc16f50918cae1a92847c2df211b1ee4845c7c90e511b3636687b70cfd422631482dea10f195c33f508583a200d2841c6cd0e9d1df63be84a6a103198c35247338f9a1cca83fc7cb20fb1f34393507b85860b7a83cc12f05e51df63de877c8f0f1f343c346c58d8a1cdc17950778ef21e0e3e687828e571ef43955075805e00c42c250738cd213ac838c12f099d41be14d824a8f2b18e431886a90d0d11fe2b087bb0f7a1e5223ac475017211fa836c64f0b3541ae331832f05e141a6270906789061292832c0f70235418e62a85c5189941868308eef07723b9a830c3cf1de60ef4772505f8562417638587c50e39416e192869c879f0f3c1db8eea83a702fc062803483a307440e9864a9ecf1154066449f81fa127a79fcf6d1e7e13147b350598a5210ca82bc44d08f941561d184610eba414e3e2877089b7136c31d84d4a0a315942b1869ca09f34142858d10a097194c0f885a08a9f02241ae904a8a9b153c064854ca09b01a407583dd00f1412e20f844b080d412632e85030cfd1e6e3e4879aa08f190431990458a521a722bbc5770c55410e33e90418d4640fe3db903d8f9a1f2a0b8c65b09e219fa082c10502e140ee32e867ea073124c24a8034a06f40dc2fb81f1154140de0f781f1139d40d6165832b063540ce0ea829b0429) (ReplayFast.packedGroup 6 0x33ba88fcd6d00c6110c0408285010e0a74126825104a600bc2cd8d8f0316181606f90f284b3067488f8258855f377c2d68e5684b344c40ce90f90482028414286f321b2450412c9149055e377c8888ddd088e45143028603228d453e8758092a29b1f1c36d51478d1232ac5c2823d02ca43ca302c6f3014245141208ddd0b4a18146f7514581c6035450dcde32176348a302c2410de61a246ee844722220284142860505621c7435891471949181612a822b1b490abe12086f3033a43e489882592292450486c82410b5a071c03280a1050a395c8a282af048216b405086890c0a180c8a790bb146a34bc50d89e101aa45328a7c0a10d12396c6558b8501c645360b28576a28b09042d685a71cce0284142825504ae36dc697822d2176396c86b843d228a180c11e8b84a28b071c0328689194a2dfc8a281650d6202bc38e86e9056a1ae41a5870f0682452e175891484b3067487c91310de6090412c91499b1e450e2d68d9884b309048a085ef0886067487c90d92262028414286f3228644446ee85a506b637bc12c80df05621c7435887690802451e3728715048a091c0e181651b4a02bc11680db19dd450e1209141033a43e486c80a104b2450a8a2c6e50e2a02bc0b28248a287071c03285ef050a0abe12287150e2e1ac435a871d0e1a2454175834106960aba8a0d13104821bcc6e7913f8b5a37ea6d9c2eb1b6544f6122870d0f8e1c5a871d0e30e1d01566d28055227144ee03290b2a27303a404c5131814244c412c9138a1ab43546665139a27244c403f86f3222218dc31f85c1033a43e412080a1050a44ec6c781c721661c2c38686b10d6a1c7438b82450bde366c85d8d9d01c6444a89dc6f30c6e18fc2e0912aa27328d489886f30c6e18fc2e0819d21f2028412090a504ae44ac68e5137830605ec0578091226b1b943e286d8a2670efc7015131833a447c37986370c7e17040ce90f922563642897c0d504be0ac2896c08300960262895c68919422dec0b089bea25300e435f8073040a1b3c00986b10eba0e9285dc44b2175449e22184471cad43763b286c3815e1b0c37746bf8e161c4435886bf0d9e1d8c86e51258d72448e37480aea243067488fc29d2181447686b82850d1243646c88dfb19e2111c6508b7b02ca446e05786e50dd21ac435c86cf0ec2437686e8072a2331ed43b0511784d2093288ac7110f261d8a889cccd16f608f4158511180ca019c6ee510780fe0a143449107087a33346508b7b047a0ac438e86b10dca1c2c05790b302ca363a883c6891bc6396c85984470e221afc3b183a507520d6c25f8e6d08a21552882c20521ef06fc12850b3838e0812050c6f3048242cc050819d220e43dc882510f8982388a886c44d21f6019434490bb1c36442e2aa84bf1c2e44262d6835b075542ee04186892175028685980a1220b036467a40a18de60904050910721ef374c6fa81c721f60a3c032868f0c7e18dc11a82290b7238a413985a7040a1c3c35c87a91456184486ac23d16f502866b990b3019e028486a824121f61bcc6e9828f018e03240d081991c4a364c07980e101b2387c67a90f7045238a42d3804b010601943478dab0382081438687110d6a1afc3598763220a00cc1aa8251002a09cc023809d084e384a882c689081e386c70b910186b613341d550b3a1aa020c12090fb0de6374c14780652166031c0c0819d0332364c03e80af0dd21ae438790f71c52169c10281bf038e09446fa50b3a1aa020c3798dd3048244148838df5038e0a3c032910121f60a3c032870f0d721ba485980aea20f0a7485f510580fa01fc6c98df5213e0a74881c02f04a143de11a90f6a1fb01941018915037e37d414e8250a1ab090487d86f31ba60a3c0328a351a52284c03d8df521aa43fc88190fd015e0d2405e90b3830606146c990b31ae5440e0e3828f00ca1ba435c870f220308142d68e16a1ff034c69450d58de6374c51a8a131bea071c694824121f60a3c03282eb04061c3c35c86e921aa43f603d818121f943566e98a35142637d40e3828f00ca0bac101870f0d721ba4694807b21f6435487ec0d3015d43ee2238e16a1ab435487c81831b2543e604290b2a1ab060485b90d48de70a843798181217d436e85b8d9ca14b28ac87c8a2c8de7090485286f321b543e63018a32a1e702bc37286b10e3a0ac286dc2a105f6087c1a08349069606840ce90f321ee436c68d814919b943de67a90f5829235ca86dc07f04ae035486d50f3889243c62238e62a14b1bcc51a8a130542090417d90a5069143be07780f30b363642870d0e1087a3422876c08f055a43ae36d90e98f8e1c7a379c2170de5439e5f48be10c062f6a872c6f121c71ed437450e1850a435c85747258d7e1c9286fc18b031e361286ec0070749436e14290af00c6019c6bd50d980fa01fc6c850d781c6036c68450d59b26062c6b950d39b22062c6b746f385421bcc036863f0c6e0bec10a82210b6d42b62668132a14b06640ce81a1030237d46c88d6f1c0a0a1403e80630892037c05786e50d621c7414282fb1b670d041a582b48df31eac37c46f3803a1a3c1508083219209cc10590a5013109b66d98ceb076a36da120c68f048242b4041826d057a0a84379827321930754128504386a2432215ed04305794346175834b20b90af66f982bd1c5a0a5c86890b90482)) (q (ReplayFast.packedGroup 6 0x8941a94aa38c5e18fc6c6830d04aa2a8c6c981dd198e08c42ce4315862a29061998cd6862b43e418a83290d1e190c31b868b22ea0cb45208217044a0c141a98acc94832904183830d1599290687c868f0c5e18fc345917714822b341888b1522f20774583859d04620d4a8bcc6370c820b7439887570f8605c426c8af2a2ef18bc321863f0c6e0c1418482210b3a17ec5ea51758c5e190c31f8637162e0c1410b82210b3a17ec663516d863a0c7c16582c5044f45b411390cb19ce45ce11782291b2609546c6422784a633e411391531a55089e12d82571b5e089c707516da2da45c66ca90f9029235d287cc19721f105ce042868902e605d405a801b013145be042868901f205d28b6d169219645ac1a2819d0292359a8b5c309061a29028b4c2a522cf0a5c050516585960ccc18e5163854a4586227861c8f971f343e59090a2bf36442f78d9aa09f413c673515d88aa18728adc44f0199369e13f82811b9d08b68888dcf1bf6081c10185a9038238241168da6a1df168c30c50ad80c638146fd90ef032642b28acc35b002943060ce90c0a2a703948965145a28a0a9485f9147819218728a2c2a9014145060c281831acd44fe0c08183030a364487c8d6ea23f091405788270e2d1b4e36991471a49444e0a48d7a8aef021c14e824d04a2094c0df8576a1cb1a242059157082200e404850d5838e16b410450a580ca245489f82069b9302bc6d9d0e3122928d63da870e8da7097c12b8da684db1ed436942598bde377a099c063015e439409940a18de6090431f86370142096451a826d1bbe35b48a285c11bba36cc6e7807f088e018c1428185228237bc2d290d521e51ea605786b18dca166e358871d056909b62cd8a3504b2090405086f30c7e18dc136822b045216e43d48d7d029234123d4c2290456076403282850d120ca43d48e671b9242940f58cd111da32845bd8a9f0c1243cc162816505ba41f418e50d78f9a1cf26e4ce671b663722733c5a70b5a399a6e4d0d519e21ad60a48d6e84db28d405086f304821a3c31f863704da16e435a8dbb1b9236cc2d382731b4e435485246b58c7e18bc2ce82370d1e1ad46d982730112429412a825f1bf6349470485ad01ca012c661809d0b1e108c6fc4db381121a2414e82510066103c06490be8d6b07040328285055e1ad4102870b0d621c7406f82b08d6b094c12a8a131bf909b611a859b146a090405082850de618fc31b85c10d6a36ec6db8ceb0f52111c2d6826d1b7e0eec61085dd0be6330a136cceb1b6e019434490bb0a9e348413691288d6b09040508a3500ca0a1437981c10d6a341415791271cae036c10286bf0d730efc73846b58482028412c8a350d6a1ae42d68db28d7302843d481c10de618dc31f85c100ca090414286b9040936ce680814d1cbd1ea606d80d521ae42ec66e46b98e161ac438e81490482028414282b12226094c5098cf08d6b019414286891afa35a46728d7b0382036c22385ad040a1afc1dd83b51b02153c6bc459b8de6028412c8a350b361ae431b82410c7e17043d486b5223d1ea637986370c7e09040508a350b36096435c85c10d6a45448a98e668d7309046d986b91bfa377c043829d049a09441a28253037e06040d0819901be39cc6cd844900fa15da35cc06306820bac12082850c7e18dc2e09159053a373c6fd84470b5a081c38786b90f5218428acc6890112190431b83450192068420784dd006609448ad8dce9b671a246be8d6f01120a74128834500660324207459b946a09643448db30b3635f46b7808922b9166e6d98a3504b2028437982410d1218fc31b9159011217042cd8dcf22bb0a741288033081e0c2406483488b371a240448063050a0c248ae80cb053a103c6fd803106aa111c2d680df030a166c586812f07561d8486c9124a2bb1a2404486410c6e0d2406481a1081e1374019825122b737ec70285ad099a321a8accdfd1bbe021c14e824d04a2094c01781bf0b360c2406f81851b360d2403e81a10aee112473951538b5a33326d9c07f04b2028437982410c7e18dc35a85b9223e454c8a8818501be36cc2238e66a2af1a24044840b1a5e108472d511f9bde37742d28ccc8d6b096437986b5228235b2866c4471bb91ad605080df045601fc12c8241050a1ad412a8d69030a36dc2238db2946b028406f8241146a17bc8ab911f0886020405082850de636cc0c0818b0d6a0954866822b216e3632866c63f0c6e16e466685a7216e368235ac1c700ca091438a87170d621ad438e870d219a0ab26d9c065050a02bc37286e90d621ae438e870f1b662452869d08d0cf928d68ab911f00ca0904221808101420a1451a8a1301be061405786e90d721c3c0a48cf1046a08a47048da70b4e070410250cb833242da51ad11f00ca0904221808104b20284142868f04a628d4139822919e2036c8798181216e434a51aca350106094c8ab911f0482110c04080a1053a09440df81852195455e88f82410886020412c80a10de6455c6b78087053a09341288253005e06fc2cd80df1ace060c2bb515781020a142f781c722a608d41158ce51ad2036c12a824522ab1c5c87482b0a2a718fc31b85b91b1245462d38ccca28f09546905131a11e19f288fc2410de6028412c911f1b9e35b4031844301020a1406f818521e609546d282292261450611a91318292) (ReplayFast.packedGroup 6 0x1c443c986ed015e111c8894d89851a08142d382311b110cee0a4819f1ada1b840d08d75051a03240638061067608142d186211b161d1e2d68d7a8dc3031c05d81bf038e09446b7433b80c205240cf81a11aea46546b38d6d01b20cec146870b0f8a1c7437082b523191b860cf814901b246546b3807d1ada06846ba828d0302018438887930dda02bc38787b50e8e1c6437080c9018e466c6b781c7062e0cf41248609232d466e8ca819f1ace01f406c80c70176093413382532356346a19dc07d051a060406480c701761a248cd87110e1e1e4c3da86ed0e8e02bc19d83171ade0944019840f1afa110c8cb47a9851e018406d87a8a3730324063861ca36f180405047b38f921ecc31551b5838e0c5c1298242a3331a248cc832b065e2daa562c689158a2f2c1998b24a3670c5c19d51b184da1c82442c0c7017606fc0e38884a35f12fc2ab854ca35700e48d551ad8b4618828d5c17b011d46a670682651b99469e3108e2ca34b0a2413f8e0ea32b05248ca51a3852238328d0c34d0569467e1da83a4a33b1574233519b818e02ec48a820321ee35ba853c449214d438e8718206a3331a2457f832d1565465e30e8d8aa32b43e48b7814f1a81464e1338d1aa32311146bd518f888202ba8c6ce0f05da35ca4f2c9e51659209e00a80af104e1aca38dc7930e3541566d58df5010e41528c5c2fd219d46268c48da284cb073c1325189862e38328c3c40f1c351d2e0c6807d0e951d6e3da875aa30b0a4c6e751838e9a1d92133c08304ce09328c0c2990c391d2e19d81690e961e4c37d5135a26a02ba489c0af122605a2829c0af08ce414c372517f9bea0c5c707517d810e2f92132c08704ca093a8bdcb0f066633428bcc63f0c6e16f28bbc26d0db945d6244852f0a1d45ce0cc82970689451603f8242a27b28bc05750c9865a0d3a85ac29304a142763e790838f921cfa371c74d0dc51b0e361877697cb075414d8250962f043c089898e8d7b1e4c35e4acd9b0a1a7c6c54825904a06f2517c7ab0dd5277624284fd21391b26364877e93ab195c33e47898f921e223ddc7bd0f75206e37680ae8f0b365487c8d748ef71e143cc87d28e7b1f243bd459b82860b7a107c2c505bd05ce34481730b36420c40d873d21f2083c7078d7500c6037c0c289dd018e03240cd8e3d13aa37dc12890c90066375c20782811c66020422090f293ab275430e8e4293ab11244ea49dd903642d24eac27f00fe1812442c2511bed083e87c868f0d162754442881b0d1e190c31b8305041e432410b830904e627724eac81b0d1e190c31b834b13ba2794182820f162d1cf68418d950e7a27544f2c34b159a45cc5c049d58d161a3c2cd90831b2a1cf4442c35321951cf639e859b1b26420c6ca828302e60bac1078d8f00ca0c244ea829f1b46061c1a680df110a42bc2238d9893bb2774517832d13c927560328d9121b2071c89e89148e7b420c2cd81730e7a2f946c7473d9b2a206c86489d50e7a2774517832d0612279239ec68f0e7927566ca868f0e7a2752865cacd165927564ea89dc97cb166c841868f0d1607f41a98be490371a3c043808304ee206a5f2d0831b1e01942cd8d931b2a0a0c0b98187069a037c596888517ca0ab485783330e4210d43da870f040e18743068da2a107166c86591451b252c5e864873d842e09ca2cdc1730e7a45a42cd819922ea0d122cdc17322ea05cc39e9169068a06746b3822f0b351cf65bf873d1b2a420c1968cd68e7b2dfc321863721f2086c182873d159a0ae44eaca2f06662752566cacd06560ccc5f24acd962e0cb4566473d8c7e18bc11282310b3a43e4321863704360c146d78e4121061cf42c68b068e7b2dfc15482cb0e7a0c72841d17517c11cf61a790830e7945d615c8a2ca2e70cbc55d417382e62dfa8b6d08d05b92a8e12487190f6a1c3c47ed0b30477168c30b42278cc214cc352417382e645a41298a13217e43040cc8d6711fa36420b9c17304762a8c39e87cd0e9e089c70782251b5e0d3c8bc422782e608ec6ca8253062a37dc551873d0f9a1c9c12a822714830b1416e4173847605cc5204a59842e086c6d782551c1d05ce1758a5904a60c546fb90f91aea05cc12a8e0f045e052467c516ba2ae38ca18ac085062905ce04282531b5e089470781731a56095c6fb81cf049d29668b4819906912906175823b04a636545099169069236440ce8d6711fb45cc2cdc14919cd08ee520823a862b093c126802f018e427a11dcaa30e7a1f343db87270b3608ec1968a58847708ec194825311fa45d487c8d91062a2c560df824e94b318bc31f8b1506120c2c1838be517c6296432b867d05ba170c0ec859d22ed2c56317863f162e2b348b5831105ba2c540ec81dd0cae19f458385c30b39166e11d8329059a166a551d16d065208ec19082cd0596166e162831521f245d4196916b14b20c1c566431584a61a246c88087049e093400e8033039e075405b80cb04fa0a4c14f840f1b1a363c6c98da31b36097c03282030102110c68e8711013a1e4c20886ed0eda0ff41ac8d97084e367407180af066a335a11dc23b062a2a8c66b832d22f645cc10b822519ce363c6c9806101b624542cd870aa2f7363412a8d9322f318bc31f82310b3a45dc5668b0703ba45aa8bbc309060e29640ee8bd495470c54194868f0d160ccc1958be51546))) (q (q (ReplayFast.packedGroup 6 0x1adc3738015047e02ba8f8c50b00d64764346868923d60224229840b081e10441aa835d0866022c8f7827d054a476c88951ef8a1647ac8f6c4530c3947ae8f38e32a3d30a9430e5121a242478c6fb91e7854a4302890cdfd224238ca8ecc50b062e47646fd91e31cad4796074827aa3c7021c14f825100661a24229840ea3b30c5c0b29137888a142c03e80610d12476422c844f23be37f48e780890816036401c8411226e478613e861ca3bf113c8eec29f0c394766222850b00fa0cec346868923ae0224229840b081e1044019835506ba10cc04591d923b6473c14f8250a3b701f44e9c0dd0776274a8ecc27d0506033412880e71be9475e0308dfd1cda03640438be5053e09441dd8ddf039e0a346dd91bd815e00f48de51d59d2a13346c54c7b8c8218dc26e86891bee35bc7028e0d099a1a7c63d51d39a7242ec74051d19a7e42ec74351139c7a38dc695850b2225473e7028d251bfe142c85d8dfc8677036419d51cd9b16390c079831702d9472e7359127087a05ec8ab51c98dde02ba8e3c317232717bc1fc9192a38b36142858d7ca3871ed435b51c1a32e37dc1458e42959b436434491c116d605b40798acca383462418b8d6f1c0a1a7c266853ea37f02bc8dec6e50f8a1b3c03951bb8822102a6a4c1791a9146ae2088460a34f018401b8072a3471904296863709ba1a245b58b5f0a1613346be519f82e6457c6d1519b8bde10028cbc2892345461e37287c50d9e018452cc03f076a01ca19dc33b0436296287ac40f1bf9414e2ae905294b329648c38e0f033a43d28c3ca590192031c8c390fb0c3a38b24a3c17b128d461e52c91871c2d464e12385fd07f90fe614483170022004c0b683f90491461e8ca833b22fa436452c8df50512060403080af0dd21ed43b080c901761a248c98e290782465c1d2835506b6461a8cbc0c9018e168c2d291a6a327088419d51918782446e030911aa2d713340994a598d161a3c19d80c9018e1874379835322fa45ac52c8be9165e2f8411e8e0d1bee1a7c702819f0d6929668be834d14b237da8b5c33b22fa0324063861d0de63624345868f06a646540c0806123220d348b58d95011605ec13b8916a32343648578be9165e2f8430491891c8545ae064834d1c86464421e8443088e45aa8c8d195067645f486c818100c243ca893d1271cd610fc73c51438dca02ba889d0bb1c6543c6002807293b30d3418b89d89b1346941418df686770324063861d0675223686c8d91110b071c3ac46b1815e0d3435847a9862e2d821b5c4451c610cee1b5819d06761286250828f0522375a250cdf3051a390a19dc33b067b0554747433b81b20dac0ce833b232a0cf46f58e3d1b3e1284702831721e2128470281c7232a367c03e8181019202ec0308689015e1b9c37487c70f6a1c5c3b082490bde39cc2078e6306aa0d742d6919f1c9d12868ca8d9f00fa060406480c7017601843448251006606fc2078e7308861d642d68e62867b03641b5819d0302018434786890d1611246c48353067a223403e80af0dd21ed43b084a10f52375c6ef8dd30d3e444a3d4c7a90d161a3c0ce8353018e02ec34481bf0382221412890550d3e37f4889c34d0a162f2a3d4c4490302018403e80af0dd21ed438786e50f8a1c74345868f033a0d4c10182eb0f52031c05d8df71c1e093412982b08f531a7c3d4834d222646623d4c07d08921a245e587a92227142c70d488d8d161a3c1b5819d06a611248ca81811b1e36546c9869f069a22343d4433d86d606746c48449232a060403f833d1b1e36546c9834d0f51362622480d9232a060406480bb00c21a246c481731b1e444c86c915f015e103c37491491b320d541ae87b51b2e1d848cf5113a32a060406380bb00c2094413381bf1a3a01ec8a187589b13112406c818100c201f405786e90f6a1d8419e84a10dd61eac3c886e50f8a1b641b5819d018e02ec889869f1b12142c6fe824d04ce094c8d58d32a22701f406380bb1bee09341338253235634aa6c4c1810a7a1a240d889aa9af31a246fb8dfd0d3e142c65144a18192031c05d80610d12103c019835506ba09446fc8dcf0e8e37ea19ec44901b20604030807d015e1ba43da870f0dce1f1c3b587170dca1f1436c836b033a032405d86890c7e18dc250840b081e1704208833d06ba116485d8d891af234bc0bd90e49b1301f46ec8d23007e05ec0484d7980c235062d690b28e8f16b48cf433d86760dac345868d0ada02ec34480c9033a11240c0806100fa02bc37387c70e2e1dac37587ab0e92128420584110dca1f143b886d90e8e1a7c18b833d16fa2dc40da855d21ca16b46f147479c6e38c42ae83bb08c1128603e84490dc2375c4428e330a1617bc25046e18d3e0c5c2f38b8086d70cec0a491950302031c0308d671ada361403e86e123220dac6b791b91b160a3c3a3875901b603448c98d728eb342f4102436b829203240639197029235b4143833b1b0a464437091951ace01f40c0806106d635f428585ef01b202bc37387c70e2e1dac250c2450bfa0ffa1b5c6e1232a359c03e80c901760184344840b081e35ec2088031003e0d541ae85ad1af200fc1da83a50eba1d7c3e287c70eb21acc1b58015094203c408e8d40867705240cf8d6d034235d406480c70676465c1a68d730dc246546b3807d051a03640c080611b12) (ReplayFast.packedGroup 6 0x1a24065840b081e10441aa835d23b64712378c6f106760d2417590ad218235ba309c23f01120084853818f00fa01843448613019609f4207835d143245f414a8dfb1bf237d401f83b501b646fa50cc23f0c26032c13e8a190526461c8ffc0db01ba47be8f790bb1c3d461e0108689047e0224207835d214e063c03e8061015e1b943e286cf23fe29660308e6b14b2395250cc23f01121a2430980cb081e0d54205841104fa00846fd8e0d23b6286406891ce8c2708fc01090a7031e01f403086892402184c8be8dfb232e02bc902854f230e37e2902d17d1bfe0eec853807d031e01848cb80af0dca1f143b88e0d0d3e335c901c5f508c54806044833b019e036c06880dd239e094401280cd0896387c1338d348c27008419484a1047e429c0c7807d00c202bc37287c50db2184c8ffc69f23fb271c0b08b84a3f700e404951f98b5a446a50cc69f0042429c03e818f0652128403080af0dda1e4c3d68dfb1b9e18562d686148c27022403e833b0d123834126825104a600cc0e7840d1b9a104450c803d012634fa11fc50b047e47e428586131bfa008404f46e1897e04fa309c021214e01f40c7823f04fa018428582931c36036c309423f8042142c73c86e11bfa0a2c853818f00fa018411f80d9015d08fe010850b1cf21b846fe828b06761ba43da870f013e38cc1a482eb02c608fc6ef51f79cf218fc31b91f68dc300842858e79214e063c03e86e101b6034470d82671a6547e68b48e32a3ef17041578b7c8c2702bc37687930f5a39e414e82931c66386c34f86130bee43ca8fac69f17092d662ae8b7095472d6412146e180c2021c5f282511bbe06fc14782af0eb1058e0308914813f1b8473c402180fa01843448021013e058c044845323c6103c7318e0506ba393c01f83b515463a0485d8d3901a247b413e8299054638946f58257038e090c03991f184da1c62551c07d00c2037421c861d04fa0a9471e818d237d058e04f802100fa01847398163089e47c413e829905460a9414f8e251bd638f470280db038e06348fa83f7154547d622791f380c244da8f8d16102c547ae06d843f2321058e04f8e7300fa018474080dd086e058c065827d05460a9414f8deb1c7a38140e3818d226d058e0b1861c910b10dc030835b1109479e030888587760e920b1c09f1ce63a0405f8e6306b60eec8f38e3d02c6381444290c121bd372648a90ef0d7d221619d83490776027c739835b086e01844428e73086e037403e80610ec21ed437480af050e37ac11fc303047d058e19d834905d60d1474080dd00fa01845f282511bd606fc0e78dc5007a01cc36787c50d5e00540b18dc8a3cf027c73183bb06b602fc21b80dd00fa01840c681671c0a0a2405786e90f6a1d84442d0ef0749059e0308be504a237ac0e7828d237a371204fc16708b2027c14f82a3053209f406580bd0a16063c010807d0d12479c20590bb083e103c1aa91c523de018430b85a323d622146ee51eb80c2111489291eaa3df036c0688d28a3d701843b0870f074a0ed48598dd8a38b063c03e8061239e37ec6fc80d1007211148e251e7853e0a8c14c827d019601846fe8e1b1bbe036c442515981b611142d49190910b071c30b85a30eb214e45c24167813e0a9413e80cb017a142c34481671c6238cc71b840b081e10441aa91da82cf027c151829904fa032c05e850b031e01f4344816722b2102c207841106aa0d7411d8884a38b0ed48df4885831e01f44428e1f1cb6392406d844523470ed488d4885831e01f403080dd0876476c4428ddca2b301847368ddf01ba10ec0e3913784761d625acc5f70491027e8b0861d0042027c285868d0c6e1a2c32084531cae47ac26e91c523461334298856d16b1027e8b0809e93a7021c128802522b1027e8f68167051244dc285818f004201f403091c51cda03cc06e843b015e1b9437387c50f8e1b3c3b886f70e2e05a430e8e6d01ba02fc05c8e57077610b404f824282cf142c0c7807d0d12059c4e9808908a6009c2075137a2c244da8f2cd3304ee476612b89d8a2b31a3c043824d04a203340e791e4a26f01ac01089d3051247b430e807d0a1639b406e818f00c210ec05786e90f6a1d8437387c70e2e1bdc37287c50ee21b3c035833b017e02e472b83bb085a090c04f816901de0044890c3a321e312fc09d442d80c243c204fc68d04a6448404c809f00ae10b2890ce6d08761a342178d33011a2d3c298846093a7142c0c7807d02ce478c89b8dfa82cf39b421d91d71cad00860b3802102923612010c16102ca01f4030802113a61164890827d05320a9414f91131bee0dac70780d10072095c89a808ea1eb009c06649d3804201f4346868921ea0224229840b081e10441aa835d0866022c890827d054a444c4e98e30a24347b487ac167047f05248e240218a161a2418b91d9004a008401380c3018a094487a416782ce059411f912123ce38f26e4ce8100fa10dc8ac8e05050e37228acce81086e01f4043824d0aee0ae4712512180fa0c5c702808717ca0a7c8f182511bd639cc0df81cf051a371401e912122c23a02890c06101ba10dc05786e70f8e1acc8ac8e62847f01ac8ec823f1c620a948f7423f80d64764285816702c2059403e80610d12111489091f108b2113c8b191131c66034401c80890816103c208835501221b7436d87b50f8e)) (q (ReplayFast.packedGroup 6 0x348637387c70d661b943e286d900fa01846dd8d2106b600e411fc23f011d47d6148807d031a018405786e90f6a1d846fe8dcf1bf647be19d80610d120d6c2d683ab110a12fc6ff844d0aa9476e01086f11cf2449c706808717ca0ca4250818d00fa018405786e50dd21f143da86cf0ec2445c73551d3897e04ca88bc35b222e471e1df8e8ea22f021c19d80610d120e8c03984bf007200f42aa8d3f1b9a032c88b51a98dd21ed43878e0d010e2f946f9832909420cec03091a9052607041288203004a00bc17582ed0272362a378c4550de24716151861c8de3033c88986f12357459c72b8dfb086e477c72d5167887e10e46fe91df1cd9444e141828d1ba51bc622a818d00fa018405786e90f6a1d8438786f11bf638bc882c29f235938be0308ddd1bf6021c14f91048de31a2419d84550aaa12fc030861306b60eac1d185a3077e188414f8e028c2737f48ef91d6819f11548c040218042033c3098e630de2444c7278e3d03063a54717828b088e01f403081c7223716b43ac4e4fa22601f40c683171c9d444e06880dd23a5393e74a828b1c9e398c223911b21eb2e143018b7ea187103420884628de300840678e950c26398c223808900fa38145f28deb051e16b487a86f11c7a063486150f5819e381430980db24020a4c71250c39c9e446c7314e4f8d12398c1da83bb1c9e153c740461381b2184a860c5ef062e2dfa721c5a516f12d662d68b7884cf0a4c1334613819e39cc3098b591c7938be6f590430de52d6601080a114370cec86146f180fa0cec030808717ca0a746f5825106920a3c0df82eb04061c443c986ed0d6b060c05746138042033c74a844300fa01840c68291015e1b9c3e386f70e2e1dac309917d238e3812309c021019e3a54221807d031a018414880af0dce1f1c38b8deb0c2638142f78317038e0922309c0cf00423a54221807d031a018414880af0c26389430ac087052243cc129824f039e09846e24613810e1b9c3e386b30dca1f1436c80cf00fa01841498267049a094469c8253037e00e41f8d1fb011e0fc411fc15f0029033e06c8613004208fc30a80cf04820a2c04490a7031e01f40308689015e1b9437487c50f6a1b643b887610d6a1bcc7078e31039a38dc3789112867f095c19f46b58042429c03e818f0c2608fc30a80cf04820a2c03080af0dd21ed43b086e50f8a1dc419d829514321ad450d833b14321a3434591c516b10736044806103991d1e1dd808900c21a243a346b586760a5450c807d031e0a2c0b086b51437410c71b46b5852a018405786e50f8a1bfc19d90c100c202bc37287c50ee21ba43da87610112073634483bb08ce118c297841107460d5420640cf831e01f418b80cf052a47fc06782950d69033e03680890676073406780db01a2037406691d108961a7c70f8a1b01ba0cec044806d019e03342258e5b01b6387c2d2821d1d09286e31f863716fa08742db41cd8512073435ad1f50d691d1e8f383a906aa14bc8d5840c8d6b429c1448061015e1ba43da87610dca1f143b886d91cd638b43a386b517091d1e044868923a23a1c378c25708960cfe8dd91fa839b47d419d8a19214e018405786eb0f561d2437487b50ec21b943e287710d9e01b47358e870d6a0eec19f82eb0de2168c10a81cd1b9a00f403946f18776446a30ac613047e008430a86f10e8e036c06880dd22260a5c8f74747804208fc30986150de2022434480cb081e0d741aa827d214e063c03e8061015e1ba43da876122ce008412080611c62375c3a38e2e8de3022434480cb081e0d741aa827d0c6e18fc2e08239214e063c03e806106520c5c15386f1015e034406e915723a21a7c5be85ad14351bc68fa86e90f6a1d8431b863f0b82429c0308df31cd6395437883b50a6e0e8a30ac0d90c260084721861521ea429c03e818f04820a2c03080af0dd21ed43878d410142375a87ac0a11c61185601090a700fa063c3098e4304820a2c03080af0dd21ed438787610dca1f143b8823f06761a343458a1921ea471430a8b598ada2d6230ac07d031e0a2c03080af02c218548c351c586761ad48d1d0b91c6143d687a8e5a8c2b1b943e286ff06761854860c55d2181461e19d912ba172375a30ac6ed0f261eb41458614a24b0bac1a44a1981121a2450c50f585160cec0308de31c6e071c2d6834905d60822860ce31068a0d2c0de4e43804208fc309818f00fa0c5c8fa8e42a15b0d7407384329c87390c06880dd23a1390e6f981c7051218dc344863f0b8202248538061015e1b9437386e90f8a1f1c3da86cf0ee21c5c3b082431c8638b452c825706ba34fc211840c9c871a247358089214e0cec37886b51d0e286622580ed21ea103a35ac06107761ad2378cb7d0b5208c474c46b581121a2429b8531074611841aa84110819184e19d86130de245f46fb82a106920c0c35a46f18042184c120823f0112429c0c7807d0d121bc450c80cb04fa0a74149840f1c62375c707835d0b5a036c8d18e2e94331bc40108613048208fc19d920114321284142828f068a0d446e94a198d1202241288033081a1044207844b0c6e18fc2e090a7031e01f403080af0dca1f143b891fd0a6244ac2328de30b5a396a120c2411c851bc6309823f0042429c0c7807d00c238346e78df7051e286490091250de128660108e0d1b9e0a3c6fd823f0112) (ReplayFast.packedGroup 6 0x8fc8be90431bed08fe073802108aa0904228844d086a01f4030863f0c6e170436d89e1154608fc1338dcf051e47bc89f90dc847f060c11f4aa38d1a022c20b842f0ee527861578b7a8ee72d2c5a7860316911b6e0738021086a032c03e833b02ca05843b986db047e099c85c8df6847f039c01084550482114421a8d25047e348a3b9c0e7004211541208451086a37f46ef823f851e08fa36dc03906b6105c04886dd0db61ed43e387610ee61bc2073c0d901cd21b617687158bde2aea370c44d1cb51ace03682950199091e69a82671bfd057e37b87170ed621b2073c02106761a3c34486e104720a2418b824708a215440af86b30e2a039c70b8aa322ae47148c9808b04ae39ac304827713c12a8e21e91c51cd51c56044868900421144207835d1c8e08e403e868f1bba39248c08e170e2a455c045825704ee05ec4874715838e00fc03083c700e61b3c3e28715154539562fb82429c9311448e589528d67057c010824708a21b8418b844708721acc8e2894781121a24228840f06ba0d540188027067615442058317128e11bc7268b3c928f0a2403e833b00c2378c72481c7007e0ed403986cf0f8a1abc3858015122a03cc17581391b011ace044868900421144207835d067615442058e5523a23a1c1da846f128d057e34480210676091c22885510aae155425f8089081e0d741aa840b08221b84144818d00fa018405786e50dd21f143da86d90ee21d848cb8e47007e057c6ee80e71c2e1acc8ab825701251ace1e3846081cf0224344840f06ba009c205829514320334073905882bf091c044868900421144207835d06761544205841106aa155425f86e1051201f40c68061015e1b943e287710dd21ed43b091971c8e00fc37387c70d661b642ab81c7002a057c8728e5f07a211828cbc061074639361df83b51c99091e123842d1cae1b84123831707ee2dfa8c9c3290d1e1a2c70b8353069a2cb2216c43f02aa39c2123c6e10512063403e8061015e1b9c3e386f70e2e1dac123842d10da395a216c2470042092473591c500420924370828900fa06346ee81c723e639aa124c4551cd5091e370828900fa063403080af0dd21ed43b086e70f8e1dac38b86f7062e008419d8689048e21b42168555097e1ae41d1871700fa004c2f38248885b1b84144807d031a018405786e70f8e1bdc38b876b048e21b437287c50ee21b3c18b8021089a39b41dd842d240609228a7c0611d1f001c039486d862e0a240c6807d2325091e010886d048e39e473bc4552389091e370828900fa063403080af0dd21ed43b086e70f8e1c5c37b802106761a241fc824701960a8c8cb855490db21b4370828900fa063403080af0dd21ed438786e70f8e1c5c18b8e8f1bbe386c0e38243216609542d48dbb045639da747c6e1051201f40c68061015e1ba43da87610dce1f1c38b86f70dca1f143b8831704720ca4010833b0d120fe48a78dd91d1e155415384bf04760eaa436c021235e0a54123915d1cf1091e370828900fa063403080af0dd21ed43b086e70f8e1c5c37b86e50f8a1dc4367831700420cec34483f91d1e0eec37883a308220fcc20b84bf234e21b4123855504a602e422a809d1a7d46be01091af019e39e28d7c6e1051201f40c68061015e1ba43da87610dce1f1c38b86f70dca1f143b8831700420cec34483f9229e376474785550532465e25f91c70745453e19d80610d120eec37883a307e612fc1248555038e11546f94e8f867601843448dd90aaa12fc1d183ab077e168c3108e8e9bb3113422a8e868de3018434483bb074646bc23046e1831a008403e86890dc20224228840b081e1044019835d0de234848f18251049e0a4c1298dd91cd6385c723843d007e455c8a791fe9bb3111c21c8e5523a2296401f917701253486044868908a2103c1ae833b0aa2102c194868f0d1637ec6fc844708720ed47068dff217647b42378d2505320d4c0bd8df5069a2562378c689067611442aa84bf0112103c1ae8355004e00cc19480610de22f948f1825109420a4c05786e50dd21f143da86cf0ec2296469092011bb9348603083a307560ed42d68dd88de31a242288089081e0d540308dfb1a421d843da86e9015e09f48f691968dc30084378912723b60a440c6802100fa018405786e50dd21f143da87710ec21b848be8dfd1bf645f4030868906b634842268dff077644ce23391af0745348619d80610d12155425f913307451b868ed8291031a00848fa823f0dc2063403e8ddd052201840578d210186480604386e90f6a1c3c37287c50e3a0a4419d80611c2e47fc129824f005e06fc10182eb05da04e46bd51ff85220ac2690c087049a094c37287c50e3a0a441588e168dc3021c148807d031a018405786e90f6a1c3c3b0833b07e2377c1578205040e06fc00982eb05da09441d58d7d01861b821f8c07d00c202bc37487b50ec20cec344835b07e236dc0658555097e34841d14db7810e1b943e286cf00c209440e78da5007a01cc690c3bf1bcd0fc61ad808700c202bc37487b50ec20cec34485ad075612fc2aa80cb04a206fc3ac423f810e01f403080af05260994133824d04a2094c0df823f1cae1b9c3e386b30dca1f1436c807d00c236dc697803d07e108fe03e8061015e1b9c3e386b30dca1f1436c8d21007a47f46ef8d2306b608fa8fec0612235)))) (q (q (q (ReplayFast.packedGroup 6 0x1ed43b8876b0ec209246ee8ddf1be60d6c3b286f0849301f40c68061015e1b9c3e3876b0e2e1b943e286d908a2032c05f802107f20eec1248e5707420ffc1fd85ef000e104a1fcc07d031a018405786e70f8e1dac38b86e50f8a1b3c31b84550c7e170422880c500420fe472b83a1229e0fea1fcc07d031a018405786e90f6a1d8437387c70dee008419d868907f20c5c0b68b6501de004407985ad074643c46c543f980fa063403080af23f246a20b3c1671c620fe40b380212302244264bc061015e1b943e286cf00e600143ac43f982ce0fe47184b4fa3360fec6fb841704ce34aa1fcc167004201841fc8acc8a7f1a7c29f4acd804224463448e631cd61ea634f8caa87f3063421a80cb017e01f42298e571bba0a3405786e50dce1f143e386d90dee1c5c3b583a107f6001c1fc84139bf6099c1268d2f04a6024a1d0c28d017202fc03e84110826105c7238d2f04ce015c6fd91b50139059e010807d00c21a2431f863708720eec0b39181094217041d08e3d1bae09040c785ad015e328c37286e90f8a1ed43b8876108ce14cc11f43a182ce4604250843900fa01840c683a1015d1d968cd84170ddf373c1338d228d6b1a7c65143a180c210e41dd91810dd21ed43b0823f0dce1f1c37b86e50f8a1dc40c686370c7e170435a84590d161a342b683bb08720e848f385ad233a37aa35ac4590d161a342b680210d123a548d483a98aba1ea21d0c02100fa1a2400883a102d606c464b423f87460ea41aa835b21720abc73c4167877610e4010807d00c21a2431f863702ce38f46eb818f047e090425085c10b5a02bc65186e50dd21f143da87710ec2119c29983a8847f032c21c802100fa01842298e3306b608fc202d0ef110908fe3af87610f8e1ed43b586e907f602bc20b82871a56099c6fb4167877610e422c807d00c2063420284a108ae02bc37387c70dee1ad425f8167018a008419d823f0275059e03e818d00c202bc37587ab0f221b9c3e386f7019602fc0108157159a47540b38251099a06fc8fe8d6c8d6b1ba43da87610dce1f1c37b86e50f8a1dc40c680bf077610e4010807d00c21a241d18355002210340b5841103621182202c18d087201f403086b5080a02bc1468deb0dc713046f346b588a6063406580bf077610e403e80610d6a02bc144828d0c26373c1ad8267049a0e8c69182530eca105c37191fa8d6b018437386e90f8e1ed437b876101ce0e8a202c453019610e437386e90f8e1ed437b876101ce43bc8f3423f831a032c05f807d005e03bc07b825102da05ac18b8d4881cf0634010807d00220d6c0b683170c25008606c80e7004246dc50d802081cf08fc073824123d20082145c241054a0cec85f40218042039c7184021847e039c7248021238a1bcc0aa8e3a8043392411f80e7004201f4030828b0482111c35c8aa30d690a2e11f80e70dde08fc724828b23c2101421f80210d120cec2a880e70d1e187405e82a5053e38dc7078e331bee42ec2058d2b04ee11bc0bd82571221101611f80e7080a1bbe1df91e91c7510160108689067608fc2aa84bf00fa01840c180af0dca1ba43e287b50d9e1d8474783a2851739243448021067608fc2a885570aaa12fc073807d00c210e41dd840522fa471412086f31bee0a2c23387750eee1ed43a687610dde0ea4057816521e910161dd84391c921a24010833b047e15442ab8555097e039c03e806121ca09045518b4f02ca02bc5a58404969f43d45a750e5877610e4030861d04fa0a9414f8df71bae071c87283a306aa0d6c85c8e32a1cb1d8c3c9871104760812724c21b1c91410e18183489693168c5a44e49847e039c010807d067601848c08241088e410c35c86b58ec21ed437486b48d73111c344833b0aaa12fc0308e4906aa0d6c85c82af0d720ea285cc68920b30224207504384fa42e42504e49888e1a2419d8555097e01841d183ab077e16b46f34b4f888e2d2620a83a8880b111c34486e50dd21f143da87710ec211841d183a908220d5420282ae882b1d743e2877108cd08fe073802108aa08fc71880a10676032c07391a3047f039c0108455089a08fc71b80a10676032c0738021089a08fc85c8e36847f039c01084550482114421a807d00c20eec11f828b16922d3c3798e330bde2dfc0b280af0dca1f143b8841508c52d3e0108455089a2d240738241047e0a2c1dd8451086a01f40ab80610c7e18dc2e08b4f0bde2d2c057816516fd2d3e19d80611c360abc8834b4b8dd21ed43b086e50f8a1dc41dd806116952d26073802108a22d245a790431c652d3e5a780e700421154120823f0bde2dfa5a7cb490042114406580e706762d3c7198349060605246be4b4f886a01f4073802108aa090411f828b00c2059405786e90f6a1d8437287c50ee20eec5a5c68906b644ca5a4c0e7004208fc22880cb06762d245a590b91c652d2e01084550c6e18fc2e080e70482032c19d85ef16f216b48954b4981ce008422a8241047e0a2c2288435019601f419d806102ca02bc37487b50ec21c3c8c381c70b5a221410491251c6508fe010845501ce08fc5a4917d0de637da5a4c02108aa113411f83bb01ce09042288435019602fc0ab863f0c6e170436d824d04a60fc40b290f516f50fc6551807d00c20fc48798e1a95470a141478dd28db701840378df51b9e16b488e423f81ce) (ReplayFast.packedGroup 6 0x45f48e0807d00c202bc37387c70dee1b943e287710d9e00840b183bb0676105418b86ba882b1a247068cab08ce1a7c2ab85511c090e861248163004201f4030863f0c6e12842e083a10db602ba1d0c6370c7e170425083bb06761a2437286e90f8a1ed436787610e1e0e8425f8555080a475403584bf067601846f991d500e6001410182eb027d100631b863f0b821a247078dd31c5a38941f8c69f0b5a328a124c16323d2058c8e2833b0d1209240c6853f0aaa12fc872424982c60eec04f807d0676018412491a5015e1b9437386e90f8a1f1c3da86cf0dee1d8438786bb062e375c64b891500e6168c17580070c420e8c06184bf025e04fc6ba401180fa018404f91a5015e1ba43da87610dce1f1c37b823900420cec344917f10ca05b4077801101e60e8c8788d728493027c1f8824922260a046eb424982c60eec03e8061015e08ec8f1829f235a092211dc07d1b9e08ec64b43f1813e383c6fa91e30801058e04f80210d12058c8be83f10de610540c6853f048237dc2288e330bde329220ac021013e058c8be83f10de647041dd807d00c21a2405786e50dce1ba43e287c70f6a1b3c37b8761082a1aec18b82410bce329235dc02100fa018437844158d1237dc7068cab194a1a7c3018e05110a11446fe43f182c6032c19d845507e214fc82190de87e3058c065833b0d76114c065809f00fa0184727845302c645f4065809f00fa01846fb8df5050610520b1c0210c7e18dc0b185c107e21b6e0c68241080b1a246558ca50c0632821f8c09f02c6028404f8163080a0fc411c807d00c202bc31b863f0b820eec3ae86db1bd6375c6f98451062e2d2c4f0475d8472027c20280210db6375c6f38df28db701f403080af0dce1f1c37b86e50f8a1b3c0108157192e01cc2d68003048246240b6440589422a8c15e43f1813e032c05f815708b20eec0b18405049a0944129803300fa018405786e50dd21f143da86cf0ee21d8436d845707e2445c73c46db87761a2486144058c6e18fc2e086db1c19058e06583bb013e0cec030845502c602a40c7853f1bd638941a2834906960bac2028dc91c09101606580bf04a209340df825320b9058e22a80cb013e01f419d80611c920d2417581631bd6389414080af1b6639520b1c09f0eba08e40b18da7050e374a0b1c75d0676032c724834905d6114c03e8061015e1ba43da870f080a058c6ef440580fa018405786e90f6a1d84202475d8196392422980bf0776027c03e80611c8e09440e78e551cbe0a046ef8da5007a01cc36787c50eba101272fc0cb013e018470d905506b600f403986cf0f8a1d7488783a29cab032c05f83bb06760d141a58e47049a094c03080af0dd21ed438790af0676032c1a482eb017e43f46e94e479bea373c1408e469c93114c06580bf0776027c03e80611caa392412881cf0802375c7078daf050246f2200c459013e008403e80612226475c057835b0dce1f1c3b584010bea0fea72ac4530196027c03e80611c9f469420ac415015d3926065809f00fa37d46fb8dcf0506391e8778c969c771b8c73146e18dc237ec6a48e311cc6379e34483170d3e2daa6a4ce6b169f113c72d4b3988aa113c7404acd804201f474a8e051c9e39cc488c35b233523460c68e308ecb00843448dfb0ebf0c5c5b446f182da000c03943f99c6237ec1fc8e568a7f06340c78e3c882b43bc124409f8436027a124c6e90f6a1d8437387c70dee22148f380e71c65027e50d809e82cf438c057409f813e00840b391811c6209046eb86890c7e18dc124416782ce027c71b8dd700421a2431f8637089e38c42e084130481027e0b38021013e10d420a91810a7e1b8e34484350676154401091271cb60224205854f08de391c8e58e5f079625c229fc689086a0cec2a8802102ae111c8938e870112102c50c854f08de0a4c72691891671105620a90a71d2a111c4884415886a460204fc09f02ce10540c6807d00c2460425080af0dd21ed43b0823f0d7211860aa8e5e847f1a2419d8555097e018473591c7047d105601086890c7e18dc22684551bb21b846f182498b82104a04fc16700420cec344809f230209246f58de31be61a7c0768b6b119e23440668317230909260c6807d00c2027c8c084a1015e128401086890c7e18dc2e089110492104e2d68ca084931b9c3e38717004201f434491a9062e071c72a8b66813f059c12484a1159a063403e8061015e1bac3d58791004218fc31b85c1013e37ac6f983ff8dc614fa04fc18d00fa018405786e90f6a1c3c06580bf00421a2404f85ad16ca328c18b83330d3e381487b8208813f063403e8061015e00843448e951d0e46a4225809f07f30c5c2f58b668493032c0c6816700fa0184229844f1cda378c72d835b051a02bc37487b50ec243bc1d283bf1cf9059e1fc82491bae059c19d868907fe15542a89181097e155c71883bb082a0e821ffc02100fa11542288e31048238cc2d6835b110a2d3c3af87c70ed5092612483f9886a10e421e91811cd509260b3824923021284344833b0aaa12fc8c0807d031a018405786e90f6a1d841d086e70f8e1dac37287c50ee21b3c2a885571cd6397c1e8846108220fe472b808908150fe6010807d229e105c8cd8d2f04ce37ea1d0c061077608fa124c18d02ce008403e806108aa114425080af0dca1b9c37487c50f8e)) (q (ReplayFast.packedGroup 6 0x22485d854f081611bc6958e4d02f625c215ec011088a10fc0b1809f00420c5c15e894708590af611c868f0d1239cc85d82771a72095c4ed425981ce058c71b8e5b002210d48e28163087e111473689471d0108fe0088435238a027c70780e7047e385a124d199158908fe0088163013e10fc2228e1b128e3892073c01102c6039c853833d088e38ea11dc34d1589063e22386e282cf43ec71640e7802201546fb8dfb088a459c6908e0480ab10d48ee4011813e01540508055054a058c19d83490022039c13f816722c20bac03e8de3060647146c08b4f167203cc0c5916a82cf0044073827f06760154152834905d6058c03e8061122a1c443c986ed015e063c59c861c81cf00440b18055054a458c19d834905d60d141a580611bfe021c5f28a1304a2378c12981bf0502417202ac02102ce0af40b380e702c6060c03e80610022027c02a917d1b1202bc37387c70ed61b943e286d900421a2411d8e370482244471980892176112c19f8d2a8477059c01083170d122da20b3c05522fa37ec0b3805522fa37dc07381830022027c6c4802106761a3c345823b23320d4c562423ba2fa01f434482eb05fe31ec6b7855501e6474a0b3c05522fa058c6ff8df701ce38340c1807d00c2004404f8d89015e1b9c3e3876b00421a24226844b159a37f434f835b07f617d465340e782c6060c03e80610022027c02a917d1b1202bc37387c70e2e1bdc15180e702ce38dc22786210b4616d471891911c81059e1518163004201f4344831710ce05b400780f10486094c12b825522c2356c69a8dbf238a016405c809881cf0a8c8be8dff089e18842d185b51bf6464470440558306004403e806100aa128405786e50dce1ba43e287c70f6a1c7437b87170e1e039c0b38e310042058c11c86e10942060c03e8689062e2d9c0b6800f0486095c8ab823b04b237ca11dc18300fa008418b816d01de1a244328b6b0676018448a90b305d608fc09c91cc82cf039c71880e71bba039c0c1807d00c2015425080af0dca1f1438e801100421a2411d81671cd632ac11fc6890c060e845b3423b81ce37ea0b3c087015e1b943e2871d02ce1d6417581bf2332093c12982ac81cf058c0c1807d00c2015425080af0dd21ed438786e70f8e1c5c37b86e50f8a1b3c008802101ce08ec11f83171bae3504120423f8c6e18fc2e0802100fa1a245b38b6b10ce05b45b2800f01e2180c1218d6514b2094c12b805b227234fa11dc0550942060c008807d00c208ec6eb8df70482021c2d684628477008402a818300fa018425080af0dd61eac3c886e90f6a1d8411d8df31b9e08fc35c83ff1bd508fe0658db68477008404f816300aa039c31b863f0b82060c03e8061094202bc37487b50e1e0cec11d824913a602dc31b863f0b820084202802102c6039c03e8061015e1ba43da87610dce1f1c3b586e50f8a1b3c0088689047e296474a854f22b239e474c835b07b61b6a124c6891c1a42942d68b650666328a11dc02102c6015407386370c7e17040c1807d00c2128405786e70f8e1dac00880bf01961134225823b04a21004126423b9c1a2b342d68d7881cf18dc31f85c10d12378c2098e8680ab058c0c1809f00fa039c5a7823b234a105402a82491bad015603e8061015e1b9c3e387170dee058c5a7801100421a2418b886702da003c121825304ae09548f98054882b058c0c1807d013e08ec8d280e7169e09246f1423b82c6060c0738b4f23ba37ea073c0e70476027c8d28011004201f40308689015e1b9c3e386f70e2e10546eb831710ce05b4007824304a6095c12a805580aa348a20ac6e90f6a1c3c227806111f908ee04f91a50022058c03e80611bc638dc0e3818d082a1d6412a85a91b7e08ac74240e7804201f403086890d76113c8ef91e11bee0634057823b0dce0eb41da87c71bf21bdc3b5854f01ce187430980b70db70fec20884788d7700440b18de31bfe38dc1468087053e0944126818d080306fc12984148023027c00880a10022058c04f91631c3d004604f8e17013e383c0c6807d00c21aec7168291015e1ba43da876102c60084200917d002110067168e1f0802113435c46bb813e385c04f8e0f031a058c70f91df002337d400883bf1c45058e0b18435087210f473591e9087210f473584350c3a0a7c6fd8021057b1a243af8e3082c7027c15e80a102c5118e879875904a62c521d0c32d0569058e0b183a11c6245f40b1876487430af40b180210741105603e8061015e1ba43da870f004242bc10182eb23310fe634487a8874318fc31b83a11cd50af60b1833b057a0a941a482fb013e385c8f4833b054a0d24175807d00c211546ee8e630502063c2bb80af1b6637ea15ec16300421a2415e917d238a114c1fc42bd82c623440b182bd082a01f42318dd723ba0a041248df688c7058c15e828300421a243af8163082a185c2d1807d00c202bc37487b50e1e38ba20ac07d00c2032c22a853f1bba38c414680af0dd21ed438790ef1bba01848598e2e857b027c70b4249838e47ca0b1c09f004218fc31b824902c61bcc15e83a18b8210120b1c24902c60eec010833b00c21a241d0818d0a7e09042aa8551080a12fc2ab8b48874309241d0917d238200840b183bb00fa018434480af0dca1b9c3e287c70ee21dac20a82411bee24444658463237638ca20ac2490742) (ReplayFast.packedGroup 6 0xd2417580a70e22187430c8793089e168c3b18d9d110a3662055c33b0042431c8ca80ab013e00840088d8f1b260a0419a80a081570084055833b218d02ae06c80aa82ef0d448b940ab867602ac85b8021067609f41a280111b1e0a041a88d928157465404f8021065200446c98d9b1b1e02ac221828a815700446cd808100420cec03080af0aee1ba42318d910f6a0a94387914b0691027e50d8021802245c4010809f015601b48be8289048e061c344808900220cec03086370c8207347358e171b3237ec06d90f902ee01fc018840f081a10d42258451082202bc72d8e6309ba1b941fc869f0f8a324c3b8852f08c9073619d8259216e004419d80610d12364c6b390d91b46036c22380af0dca1ba43e287b50ee21d840e690b906aa0d746cb83b5074612fc26685551b3d0966008833b00c243e46c990d91b46036c22380af0dca1ba43e287b50ee21d840e690b900620d541ae8d97076a44820e6c0111b46111c6c980db089611446ce8d9f039a0fe2123c453238902ae344809f00220cec030833d014a02ac07384510aaa42e412c84bf06aa0d7487c8d971b32393401f824700e50cf6344809f0112004419d83a10042027c8ca9113066a00440308da31b26363c8a4844701b6223419e90b906ba365c1da8c970d7e002c102433d8022368c22391491b1e1a2431b863f0b82112c228833f1b3a0cf4463433580220cec030845323c642e4018835d213e365c6c98d991b1e364401f83b501b601cc36787c50e1623f204fc461013e0cd48be919508c5100620a8d8a87ff386c6fa85ef1c590cd604f80210942465431b863f0b82449c0088da31b36363c2d683ff16f60cd466843ff8b5a02040088d9301b601843ac9191038236841158d8c867f021c0088061019609440df8759040a039c35f83bb08ad027e04f833b216e00446cd801123ba36442f5817284b3004419d86890c6e1904073816389b2155204fc02106761a2405f816321f205dc07c833f0042032c05f86890676058c0bb802f04a20a2407c90f900221154073844f013e18642d185b504b10a268d28d891be909662168e851bfe39b470f807f23d5027e05f8689067600840b1817701f243e42278289013e0962144c4011b01027e21a80212226004422a80e7089e0a24065809e82c7004422a80e7089e0a2421a80cb1b26366c6ce8d990506027a010c01106761a240108d950f0a02140bb80f9028a353a010c16306761a3434483ff004245f414a90b7080a118c22c80890816103c85686b2804311840b184a107fe004419d80610d1200842aa84bf0a9e0224207803300620d5484f8da31b1e452422383ab0ec61e4c38890b5002201848598d908a9f0ffc344833b0042155425f8163094218dc320854f21f213622a7d127002201846d18d8f1b36118c2d6835b04ca0eac6c6876303821e4c3888204804318dc0b1863f0b8212841ff80110676018434480e700420224207803106aa0d7484f8d971b46367c8a483b5088e1a7c1d288f50ec21ed437480af01a20a2485d8d1c8043058c1ff833b004242dc31b863f0b82004419d8d9d1b46363c6cf846301da1a7c2d68087052623cc066402182c6004407384a1067642dc06e91270022368c6c78d9b0b5a0082231c011233d0ffe10d83fe880b00440b9833b1b3a368c50c915e87ff00441ff8457019602fc0b9833b0d1210146a48d9902ee00bc1288dfb0bde395c50c8e5a88af032c05f801102e60cec344844d1bb211446ce8e6d02ee17bc01782511bfd101631b81630c7e17041ff80cb00220cec320840514323a1c6ce8de31d0216b487c869f1b0213742668c8a880b0044073816309420cec85b8435019602fc00881731b46363c6cd915f0102099c1288d1d037e03448fe43ff880a02fc1ff433f867e35ea216c0dd086a008412cc2591af910160b19195080910562f78d6e882738342d68dce880b00440b98da3080a45f42f38d90880b00446d182910776037421a81730d1218fc31b85c11b1e16b4202915f08a2367c19e86b4880b004403082672252347219ec0111b46363c2d686370c7e170414880dd08b210d403080e708ae367c34f88f5015e1b9437487c50f6a1dc43b0874682c7004419d8163216e36520b1c299031e0a240b1861c8513004419d80dd21b5058e008845501ce114c21a80bf02c60a240c7829906761a241ff833d1b3a43e40bb8d8101f210060a28d5a87ff004419d86890743366487c81771af603e419fc1451aa90cf6008833b0d12027c6cd90f902ee35f407c8259828a355a0b1c18f00220cec0b1917d216e3642123c3a3047f285c367418f889e46020b1d181048e0a6400880bf08a6115411f8163031e039c1468258848f034406e824684b3020421a82990022018405786e90f6a1d8404f8d9d167243bc87c91011b01058e008833b0d1236640b18dfa847f004419d86891b1e058c6e7418f80220cec3448d9b1bfa058e881817681cf06440ca8d8521f2367a04fd0ef0043018404090dd1109004606c809f004202840108011086a47a2010c011013e008434786890d16039c11f8167067a004411f90a702c609040c78e3c847f004411f82a3086a187211fc2591c6208fc073809f00421a3c344868b067b0c5c1a982bd869a2c9212cc259047e039c008843500420cec344843f088a0af471e8e330aa2))) (q (q (ReplayFast.packedGroup 6 0x1ba43da870f21de0812121c01119de037c032834d215d08ce008868d0d121a2c67a8e2501ca142c066844f0ada387c2ae8bc116c20cb464e40a5a372029206ccdeb0a160c0a054c68b0d1e027c1a98dcf001e08ca052c09f014a37f418b80111a0a01a470d868f0d1a1a243458353069a0364072804b048611542a8857100f218fc31b80a884871a245928b330d1a1a2c73985310ad62c9a06ccdfd1c361a3c8f240a987c2090a052c0a5089e027c889818d00fa004434786890d160d4c0548cef1b9e374c03480eb062e0d3406f885d165a2c941f983f70a162c7c0578deb0dca15443e2855708de1bfc0de817902f6351c691805300f102a6345868f013e0d4c052844f2226063403e868900ca003c2a885550aae0af419d8317038e02a419e80d900ca113c1a680df165a0fdc89b433d80221a24686834d165a2c941f98b1f084e11bc67e8b1d07623402054c09f014a019400791130d161a3c1a9844f0d1215542a88557057a0cec18b80e9002233d471180d9067a02a40db8b2d07e62c7c213846f1c262c741d88e16867b10fc70b40a9802233d40e3831700ca063403e80a886771a2422785510aae1554345868f06a6444c0088cf11bea380c1a680df01b20cec59683f3163e109c2378dfb1bf20ec458e40d9809601a404186430c7e18dc3208249060a04dc82683630452036219dc18d00fa05840de87010f561bac8d580ae857b0194347827706760cf419f8317057a1a341a689d9165a1b4c1f9804f163e4134218433f8022476466e433d862e004467a8d2902f6243c12d82291b550cee0c6807d0d1237d4692817b01aa0d34157c1bd12ce258438083f7227908b637580ae801f0194345868f013e0d4c889818d00fa029c150822d062e0abc181850b069a037c59683f7015e1b9c3e386f70e2e003c12a82291b890c0e345868f06a60af2157c04b0c5e1a2431f8e250a16413411482351c26167c6d58e290b1e2d8a116c08b0d161a3c1a984592226063403e8df51c0a473c06f823b088202bc17586e90f6a1c3c11642a18d1e09dc1508317055e0af428591d91a710af634482bc855f1a246948e2502f6142c4a642a18d1237d46928e0502f60d342858960814f00443448cf119ea413c18b82bc814b029c6e78317013e374c347868d0d121a2c1a9834d164a142c0528dea848716f430b40a9848602ba053c09f014e444c347868d0d121a2c1a980a9014a0a2e0728065031a01f41198317038e091c121c6e70f8e1c5c121825984a644b2123c2471c3e3a0406f918e848f10dc07080ae84671a2c346856d0d1237d47028dff02db0d34285855d178102a6345868f013e0d4c3468689085e029434686890d1615b40b683170152142c4a68b61036a2c920b6c68b0d1a15b46fa8d251c0a37fc20b834d0aba2e72053c01119e20c5c34686890d16029c052c4550ae2154204fc0a50176031c05a80c90302027c6ca8d9b1b1e0204032828d02da467c6d1826504ce09342218d8d1a3a094c021823301a6039a119c01119ce104420d84171b2e36741ee847882db03248c040d983ae00d206bc50b1bce0362067c161067502a669c8e8102f6105c4a440a78d161a342b680110d12413c688816d1a11027e04f8637014a03248c0863f0b82190c0538ddf1cf20abc06b80c9230239e415786370c7e1704344819f1ce61a7c8fb8ca302c22702053c0a50192460425086370c7e1704893911100fa060406380bb0c86091c18282a1014e08e41328267049a094412981bf0152033c6ee8d6d0dde36941ad80f302f6010c06980150516023a067c2ed1af6346c2d680d30eb102a600880cf0152377467785a5046637ba054c0cf015208cc73340cf8d120962054c0111a0233742d6817b1275029e31b863f0b82029c0548233019e37746e78def062e17bc72142a18c6e18fc2e080110d1234646f98d8b1cd608cc1768e990b52096655c8af902c224ea123c0a5019246040cf82a081af0c146be82ed161d033e1768259062e35ba054c0a9062e1c52053c01119e20c5c12340a5814a004405340a5813e01f40c680cf224e4444052808705260944012824d04a6099c1328303066a035a19dc94312620cb4499433581da11340664303819e0a8611786370c7e1704008868919de3464680904f07e23442067c011014e0044010807d019e063c052808705260934129826704ca08e488891ab01af08bc06b428ba3861b7206bc0111a0a00446778d0919d633741468043082e035c073d1350125033e1458d95019e039a145c0cf0a7d058e34486370c82058a144c931065e251212cc2ed1af6362c2008b58848f00446778ce510da3462054ce0d0c7e18dc6fd85c10826179458640a5814a02a48cf41cd9c7a1a34344868b0ada38dc2ae8c9881b33a54346868b0ada073474340a9814a02a411780d8839b1a241d4416d8aba2d8206cc0110c7e18dc6778cf91a0a346418b85ef0b822d6468040ab8022038468440a9802208bc67840a7845e339a007c243001e071c0b68ddf0a1637aa052c299046245e430c409f802200861178cf880230cec01080ab00220a841a48303232a4502008c09f002200840508021054a47b2008d195013e02ac05280a90042004419d80611b1e364c053808714260a741288253068a0d240df90d0814f00446cd80ab00420cec2318d91054a) (ReplayFast.packedGroup 6 0x86007918b002208bc672400f801e008404f80111a0a087c6ef82291b760704719911321f235f403182ed04061c2c3e2871d0c8618dc1828e1b02ae05cc347868b06a6037c1a68aab055a08f412983151bf9027e057821f046a08a487c80ab0102055c04f87851bae383c7208daf030a0a0406f81c10152427c06380c9033638f41b587590b46169c310824081530704140808102ae05cc07780f91a9e01140548759040a0fd40b640a98b5238c204fc68b0d1e0d4c87c80ab0c8618dc18280af0102055c0b9911304920fdc1f980d7216e031c05a8191222643e4055809f22de059c06f834d04b242ba04fc09f015206341a686d3215d06366948dab1bea096c02180e682db005435e871082cf050c6a640d7a1f235cc6b4818701be0d34857825304aa0c546b740afa1f20044672916f02863382010c21b0041029e018839680430044010800f21f2190c31b8305045e029a055c06300ca35b2053c15702e643e404280110d1233bc6828ce500ca0a34040818705da015468c84430bde33c418a826504ce0a4c128825319d6337401780d30086039c84f83f303362bfc34f8d1080ab020403280110532063c68480ab086e02bc37487b50e1e015410481bf038e09446784055853243ba007c011001e015410f8ce680ab003c00880d7001e087c0b6831702ce003c8be80a7031a085c0088cf50d1e1a24675827300a906360088e77209d029e0088d05014e34620b6c00f22fa004410f8cf082cf086c00740d980660e5a06bc21f19f1027e06f90fe801f003c6cd809f1b2a444c6c98d951b1e035c21f8d9881af020406f818700ca1ac2067c0512099003e007809f1c66033c06b8011046a33e206bc2411bae18fc31b85b91c8217948a840cf9c1e375c06780d7087e38c206bc01119f208a46d781c108aa037c0c1828100ca01f43ac91051bee037c0c1828100ca01f405786e90f6a1c3c22a80d6819f060c03e8e3d0882033c8ef844f1c1e037c0328281015e1ba43da870f1bee035e140806511f9033e0c1807d1c1e037c03282811c7a110405786eb0f561e4437487b50e1e142c300868b0d1e0d4c34686891c6e15b40e6855d17822d8464e853b0cc21a8c3e787c90e7e17ac18d9035059a080a053c011218233c2052d17b16f5015612a89da801f015404f9113031a01f434786430c6e1a2c1a980a50176031c0078ddf1c3639e4032834d01be05b4739819f060a35f486582ed15562b4c18b8609048637f2007c0a5018e02ec345868f013e0d4c02a800f033e029c12682530c8618dc18282492226063403e80cf069a037c86583f70bca37cc03290ae819f190c31b83051ba6463455e80cf0491029e3218637060a1a2c34783532226029c124818d00fa0d3406f90cb07ee100403180af0dd61eac3a485e5031a37cc70682ed2365029e1ff917f13c9003e345868f013e0d4c02a800f01b2374c0b38e2d1c4a019405340a58d161a3c04f835300aa444c0c6807d00221a3434480a51a0a377c70d8e7900ca0d3406f80d7010e05b473981cf046610d412341cf9c36037c03e86891a6602a40bd80cb12da259c2a886090aae20920b6ce79031a01f434490a70d3e02bc5e58b330dca05843e286ff037a156c73840d79c360d34345868f06a637f418b8b2e814b1a2c347809f06a6015405280d701b205b4889834d039e37cc31f86370b82439a0e7c0df069a021c0c6807d0d1a1a2434581cf088608ec119824780ca021c0658243849a094c857423b831a01f406f8065088602bc37487b50ec20d3400886890476155425f91091a0108ee043801101961134126825321c1073e1a68087031a01f4008868d0d121a2c68c81cf046715442b880e5009601a404d846f00f1073e0328087019637641268253215505b688986890152032c2a885550aae12fc0c6807d069a037c0e78d2302f61fa40b641cf831a01f4032816d02f634fc22180af0dd234bc3da835b0b5a1d841d5416d8d120aba06cc68b0d1e027c1a980550d1203641a6816d1be643346f5850b10fe029a0b6c68b0d1e0d4c0b680df00ca110c345868f06a6029c2218065031a01f430a416d81be0194889818d00fa3a54853850b015e08ec37482eb0f6a1c3c11482030382373206cc0110d1234648278d11069a1a7c5e540d78d161a3c1a99113031a01f434686891ba6059c7168065014e389406b80d90aa215c40b68e170b5a443488a815e82db021c0df81c1049e09a46d5415f80ca081206cc065010e032c22682511c3e385c0df80e12235035e032818d00fa1a2469480d3015e1ba43da87610152032c88540a9810e1a3c850824c814f444c0c6807d0d12142c34f8bcb037206dc29e80af145e1e42052c68b0d1e027c1a980550c7e18dc05285c1014e0c5c1a68b2e814f38341a690e6801f027c02a868b0d1e0d4c05280a9062e029c00780d8814f0a8405391130516035c6f540a5a2260ffc6e98df522fe059c716886b17022cb4197815f0f8e1c3486a8e1680ab029414f8087049a094c04f9113031a01f40b68ddf1c3601941a680df00aa42ba0b6c09f014a0a7c8a3868f010e0a7c1268251039e09ec0df802504a6444c0c6807d002201540b68455019a03941218cf482db1a2c34783532226063403e868d0d1208cc12180e5019a113c2b69111048e378c0b68dea848f01f40c69113048e)) (q (ReplayFast.packedGroup 6 0x2ec041831706921d9a3d7c083010a3bfc12b825b1e8a08947a0434386660d0a3d6c7b9211629023c8c79102f61e44041808702f23c123d5c5c305251ea627b879d890a129a3ccc089010a148c3ce47938f26044408788328f271f8408987f48edf3cc40bd8efc8e1f19a483c427789061394253420590ee216c13b880902c223343b785210a46235445a879905960224042811505be1c9c397903d07e21c3c4618497121a081419987928edf21dc13b880902c2233442d8089010a1dbc1268249118614b42408491116a19a409784e50222133c83b84a68f4f129c3d1c2df0f430ffc3c0427784ee20223cec49104911e5e041808704f109de13b8797010600a400c8087010a0c3408d8845021e3bfc7a0825b1e851e5e04180290032021c0428225061a046c422810f1dfe3d1412b8f4284ef208c04180870f2e208c1928083010e09da3ccc30d10891e5e15c82748efb0c9c3be47938a5a42023c2c3250106021c3c247918106021c0428f1d02fa3d0a13bc22504ed1a7e21f869e8f1b23ec2fb881e8f0b0ae413b477f91c217cc47d477d83d609e2362c6c50fa11dde17986cb0f850c8e3298322885f11f42174771805202ec09c476f811202143b5c49704911da632e82cb05be118c179476782f205ec7844765891e13623b0c07f04fe206a3afc553016a11ea166c06503820b323aec55b0abe3bc20f0c1c103c11d6632f86a2809f013c03c47578b9630823aac5fb19951d362e485c518391d2666485fb14611d1e3e587b68e8b01ac26d401580aa005217bcf911f26169c7bb42ef85de189417b473f810e0a74066473780ba00d2398c5810e5319cc32540a984fe0ab40549144848b09fc0e1825504891c5e22385a507491c560cb80ff02811c4619990988e1f120c26f84a68e17149c10d4709892e093a092c0f902dd047e092801b023d1c1e10d87058c8a41b2380c4910e751bfe248821a8733176c132438f871e007c1cc409d81d2027237ec05708460d741c846f784ca18e414946f58a46124412c46f389220822378c1f705151bbe1c382088ddb0a8c31046eb87021ba624782328dcf0e0411d46e585860cbc17946e3891e0962191c3230d391b861c382408db71d04369c72b041d1b1e1c0906c8d8314c428846bf8efa1e2a35ec29d06891aee2bf857d00691ae6327869c8d6f0b1419046b5a2ea1e2c359c7bb0cfd002e0328763223242a4891800b02bd1ac629282488d5f015c04d469f86b60f04343c3a50c5f08fc039456f8096026a28ac19701fe05ba082c515020915a62b786930ad118ae24b85210a82091a25ac2550969185636780728c2700f403945ff8b0a192a2d0c48f0435167e0cf81388b3b14ac34e451f8342147a2bbc48f0e7515b61ab83a28a9f03dc0a0453f89420e5229ec15f00260e9222ac4550979147e1528f668a3b14ac12c451b85ba422c3a8834e8a330bac09945178ca6193418944bd854a187a25dc0e9084e027225cc44509820e8a25bd1f100e512d613f81c322aa0912250c36106be192a231c7330e4d118606a804304be01ea22bd115074901ee03d90ec81cf01ec073444180ca1d6221ac0670d7d10b621d919c88370a0c8d044178b86418220ac43923cd104e03d91fa881f004482743cf87a20f3a039c06100e5080e0328202812701ec049424580fe09120b5c07d02d50e9e03383a6874b019c1d243fd81020ff21d1c06707450eae03383aa840f019410343fb81020fea048c07b012102ae32680aa881b1ef439b42e98f6a0ba2205c7b50e0d10263e29142859b1f1416644078f8a1da2202c7570ea910063ab874487ff1d5c39843f98f321e5a1fac7990f190fc63cc877e87df1e6437e40498f5e01221d4c7af0f390e863d78766862b1f3418a436b8e9a1e8a1b1c74d0eed0d563c987ac86a31e4c3d0433f8f261c2219ec7ab0f210cee3d5870086331f1c38243158f6218aa181c7a70bfd01263638048802b1b0400a42e98d6e0052166c6af00290af602c811a815f060c05742b3a2d242fa157c08720dd0a860448406813b020c04e42938c9e1672145c65305d109a6044840884cf0224206421580da0852128c08704a1092e043824a84cb193434342598ca212da127c6890a310936344851a84931a2428e42478d12145a09cc06b027104fe035813e828301ac0a0407980d201e204dc083013502660418098827b01ac09e413b80d604ea121c64f0b410906327859e8477194425e42338ca212e210dc6510969082632884ba820b0214082416f810a05ba0bac08502e90816344851e80430fbc01041cf80da40ca0e6c0111a21063e0088d0c831b00446824177802234020b9c01119e905b60088cee82d3004467241678022339a06bc0111a2902be03e80f102f205a2055c66d0d0d027e14180df013d02a68748716813f0d34159408f8aa2154c24b851c8043003c0bb800f0042433a02ac74d0edd0086007829701020d448c5834522820684010808f045e0bac02a81730042003c14b8351068a0684154832900221a248278cf1178a2d9c18c834f0ea21f2439483070b362a3202ac021001e0a5c1a883450342462c8a0808100aa023e13282671426094c117801119ce413c6758cdd01e6010c0bd80d3011e05ac36c87c50de90156007829706a20d1405d918b228208bc0088cef19e20a1c2f780551a31) (q (ReplayFast.packedGroup 6 0x1d7475b84c3117106ae03484171ded058e1dd83c1205100461d681cb0356058c2b283bb076a0efc2b1801091eb008c00b83270235158e4a3900d0ac6402a45ac1c708810b9e0a48f988023072c0d581630aca24541d683b5077e22d41738010916b2434725401180221a722b2c1cb0356058c1738011075a159447a83cb07a2400c72c88b491eb00441d690151cba0f1c80288b5928e274a2b2c16300d6159443347db850e44ea3ebc06b02923e422b2c1630796159403581491f0d15961d681ab0396058c2b2856305ce0044486869d122a072a2b2c2e700220eb480d8e6107960f44803901711ea274a173c2e70fae1f6c2b2901b1fc20f5411890208fb723541188fdd07a23f7a3ebc3bb07820efc3eb8565116a40a23ebd02d04623f92173c3ad018a02cc036806b00be036c17383bb076a0f041df87d70fb640348138f97205a08ac23c8fb70822109c01e818512e23cba3edc06b0aca225a3ebcfcb0aca3f22173c14900d63e347c783d10aca3e2a0b1c1ab039601ac03482e702c63b9c0a58eb682c701a420b88fd02c60eb44ed8d0b1dde3bdc1d784391dc2251c1158ec113a601b40348ec903823bdc0358ebb0186030402f86ab04623b440c280e105021f5c76c834705d6080c51a87db22451f5e140818500be0bb41a682030fae42f24edc06900d60edc0a58eb893b31d1c4ea49d3922a1a724a3c027002e12cc29483908e3f0c6438f49299dd60ec477142e78356072c47e81630046005c494894720a20b9c08d49718502070412f80e701260e7436e8a3502bd251e0348d0b127733fc1d88cfa9253072c0d588fd075a24340b19051122b0b9c0b94163818a0304035816282e7008c00b811a804301a4010817292231974869907a921f008c00b8122921b009c00b86510c9e0e5247ec745109622fa47ac027002e10942598390804303140368069004e42e4010818c8f6b1ed410741ab8356234a479c7b911c3422c83d48d591aa0f441e9901c91ab40541ea901891a33d8c1e88f64919b1cf425641cb80d2072c752806b1e7205347b248cb877e0eec7b541cb83960efc035887e839701a40358e9d02963aa20e4c1cb03920c52463c3150f6d223675483b71d4d06ae2ab8501035622341d680c5016601a423e8eee918715ec149481b8c8a18e426c41298502017c40d90a90252080a45ac2311fc5223644683bf03560eb406280b308fa01ac44bc1491f292236419888d09fe2402446c1ab075a0314059847d202916fe84582e28b7716fc31c85ba835706ac1e8886890ff052479e46ef891e14ac37743ab8cae1a820d5c501035601a477341ab88b6117c41983b707720eec1d789010d021ee43db873d207a06ac4589069095a1294311848702861f6c036806b00d2017c75789070d4a1a840c3828d0b5a43741d541ab90fe20cc1db845d114e1f6c1d783bb08b6117c1d6806d00d206ac7648ee1070e1784118822b0b463b4476082810382061422041ab80da01ac0348eaf1d6a0e1c0d585e1046208ac2d18eb11d5a070440a487f87720edc1dd80691ded21f6196909090ef0d6c1fd48739042210c0ee88e290db422c16e423d847a1a02343c5df113504b600980050d0d04a60968129104d21ae0978f9690d301ac1dd886782923e3228dc2c30a35219643284df09e6224a432c89709c222e2431c0691df216b47734845a3620ac2419c833108920ae06280c100d6154c415855090c30ca4182485d90ba22e4280889290bb13ac277889690b701ac3b2484590b601ac7cb88450292212a42dc84502aa212e03580691dea3af42628ee8908b0c4403584db10fa06e445c4833818a030403585530aa219b4415c49709b1209601180170239208e4118fcf1f8e16947e84823904640842d39022904716a42d69030903f0cbc840834f080a1f5240cd08b05bd205e036857b0b7920561408440886b10d40af481383821db6147815e8c230e94056815e8097012c0728078805b007c013802d006640e4119435587fa18441aa876c901f018c0c9881a901b17d4572480998a217f451647ff8bea31323fac5f518591fce2fa89828fd31fa4087811313191fa6494811115011f7e3f487df02261fca3f4c111021e20c23f3c48f0fc319d432547dd8d56416a3d3c6230c4a1e9a3e6c6570cf51f1e2bd87c6870b0b4c08b828a86e70dcc1c28034814f006c05347cb8106021c0fb82788f931e0c26747c78ba241b23c2c35b104d10be05f80b10112020c217477188de15c2285c5d707d108f63dc908b041d08163b88311040a08f44398785101e0c3440682cb0cba142c40987c589fa1e6608987bc8a171e6440b830d101a0b2c04287dd0a16043c0b082df1e620ffc09787c3102a41243c888188f7b0b7c3dac3ff0f8619fa3d8c1ef04e91ebe161810f05bd142e0148019061a046a11ec311040a1dc411e850b109518ae33884d88a17197404480290032021c186882b0586046c3f3810f05be1c9c39783ff0f060fc43e1904910d218ac430879910ce1e4443184f1025e12242678f351e76142c3d747918a4e1b8a315c08909fa129c13b848510c618ac433423d861a1dc43c887b1047a1ffa3d8c0290032046c04387b11e6a052c7a947b1810e050c0a88f7a8f2300a400c830d02361dc404180850f221ec43d7817d02863c623d8c30d0052006408d8791017a) (ReplayFast.packedGroup 6 0x17d42f98c3a973f17cc5cf4cb58b8a19f254bca730bea2a5a653d0890955329633885b6994717cc63e497f8be617d44bf4ca183de09ca64ec2c322d93266295841f0896086c249849120b1325e10782df05862ada4f0c32513c131ee1e7867e989b172c4bb4c47a0b2112c2194c1f8362258a607c5030a0a303a60cc0c9068d2f9631186a4978b140c6084bc18e821ace32b86b2975f03e408d49db93b6335244fc011113d241e48388d30a6622fa5c0cc2919a2171c6654b7b8062007c0904b6b8be6332a170c2c305c111c623880cc96cf195c4eec11313b92d96331832f0d452d8e33884d28d9b15e432c86cc96b3083c84689d48f771eec3e84b4f8c8a18e42694b4ba0f641fc3514b4986fa1f1a59cc67f165b1ee42b2d08b0e7a159258ac629094d2c362ed890c91ab0ae446a4aff845e09ea57cc60318412b4e3018cb4959b180c6384ac58c062a7a551c4e909fe2fc21e7c5bf0f71058e0b183ce952717cc4b14a8d8be62eba540c11113b929662f98a92945f426c2564a1b865a1a8a35bc6b720fa290250cc7470cfd284e1cf85ae93cb0d9c83449e1857209ea2e9c5d30525276e2f98cc891e723cc81d438b871607e60fc82408f771eec4ea4971938a045463a42af8b520aba4a3c1ef04812456008882c921b07bc12148fd83de0a4a46ac1ef04f5232e00887ee9123004444848c78bae16ea45cc75d138522be2ee8242912f1f9c5f0488d8be63212434c1b517cd137e27984f509be30123f3c5f317ad1d7e15d827a8ebb17cc4dc45598abe15623abc5f318d91c4654f8603154d159684484a68ab315747444555953217cc550435588860d5228cc6630e2101ee06a807a89a3038c15a442d889a1d7a20dc65b09a1024e0218092882715943ae41e18ca21f9a0e6c03d03c106662e2875683270384216418d81be106a0c5c7910ab10246020809082ef0cbc840416d81d2026a0b4c0d10825009e3448175006242c406490590332003a010c0250186094401180c1213e4364035806902d2059c0798177004e1a240629059031a10fc010806d02da0a040c981cd0aaa12fc0c5800f01be14641a447cb864e1f2a082c19b020921962d6843490bb01f403f86b68d931b240b84825822609da40ac255013d114e229829f0c3510d60968434901f203c66285f918a1203e2fa85f3188d1346271848309a119962938258882f199432d866119a5058e0b18416879f058c77983cf1ded058e0b188d48e9b307c3a68c188407070414682028adf03942b7411d809a03dc08e47d98922093a3ebc19b024918662c18034855f195c85186a083ab075415746178c2e032c30c476d89ca13ac2788c668ec31d8445784e911591d8627a84e311711c6e23d83e48d9b231c33e44dd8b5a1db2008c4dd0022053c035806902a23aea361c6dd0816078a342c52b0411129624284a48c831b343504637a28a1c6c3b045678c9e1f722b1c17d02f23c7a2acc06b09b6031406086f50aa113760a1801088cb18ec324830481a70f34722409182fa034c048440f8182008c0b7439ba0da0e463228208839714ac2478208835719c42de41938a5a0314060806b00d2009c01186410c6e1a240b490b9213e1374266840f116d024e12f809280e31b0c232405f8382080a008c05f075a009c0118017002214a4293839100e204740c941298cb619fa038c023002e047403480711d4a0f2c7af4071877e0ec4751401180e2017c008852d0e8a0eb406280b308ee1094094885d032701a47548f65076a3d82094c05f075a01c406280b308ee14ac412407180be00442968745111a01c409481cb032621a480a4193875a01ac43283cb07a2400c7c584b3098622b2094c52d00e21d141d68069025221941df83b709820ec445684b31dbd04a603585630776225a038c023002e149c08e405f802214b43a2806d00d601a43eb805f00e2064c22281ab02523b447778ebb1d92038c14084cd0fb208ac4078ec12152070410182eb05da3b642b188fd0acd04a60c981ab0a5a1d141d684c110ba1d14094419380d2105c296874500d63b947738eb71dd6156426188b902531a142b3407180d601c409483d1029a3e2a094c06b10cd01c6296874500da01ac2228163077e0eec7e48f951fc608ac0c984cd01b63ed43ec8071038220541cd812880bf1f5c00883ad018a02cc035805f119624541da83c1077e251c4868f7d1f123e6406d822b1eea11e401e8411084e06244b88f1a928f14b43a2806d00d6251c7bc4915919601ac48681551f1924360a488ca91fb030c06086ab068d232e008852d00d601a44658ee71d7613343a288be9197004429688cb0e8a2454486806b00d223f24e9c3bd07923b7248ac52d122a1d14035806913a605dc67f8eb709861a74342c6850a0a23024e9c52d0e8a130445f48d18c8a0902465c0110a5a1d1403580691d4a251c74e488d911a232c468488d80d2223475241ab80d2058c20b81ab076e3bca3ebc01100d608c43eb89d307820efc17349d3802214b43a2806b00d2243475d8947899a22fa486c06b00d20ef40a58ebe8faf14b43a2806b00d21f5c77388fd9d6e130c45f47d780d61f5c1ea88668ebb1d7480283d520111d761e583cd203915961da83c1077e403a0b1c3bf02c5158e296874500d601a47778ebb0aba133445c41cb8a5a1d1403580691dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45408386f51159132e4698349106a0314060806b0aa6211c29984cb1f1e04bc18488288997234c1a48835108e14cc06280c10aa61d64274806d1f96195403682af107219cc41487c9099620dc2e185bb0c02190241bc06b1f3a175c48a42af8b5a0aba3e4ca1905da1f24094483191a6235c2998531116d1d6618888d30362201a1a4c3490eb219b406280c1113e15dc3a288ab0aa21bfc1c085f911c51d661a48671018a03040088759113215dc3a288a50aa21bfc1c085f911b120be295821a8eb30d243ac8011113619d406280c10aee1d140c58551020e1bfc1c0882f058620c4451908f14e920c62fc88dc905f213c2fc88528eb3031406087450aa21bfc48a8577070220bc2fc8836869319b4469806b00d2008c00b8349108620c427a87588693234c1a4806b00d2008c00b85030eb304846cf43498cda22cc487866d0cea19c44788807022a216448580c3018201b443a8349041e0ccc3938f4d1eae40f42d687589be701ac26c4def858a0c5230ac03d059a18526dbc5230d39235619288d489a30a1426846d98bae1b62049c0d5012513762908db688af16b422b84dc883b149c2b8417f883a05fa461c1ef118537ae087820e9bcf013403c4de3a0da33f41b94ddf864e1a726eec2c51bb3043c3de47cd99aa17d462a47478e8e1f326ebc5312101374e04180890861373e0428089049136562098ee11b2a3bda6e6c1371035372609b84d89b8b0e1c8364dbf8af632d2105c57d06f241b20ebc57f03ce082c0eb4dbb8a5a15aa615c57f03d20a4a524c05b0241105e20b8a489753140c6154b8b9752138c27c8b8a9b6f15043844db384aa0d3a6d7c5410ad536ae31286a49b4702246d147e18d121f826d3c32d06391f866a487e09b4b11342a94a478656291a647c63b0b791f8624b87e0811f023c1264477816a11da63cc197027530de63c8c37191d368e1ae803484cf099c2be835d0481367e6ce887f90fe3aa26cec143029e3aea6cdc29d04a1366684187b30a120c726cbc34d1f450b9e1738ef68dcb198c3724d9587663b9a231ca2508c61b923bbc6570eee421a568c6731a92192a55fcabf15a12ab61968aac9a57140c6954d4d8206192a168c2d105a600d26a4c2d51a9112ee02b84ba9a930b5c01a4bf389fa140c5f94bd18cae3532320c6570c812b46598833315a12eb65d68d4918cd2e561c2828b05a200d246bc8d7119e14bc4624b8f8cea126416b864a95630cb41978ab089c313845ca8bb509e62f42270c4e109f213d45c74b3789f22cda6c9c32d06352afe197832d157d364620687d09b1f03ec07e864a9b1b0b141618ab499171eb44ea4a498cb2322a51cca39066629223ddc7bb07552fee5fd84fb09ca30126c5cc7509ca32424f5c4fd0a0a27aa5fbc4fd0a0a2fda5d4cb8909da2ea26c4c2db09552fee62e84ef17f5361626c859f09a5360632b8d7d8cb6324a58dc6570cba2c6a6bdc5c5153d35e631d821a9aeb02dc05a83469ae7171c66748618cc2218261bc3f3186d35a629b8d689adf14b40bb4d6d865e0d3a6b4c48920e1359e51881dd15491866338864b0b03160430c4a1f8b06287a430c783207a122429b84cf0d4a049c430477b8cc204bc0bb877b099d286632b8a188d67089c35987d08f931f243db46b589d21ad236cc673042616042de4407880e1b6231bc27f0c6d14ee071828521e50cf6116833d0a752b4e5698cbe945b0b0c08982de944f28b42fb85f3144d35960bb907f144928f63308663147911c623484709ab7041c2564d578bbe02aa6aac1130ec5353e05c85529a9b410433f4d498a022fea35ac65b0d6911de06484769a8f17640554d41820604f269fc0c908f534e6008889a9a6b12242979072988b044c6224cef88a209a2652c57b19491ea608987a8943f08342de49cd89fa33ba23fc47f0cfd272e4e589cc8e53193c2bd872893e727cc50f4d3383e6090a634cc730bee28225d6c4f709f63052551c50318d113865d684ff1711137e27084df154634ca270cd391a6a138269ccc5918ce13b45f94d3589c613e460044e1982a13846404d3398ba139c5fd4d2f8cae197432c8b10950f140c2788a869a5713c42828c009a53156c2af8ff88abb3fdc2ae8ffa9a4b197432d8ac2988f311c2184d2386ba09a24fcccd70bee28ca404c8090bea17dc4fc445d88ba13fc2b04d2199aa17dc5184d1d8bee275a68dc63b04c927ce2fb85f513e534662e187069a2b17dc5104d118cf2270c686cce719a91bfe29186fe9a130d741334a2d998a17ec5164a1f987a17f450f4d058ce6160c3254d01820e41ea67ec57f03ce0a4a67cc67f03b20f3a627c6570cb2313a570c5f515c1146e197851a99eb044c2534cf180ba0e52350c6030cbe1a82677c11316711e8e31686310b6d1d8e3d184ac86a30d443b14ceb8a661a82635c39f0b9213b433f87bf075216ba509c2c30cce0c52503c5790c06284a4f1c5f713c5280e5018a070bf631aa503c5f71407280c2f98a0699a72894130834e996b19cc6694c9d993a40ea622c7a3104929d632c8cb4944b0b0c16e49f799ce32ca4e5c5f70bea272a4c6c5f3131927d64fa8a250bf617e44fb4a25944a17f462249f58bea17cc2fb89f4939b27342fe8a7499cf13d4672c11516710aa6154827299c313d459c4cdd8bf22f52669c2130b792ce63d38b389877) (ReplayFast.packedGroup 6 0x1c7c0f14b5f8202353221dc43b20a52c9e1148f008e6f128439b4b11833e04ea564c0dd00e52b1e1178f069573038c23348b58b52057a1a8c5a51e1637e41d9871706a2173243cc07f11691c7620f8878873b0e7438e46db8db620da55ac09f037b0d340c381bc955b2ab477083bb20152ab61d783b51ddd2a6e5d6850517e522ee45d8b7d06562c4252ecb0b17b20cac5bb49fb93f62b241998b2893f70cbc1968ab6920b22ec197832d157123ee81d8b0a91df2b1c1998b2691cf33cc1a68cf691872ed44b5811514b91f662fc89fa8f931f243ec44b581be12d2454ce971cca16b46f6487580ae193c328835d153503663278651003a0362405c80b0b4e16a4734480b9be216946ed45138336144c85847e38226044449746bf890a1afc2864551865a0cbc55a408f8aa2023c06647b181d6379a3c2c32f15591dbe5af8af706562efa037c77f0f1a170c03781ef04860df43b7406f913a01bc2e185c9118623ba3bec1f10ba51dbe45485f511f51b0e24184e3094d17be04180870ef9158e2b186c282a70e04382870a829b14ac1c38dd282730e042d040bb8a4e1b9a047c689017e02ec0448085011d02c604180870d2a09e2037c06f061e2412037c0b1120a00a405d81390f0a01bc0a98d9c82730064014811b017a02ec188814d10161fb418581390fc60d1c19785ee829b02ec0418029010a1b0c0a6876f0f0b0c2c09c45ef82923cda0aec43f0f0905660ac815d104d0afe2d48eec8163239c3bf85c30f6217bc102857b11fa02f405882be8bdf1ec411785ef11dd1ec63bf87b10f1917be05e80bf0c4200ac10a88750b5217ba3d8c083010e1ec26fec12f1e6537ee1b587129bf33c042c78f0a91cf0c2c48245ef817a02fc30f80bd005608540448ec7010e17bc76685a511cd17be76185ef1d9937de34980aa90eb3bb42d38ec4872314ac1c383910dc11ac6018849b0d6221d412341f9871a07e20f4c57f03d21b820f5c32703d609ca085c2c902160b7a6f9cd131be63a0a6fac64d0ca2194c4b8c971154917062e085e09be70eec7324db79af62a62436c79b10da189c2c94d2981ba036c70e4d238cba434c5124bf78be62fda67cc65119f2348c08789909a4719443298a8299f3193432984fd022604444964c799ca20ec47324bdf851e0a047154b2b8502057a565cc650ab6157c73f4a9b88460e5a072c3e907d60394357c4270d5d257e327864d0ca6257a511c64d0ca231d2500c4fd1377193c3288c6d0b8a31c24afca9b022a26ea489c62d0c6637ca072c0e901ca0faa487c67306090aa61959035069e08e4154490b8fae091a483c1070dc523c6295838704350b1e16382de91c709fc1164461869a0a0c23048e18ca21a246db43ab8a620eaa46cc48f0dc6086c02d906491af1e4429388cf80b6086a462c33305960c6a45ec25f01aa417a158c72105610276029809c849f03e407e824e91772f7c5958333159521962238864916f034403948b3830e03848e447238a5608ea361cf1102f63d2219dc04304be1b0c04941bd837a0cec39148ad915a05540a48f7c915b3ac40a58ed0873b019c1ce8408914b363c08d48a38646046a450c7910a4e067c12c84950275059e013816691330d6c21f83a4912b02d406484788207040c0a048798896348a409c01b10250c76165831c90eb066c0b740a983860954054481380620e4a2aec9af03722592220cd290ab903fe07f8c78802704fc09e80b5003601e2006c5a710261c4c1b585cc8017002c1d2800d00261102429c1b90362257a428c84f17a606c44b6484f837206bc4da484b889210f42b045d38af6174a423c06300ca0bd2422c0f70279206608988189073036c4228072906b33e4121483380ba07ea418c6a901551ace27486b29053041c33247eb822212b23ecca0b09ee288a3e4c50309fa28023b0c52b08651d663548264800701f400080031225118e33184628d8b198c36290808e9701848df43a3887e0d6c1d1471b81e2060c0b546b581d2112c210809b003e0a82265c5230fb1115e06d807282e719843628226818305cc06280c10aa6234c03584570e36132c35a871b02e603140608553106a1d2c41886f5115a1f2459c474b80d601a47cb8ef5028a3db238dc6b50a06234a35ac8d308ae1ad4299883312011ad635a88d302e6230441988310dea13dc45646b582e6133e03580691b3d132e299884b1f2e051479f445782e62314469806b00d213ac6cf440f91c21f3a1a4d07f041d080610085b0855f19e418941238246234c0d881b90fd504ae22381c108ad048e32a83490eb2132c41481230e3604ac46288cf091205c43dc87b721161e0c2678143041e21e2095c71b024603141a480c10aa620a426588d30eb20abc1a5865500da05c450c86410f6e18041488783081e16ec35a8d6902551ad600885d71129103e50c8641052219e41a586550cee0bac464812b82e206c43db87830f72422c24486b5099e04ac0a1820f0e950abe0368fcb20360abc45e867310a2103c50c471b86921c6c3ac440f80da01ac7e582ed1f2d048e20783490eb220a406280c10aa618ec12785230ec2008c00b81230fbe3db238dc8d309d21c6a3fbc11520f51c6e00888930c76031405980690ec21cec450871b0022224c1c087f6906f0b1418e47f78bf222ea3e4c7c90fed20a61a489068f93)) (q (ReplayFast.packedGroup 6 0x383c27081ef11fa09042e183651c0642043a387cf118623345da4e0f8cda134c26c8ddf8a5a049c3624bf38d36383470787090a5a2fcc2a08ddf197d2fce19582cb17e605da6efc69b1c1a383c384852d1c2605dc3e787d1211610346ef4e13836a271a707c3271c1e06d44954e0f8d36382454a4e0d864a2b3c70681b5127d383634d8b031c1315043844daf864e0c9434d8dae8fef2d543fb89509b5f36bc5b5cb6b19ad36be44b8daf1c0714b43844daf9b5e1f3c3e8908b081a15546778ddf8586374e2cd86e49b5f05dc677cb090be62c4a1e3c4970d360c9c5d383c7064e33ae19283129883025c08d472399aa335c32b8722843b08748be8274878f0c9c1e34ba78cda236646c84d8878f1bd424b867509b203dc1e3490b930a2e9c0da8c4089ab0adc15d808e873333ac1cc84d508221bd4105869b092e242c677870899cb374c5e681af136121a665e8869138913764ac81b912e513566758399092e1a6c10d83790b2a0e3434a8daf064e13746e783250d32236426a8de30fc20c4a26ec4970cda1684371838d20ca13621cccceb09ba1a54336839889bb17d467284dd1c062dfa26ec327154a2a0c27a8a9509ba15046ef4e0399ca17d4192869b0d2a380c4e28be7036a36bc65e4e03864a31cc27a8ddb0a5a15045e789b3197e04541a4c34910f933967018e090bea31cc67289c29c1317d466a4e0586ca1b1a701c5f5064e2a826ffc32d143129764dc8a9918da339466449f798de27dc4de49fb93f629726fccbd7037232c26f1c1231055377e28a84da99d71a5434d8daf19d5376e34d8709892e1c2428a84d49ad30cb441b4ceb8bf232c44dc8325036a2f5a626cc4d13712d2e1998b4a82df05bc1244c8f8666420257bc65d0cae2bda2d8c65f0b611ac63308cea8807100c3584a238c8a323a43bc43f10ed07d619381f4937726ec51148b7807222da38dc1790e35105e33c841691af123c46b46af81d21aba29dc527047510f621e853a98d7196c6354d058cc235a25fdc0db0d3d105e32b841697e32fc45fd47718a521dc2606c2d51a092ffe5ff8c0d0a663022556c05921090f1e08d811f00b61bfa1e1c3c3155a0efc1db83b11dbd0f0e1e38ddb07960f0c7724ddba0060f4476e43c7878e40126e9c1b10372259a2a7c32b0a9d367682b844d016a154a2a7c2cb0e1d040e081854f04b126262ee89889b130df4486c5dd121935ce2ee8ac89a9b1b8432288f09a672d2412d89ca9a13193c82246c982221b2436141bd81be06f21e3c3c72029328619282b9194132b665681611391331e667860319a932ae227847c8b6315e430185b08b07160c1284bf18a0a13c427e8bf098fb01fc88f4c5d860e047a62cc4d901ee361217ac12f05e930ce2f989ee97eb1cf46c487b297e71b143e7908b0286083a5ecc577163d1eb63d69086977f13fc8434227865a089a0dec1bd03192eb627e8bf4972f043c089895c96fb29041718b7b821e044c4a54b279032161483a801d02352b261be824282eb42443e790830f12425a0b7c16f02ea066c1234ac780b62dec1ca453f80b614fa18bc32b06662e5a054c0df069a0c5c054462f8c5e0e8a0aec08102b92b0e2fc85f5198d242e485876a95731aec0fb824094fb0c9c0fb8b9482db014c0b64a0f95622b0a0ccc199141e172c2e48cc2941f35cc66449899bc633f435d83731a651a161c48684918f084c46348798cae32aa378c3270de12066018801f02351f6e0888113124d1dde3bb8111022624aa3bbc991021e2a0a3bac7751312043c53e47758222044c492474d8eda1d3427e850318b1081e1038f271e420954791474d8eda32043b684f718b91c8e5bf89c31542377466a43c7955a0f1c7734287850e21e2389c2c31bb11c3624788f08d8f045484984ac8abf194c6ef453d86f61c8a230c6390d8d10ee61985f918f90e9e83f908086a317dc507433f86660b2c09784f10eed0bb616188190f7205c20fac1f502320a2a12dc1ef0ba5095e2118d08833b037c0ce417d82fa1182103c2071fa6096c7d8420784be095c7d741998e9a0664613400b8016081a14fc25303a9092e0e0803d1592078c19f86d4833b0a14891400b958e067478780eb046a3c54037806900163c3412582ed1e2e113c06682a3053e0a947818f051e121f6c51a8721102a2c9a176cf0d033a3c3c11a8f150452033c1a8424b81d608d478a806f00d2002c2d485a51e063c5c151915a833b067411a8f1504963c341408439077216a455c8775223228d429e424b8abe3c42103cbad1d35067e1e08716833b087c7814197831210ea01bc43d0522448a005cf0d006e3bf40ce8f0900163c3c21c8196806f052c788400b80163c1c5d6822f1d35002e5df8f15175a3a6c5be8f0303020a0406f8037075a0f747888f0d1e1616a41ab800b040e11143898f132306067c1d384c51df9013e1768202806f02d45be8f0305022efc78a8bad1d36031c0678079009e37e400e80371e0207045ec815f0e1a0c640f1825304aa092c7824bd98b523c325dfcbad046a3a6a103c0ad16fa3c0c2d48445040e3c4c0cf81a11dfa0bb47844b7d975a2df223bc41f08ed065e7888bad1d3606040a58efd032e087c11782291dfe3c0c7838f0100fa0194146834d01be09848574bad82aa3c425bec21f1d3505060ce814086a33c2c1ab83508e3f) (ReplayFast.packedGroup 6 0x58441b8abf171e046a0f2c15d064a000c0e181e50aee2f5c137c5f9174907962828b928387170c01588fc8347170c192896b034623f44b141a38b9617e44ac857712b502fe43c91308057068c0ae81b7064a0c9c020879111ae00ac593863910b61aec07b881a80570d84042802b017a02fc03787ed10be22044478883110e161431081610c0616547d641a3864a15ec44b417f864e0c9452d415d8732000c0208327064a1a542968547216205745d584fd09f62f240bacd571719057608f869502ba2c8452a895d02c20b140878175176a141416f8b890e4e1cbc3b8878707de2e640bf851082eb043c4188155046a3a7a0aec69502ba25b427d839d1aae25620aec69502ba13f427d8b311aae2c720aec48514b6058428781150da61e2a0acc16102e904ce1938708821328dc4988115155d03ce03d8288815307940f6803480f701ec4b683331265000e192832709ba000c02083270d361a54129811f0732151c2a290b1015201ac0798f491eca01f403385710ac61ad4135827104de1abc0c18f691ea63d2c7aa8f61087e0d6c13f81c3008e037c0ac863681e742c419382950eea05847d38067064e0a543ba81610f2642c408f869b0d2a15c42b186b504d609c413780e9019a09f47d58fa31f423e7c06f80450386068c084815c815301041cc854721620c9c08f8003097e0c9434d869501520d041a2829705d609f415285710ac61ad40798295059205843ba40f39e923cf47aa8f711ed201f40c180f301be110c09940a98732151c001804121620c9c08f856304d609c413780a902f20b260a18f7281533d247ad8f4b1ea602a47aa4295821e044452641b7891e1c2a07dc6750ec9000e0208327064a000c4978695123a247c34d81b7125a03ec08f8165891e2e9a07dc16501f506de34d8695080505960938791124a20c4185891d123e0cb41a0891b1eb60b2c33182f30d8a176c11587351b321fa42c58fb281f7247448f832d01f60d047ad8f81028a145418940fb923e15ac2968dff061624b2001c041064e0c9424b83990a5a000c194834101f62864185895481f70e641938041092e14b407d8dff064a000c1a0830b138903ee34d86950732151c192868f0d320c9c02080030ae20d1414b83410d7a1354247870b11ae1e44357811b04ea2e3c4b385991525000e02083990a8e1a5434d8325064e125c12985710006123c38588d70f22033c08388f5023600a407b80fb02ca083c1ff87c3210e06dc5d3896a836f0cb40d44165928a05940d4ced902923e020b2c34d065e22b449883350cea0a5418240038a8e42c4296811f02ca25344a287e512962dec0d481b7090a129c7ad8f490d7e1e041988f6507fe10fc16f82c700060b240ae4165823e135419681651eb60f1c0a78515906208d476c44dd8d36123c46b879120ca2e9c3b28675062513564b0895d172e0e9a24bc9ab12ae0b1424b899511ae1e44083811b05be03dc1ff87c30eca1954336867f1391125e3f183a6880736ec6ff43c7935225c44c983a712a9059632b867f0f72422c5be816517e6252a0b2c6570cfe1f0c20287b92106422c162832d041e2f046ff90c906362f44089877502ca06dc29c828503861fc46cc85e918f90e9e849879c873b25844ae896b16ce247a1ccc69b0d2a15aa1b9c32f065a28da153ca4714a10a3643e909d1ad1023e6d58da680f70cb4195894280830e9c1858ddb0a8214b41e38399064e0c9403d80410806242c146808f173206d44bc428d973a0a9c5a2408f8b861d1c673808e808301ec0208ddb0a8214b41d38675078e0e6424b869b1b9e0c9c192828d18560dcc1ce8403921613f45d4439d811e242c627867f0f72422c1ce8b1f1bd6294a1b9c68f0f8e1ca440b82d706e50e7615381b516890a9e5258dff18610a36407807b8082376c2a083c7064e0c946c4807a812332f427b8c7480f715546fc85f3138631cc6868cb880830c9c1d38ddb0a820f1c1cc8041061601ea047c94912b624844c38985058a1ef203dca9b185901066ed8541064e0f1c08f83a70cea125c020830b153601ec26c830b04b60c9c28a85630eba1c8a03dc3a70082125c34c868f181a1a6c2018ddb0a820c9c6f18dcf012e1f846e6803480831a6c6ed8541064e0e9c6f1854b0a92135419283c7023e14b433a8399092e141c12984d90a2a1dac18582fd05fe2a6c020856304d6025437e808f054e180442886410d4229aa020ca9b09ba1bf408f855d00823d547a78f5b1e923d9406f809f051a061c03e839c8083024438d8fa51f463c7c6cb8283008201ea048c6fb0df21c9436f80911e52027c79246fd8096108437e83c294f70d9c36347bd8cae37fc3de8b41022a2522525ca4b1bfe29ea461c5f318a51a863508b6f041e230c08a81b518cd2dbe5b781b516611a86393903d188606d45ee8be30d422faa621ccb719761a846604c319886261c6738c308e8f294c5258a7b14f20cb43a34bc1978235a2616ca770eee30b459c8c549b5f176c47e4bf396f62ce21d3c325074e2cbc34d8e0909c11c265ab8953022a293a270cb6d036a254a1d3ce0d064a1a6c1e38399064e2fcc5f484e106662e64529895b0e12045429683a7041d1386706832517e62fa419982cb092e138431c881b1bbe134a270cdaf1b120f1c192869b1b5e2fcc706832717d20ccc70482cb092e))) (q (q (ReplayFast.packedGroup 6 0x329a1fac011113601a41f288a708de048a1f7c5c50aea29d43dc879b06ca164c2fd81d90f8610143dc908311120c1c42b83c7903a0c9c154886e874f01b403488631d910cd619a8f828247048c03580c11056136a1cec0110d0d0e6e2668f9a87330cd47c04361983617dc4f64359870e14ac1cd43558bb20e0413286930e0d044608886c2869326944cc853713690d1632d8af6866b0cd426684c31fdd0cd67f884c51ff50cc624e849b00690c863f989c2863701fc0408fd8859312c424f42c798ea1b1c55241838306061475542c195a632e2146c1c1116903ce05a80c908f901ee079807b12ad09fe298852f180d09be328859c835b40ec81f8b6482eb12fc69584eb182905966638cd882b334ac60285011901041608287d70a260962078c4c109863dfa047c08f189217f4514408f8bf61f62020c70b0476125408d40038006023c4e281af02e9000e00181b902e9000e02080030d2a1a6c193816502ea03c40ac89a518c22d846ab8c0909f629ec1378c9482b31a5434d8165035a253c5a981151aae0c2c59d8d8d09f6056416f41ad8cda1a540d7898b022609941d384fb0bbe25ca0bac003064a2f3c020832501e2023c193869b0d2a06b45e48961164a05945d5827f178605d42798a7a84ff06b402083250d2a1a6c193808f179205945d58b2512c203c46a38b8d09e609be7028b0c835b023c1928be70d360c9419381ad02ca2eca0d6c32501e21ea43c083ff0226083c0d8894482b31e843ce408f82b206b4078827f011e0b1c27f823d0b92172c137832517b509be192825b17ad05660d685050082023c078827f02b206d4107872721ae000c3da887902c20b020acc0f1011e09fc0d6800304de05645ac89b484df03c4047827f041e0ffc3e181ad075a13fc5df8681212a0a344e041ad858e06e416380f1011e0c940d68ce117262ecc192857704de307a0d6c041064a0b1c078827f011e1a6c0d68139172506b6670820f0e4e435c3c382c5175625740b081ac858f000c1928bcf01e2023c13f820f0e4e435c001804113660b040b08c9a858335a465f4297812643ac897427f864a2cbc00184e0838b15dc407415b8f0a2cfa099c5f9169903c60788003064e0c9409981af14ad04ce0d880f1864e000c49383250372247a047c08f00820c9c07881330ee903c6193800301e2023c0e2832503722952099c0f1064e000c04781c509ee04cc1928111123e056c49741c58fb629fa0ddc5f514e506b619081bb035a14420ddc5eb176106b62988bb681e3044c04783251766043c078416b8fea31ca078c0f10a06000c083869b0dc6044c4c540f182660b14001804104a603c40b587fd136a0cb432b8dff210e2f4429c87ad1782060c3dc87c321063664202831b038a178c864827f01be31f20b5c1330082000c078815b138d03c616287f90ff626944d5832d1bfe421c29a8bc1035a06ec3dc87c301e205ac84184050df20c6c47190c8851b096c626415b8a6237fa0acc5cb0b9226b412d89ae8267041c34d86e30265023e34d8906805725a40878a5a8007000c0a881590056056c19582cb0d2a1a6c001808f00820c9c146829705be1c9c39990d7063a32b4152c14b0dc90a5e5548a91125a05848b284010faa36ec0bb428d82b200ac0ad86950d36000c193828d154e0cac165856b0a5a0a92146c32b02961da20bfd07b02bb1c9c2b5903d1add056e0ad802b02b20e642968327170a293c207817682b70c9c08387910e110566015832702fe0104001808f157a056c19683990a5a05640ae834912822bf40b082971ad105761968159020e1e440ae4159947e246c0ac8a4482bb057408a8aed02f20a320aec94109fa24d20adc1af1285023e047802b035e271a047c69b0d2a36ec33683270d3605740bf8325068200ac001832702b6023a152c14b0d89056e1978831046a047c0a881551d41023e418817f0056000c047832d155e177c27d8784811f05fc0158041064e023c08f815a811f04241528a3f123628ec0b084850a1e1e3c1fa84010fa6023a152c2c5022624d457381611b4e0a5e3a1840107ea1f545f2850e82b705fc192834100560104193869b0d2a094c7ae854721623d1c14b8ab3109228dc4988aaf02b6121415287270e9e0b1c1a781b30ece15c435a826b1eb23d4455d83f70c6d0a9681e87870d4e14342f28aba852f00ac0bf8041064e0a5c49b891b041e1c9c397908b207a1e1c1f887510d4e1a94864865f126a0a14242850d095617941ac841906a90a5e0d7802a852b052c74e4289810609d2138c5f514ed05fe0158003064e0c2c0d1817f035e265427e89c883cb1f8c4ca810f150905fe001815102fe00ac19380030616068c34d86951b76079413884fd04fb06bc4914271835e24b20f2c349038706bc4e241a391ae1e4408d80f701f505fe185869b0cea0c9c0ae800316ae13f45c1415d891e2362015c68f064a05740bf802b03861a5434c869b064e01040b28791020e235c0d182df0e4e0ffc86b87c303ca09f4138896a84fb0b7c1ff87c30e4e1e1c4ea896d179605842b5852d0a1e188c89841e59666275459841c385820b0c16281e11555068e192869b064e05740b281a31662070c59485cb0bf22f6458e41a3864a01040ae8791020e1a3c34c869b064e05940bf802b11ae083c39390d703460794138cbc917d6) (ReplayFast.packedGroup 6 0x9c403a824f070e0df41d3c5c90bc5093e2f4827100ea166c2e48c23180630a430184f109aa1904609852d0a6e149c605840f049e0e9a2cdc5e91b02167403a85c3184214142cd45e984e201d42f483810aee188e48688088bd30df42e485e91845178e2f18c228bd309c403a870d0bc50df62ce827100ea3334610850506fa1674668865700ea170c2cdc9bf021e20d20f3c49503cd0df61c387fe84e30c1c03a85e90b362a7c2e48a69154218841be82708c432a8448686198bee273a2f5c5fd18ad17a64e68309176606bc4c845e38bea2fba008c011048d167603a859b8b8636fa2cccac902d516062c08a768b272d5c4ee8b688b1313f42818c6483e7308c2fb89f083cf07cc0f380348603170c12141358afa15fc08b4017860204d400b4585999a17dc515447b816e032c23d45638af61eaa26dc11706c10e9e2b185c30416193c037906d0c8a18fc31c83a681ff03fc26d45838cea37222c0c5f51541158e03785c304860a4c1c681588abb0e1c38288f08aa7148434e447f8a6611fa228c4cb08a205be248852302de03e4124454b816a353a2a4c6510c961a3412c45398ca21a24248864a8a6b144c01a43ed87060fb4026823a8a3f0d948334515848e1a5c325429d853a160a08bc119022d066e2a9819b0491144e46782588a23195c298847e874f0e9c104449b8b96126a270ca6d0b962a72094cbfd0b9631ba03ac67909c204a403a81990b8a19e428889cd0a29144663885770a3d01d6184812909c2172c03a8b93095306bc4bb44718be631ca0b8c1af137d04a6184817102520c1c0d78a5a82e30c240948171035e2ef20b8c4f109c204a46c085128253267c28884e102e21ee43db908b02520c1c495412989e2196c094899112a61ed423885348253120c089865b02521ee439e84a918f514d652085891bdd147e2fc90628a2b0c1c6bd4513821e144a288c5110a2a0c240d78bce8a2b06c428845138b1a31ea288c3090a1b26cc0dc89688953163c25444f38a0613c463f42998be6323203ac67500de170c10986d9196a231c50f8dcd169e00d48ae807505320fa402e823689c30c245eb81af1371045e08b803489bb0cb45e844db81ee158a26ac53309d21902267c9b918da339c54c44b18a4e15aa255c5290ae1129e0bc86c2893f2ffc29885371801126e2f98c24863b0ccc81e90d7063a42020b9c12f02e50c76296831d02ae132a24bc06b18390a1e19982cb0cae06b481d87b90f6e1f0c28c818921061ccc2028449118a0bc486480df050d0c5e27e8bf882b7056c560815b062e2c720adc15b06561e1456e4471890220a2112c48f04491096036825885770adc15d8098883329ac2788a628663140c609401180220cc21d3c011155902a600880a886c3004453e432380222ae2168c0110b01089600886188317004439b417580222b420acc0110d7504ae0088988824700446d1412180220b42066c011172903160088d488187004423840c180221cfa059c0110a3d026600880cc806b004401a406d802240e2035c5f3184501a61b085fb186500960ba815880470dd4417401796be04ea008c0110622030a008c0c3061a00442fb88f88023005c011811b004a004406182b91042133c27e818b1021009601280170046126c08d88bf09e2133a012c0170046126c08d80b30022030c15c809900d6208440388c11086043c005808d115600941188309113e2b2442c88731bf90096112801080430d5c095401192020c8c008849b0246048405980c1122601a41f4806d046e031423d802506fa10940104121874e1f7c00b8023024201ac034841910fd0e9e03483e900da08dc01286510702149c010c02110650046191849b018601b40348023002e08dc0ec83090022227c48a884d092e327424f811b03150c8e48085c30936030c19187df092e0c241d3883d01860c2433e87b9211641ec42b43238936048c01180170236062c060852706460f6c11d449d83ee09ea091c12309370c3406143a78cba19642eb8854824720f409180c30612215a091c90109360e9a010c0c300421f74091449b8cba126c3dc908b0f5e200a24dc0690cfa170c1f543a789361274253889f06471e442938323093e030c008891511260e9c184884c874f196c1d3432381861aac0108322894f126c24e852701861aac0108023002e228a24fc50509e2224a24ec8d3113e00440618309109a1974281830d122a1c4c3f7449b913e125e061801111220c24186884d105a13f432e83a78e26232a145c3a70515110e0879130883313f4458440f8a461bca201c7590c7619921e3d0c50d9e115a150c50705410e9e3248208873b0b0c331832f16ca1f3c3e8908b081a166c17940c380220e74061889b0bae23aa061c3a7018601b42dd80c50c390e9e475839d873a030c2d180c50c3e01b40358069074e100c17b81551d7e16a475743a7829605241d3439d878e0e74480440380da01ac7bc8f8d0b523e621fac2c318890fbe8008fc10b523fd21e3c659078e004406280b300d2226c46e85dd07d20fac1b2838106fa22c423d84fd0cfe1ee439e84a520ce232445f85410e890f1e008806914ea1ee43e19083080a0fd41f783071136215c1f4822b078d0fde1958db320690f1e44485fb078d0fd62fc8a750f721cf484583f506ca34e441e83f7114e0dec45843f78226)) (q (ReplayFast.packedGroup 6 0x2a243d7899a840315e43038200859317cc5dc428b8516321a064c0c9055d07d62fa8b86826b1b840a68134819303240fa81f10f1a20243708135826a0e42145c54f16f107d651380c98cf2032418941199626164c4e140c9850e07bc2a282d3008219ec33c81191a9a04841bc838d06c203240fa8b03036224fa0fac7b70f061ccc1f681b110a634d40dc896082430c9c1c283230482191c0fa411983de082c3e586510a4e19dc08c8379071a16541b081210a720b243258235031d0466193838506460464145420b8f96082c6158243071a136a143c2870be62f842e2c1af13850a1e14389b7035e2f522cec5d119490d7e2ec846085930d7c1644599850222f21b0c7cb06c1164e32e87128a8f037c55a428f851e2192191c7cb0645151604c82ae8a8333942f98df8899f043c49c445189fa14145c44095812a1d7a15bc01f012e016c6234279835e260204cc30d013109a604b816f84f609e415b82508133133c12d8098819305bc13480c9024a114226ec05b072d133e3be8a2687db31fc5e78b030a9e2db21f1c3e3180e138c5fe43e389da13e462f43a783de20221bfc5f517490d166628cc31996093e30181ac842307c42cc41178e222a82020c2110082045c2e181f115920d141278320868b01d4267424f8422170c08b804103e22b24127834506df13f40b5424f8702093a1a2c2110b86045c564903b0f721cf42ce816b06ca1faa176cc850b8a3222108c099061a01020e2c12f0835054e27e8aea8133225c0d788b88083010404c8117068a36dc0a9811f15422a7c541877709fa2a9c30b86031ee1026608b8099008234ca04cc55500830d1408b80990b86071429383ed02a601041bd880e8133026408b89cd18e217146368c691b1205aa04cc11701322d2422c409980ea2c6c26e8075068a2c6c0e2811700de170c40783e306de0dfc176863707d619c403b8a1f006a12645b185450a82151c04c82110b7618042c984fd15d631dc3bb8b4a85db203c1f1811706fe0dbc1a28075163601bc2e182ed0ce2287c01a849916c615046ee859285db01d41d382ec87c7071408b85c307c518de27884fd18b50bb65848c6d05da321222cc25b10110d1608b81c5068a116431b83810b8614ac21983e71b12454a31bc345022e11641c0859d8c46045a22cc345022e170c22c859d206e2b222cec58108b30d1408b84591b12167222cc63702d613d422c463780ea133c479816b022a0c82267cae50bea2c4a1a2c555022e133c407857709e601d41d383448bc726fc2e289b88b3b01d42f144e980ea2c242e28b0e838b13a42ce85c30aba13a408b859d0b862b2423781c500ea40dc2f1c5e318e6344465c45e38bc617dc48b45e398d234542fb811509ea23cc4eb459d838a2022274c1c5144d0d162748636838b045c0e283450bc5137603a84dc838b045c2ce81c48c9313c4577447f89e22bd20e2c5e3022e07141a2c90d0d5e23520e2c117099e0714279834488b330fc2fa8cb8868b045c26781c5099e116408b8075068a11fc31bca99161223cc40781070a79166e54a81b1125513764c884dd127d11fe1d38a95151611fc55343a780ea0e9a274ccb109d23212267c59b099e17cc63984f5197118861c0890c8bc701d415745cb986a17d464645c986f614ac39d853d0e02124c24a8c41188d1676237880e8b3701d433c855514ba0e9e2c685f3193a2c4a006c58f00190c0648288ba85a719641d341298c920b4c6c241178cf201bc2e18129060206642ce859b0cba178c61588fd2096191c2be83650de2041c08b8bf909fa28ba2cec1290cf20664180807500de170c2e48b0f0b3a30ac47e904b0c8e15f41b286f10a0a40ec08381170f72233463843a78cb6197457843018252170c18085cb092e18840f783a7048512c62a084b08c4307cc2e5c1290b92172c66183010b8616740f78243070e0df2180c1290b86178c310849706022fe40f7824306ca25dc2cd82c309fa17a2310c5e3025201d42e185cb0b92330c54f8b0f18e207bc16184f904860d944df85e9822a1d8a2f1c1f30b3b172409485848b3701d456d42258bea2982094c12904b608922bdc5f515a9089611284968ac705bc37a449b893627a42fa89ee893717dc2fe8bec844b1414094825b0252172c03a8cc5044a0a1e5eb8b0911b6237c12982871995089603a8b0916360c3411241299012170c0948a270af63712112ca990e2626e2074c6510449026e07486af105e026a094c12904b6126c63444d5823e002a24dc49b09f207ca24dc49b03b204a403a9037193a3474589449b8ac604a2143c32f035a135450c41298b3a126c2cd82870251135630584d4850f01d458485a316ea0c341438bd689c3172c66544d5a0761f0c20281ad089235b40c486048253135409484e10bd201d42f18b0a8bd301d42e58add0bc7197426ec2c30f89135626a8bf709b9135632b80750b36135224dc49b199516762cd84dc899f133c658459b8b96125a26ec5051759135654c8b0918da0b0c3cc42fb85f608da1d3c387074e0df63ff8ccc84e312642c141538702149c68c407580ea09c41be8381049e054c1c0862086fb054c03a85c3060e36fc1804359949e2a9c26e8a5a860329a42e48a9e849f07c41804153849e01d413885e9070224342e18d8110122b241ac815303b2041c2798c7a849f) (q (ReplayFast.packedGroup 6 0x34bc33e41cd9b2a104c4e981cc844b27ac27d8a0a842300c41ca41c596ea332c584833f190900960e2802482eb05d461141c59a560712105c5270fb907d60fa8ec50b4a3b320fbcf4f028a3de20fac5a7057d07c67648fc3076a3f120f5c49f17fe09fc60b41cd882624a20e4c44d0ad5071628084ef190106ee1c38474835b07042cc8b2a82eb2be4614415f990206c44d0415382b203140f04147970e281c5d041398e620b440ba41359ad205e410741218bea2d1a08bcb3509da2d42066c5cb09da2fba034c489142500be3e083f90f7e0e842b084c707ad004e009802f00d213c428284fd0a062bcc56c8ae9160215dc2938ae3027217e45834069805e004c27e8069176206bc4c7406980d2004c2818505005e045c0668121035e25d2090c5270aee04e413c85f9035e26da066c65d008219f43dc908b136230443d78577154230f44f985f9019a32ba08bc02f17222f342bb8527174604e466e4069802613c40178bbb035e2672017c02f0026054c00985030a0a00bc034847f0e1a045c29381390af5045e38685f515bd01a60098505005e01a41088577022317cc57040698be61922017c069005e1974009804109fa044433e87b7207a048408b85f70269048627e8120826b27ac5068b650c0618042ce8a04824313c42fb89fe822f004c017806909fa280a088c01309fa01a401789e280d300bc00984f10a0a140c03481110a4e045c38681390935045e009802f09e217dc50a411186a21c344f94069802614140178069002613c4446406980d215dc4fa402f805e048408b801309fa010409a8111035e252a09ac1f7002611442fa8d73173104860098121022e13f40d7898c8243045c00984fd1519045e0098505005e010408b81110242033459e41218026141424b8117035e004c27881210aee25fa090c5f31335045e0098505005e045c0fb8135019a07d208bc0130a0a125c2fa81170aee2e7a08bc01309e20b22066c1f707020482017c013008200bc06684fd04fa13f432e867d0f6e1ccc3dc908b058644c43d781470dca2652066c4fd0cba295408b895c805f00bc009850509e2197402086790a4e19f43dc908b019a057c3c881390e1a041c83d822482bf188420c87af12dd033632e80410cfa1ee484580cd0f22041c2f9907b14ce17240dd40cd8cba19f43dc908b0be60c8a017c0130a0613f432e8041005e262c08b8a7e805f004c281865d008219f43dc908b019a00bc29585f514e21ebc4be40cd8a0603342958c3a822f0b0c22141118cba19f43db873305960cac0a582f2805f140c28284f1022229940178c00822304e43738d01150d0336281865d0cfa1ee484580cd0dc6041c83d8a58819b140c2788ca2813306bc286401380262b3c015c1af127d004e00985c5005500be483907a80572f84009c65d008200ac04c867b0f6e1f0c81e8405002600bc2fb81ad13f100be09480138026044401580990082197433d87b90e7a03340af811703e2090401781c482bf0334009811100821974015867b0f721cf40f88bb3005e090408bc6450c8e18e462c86f0805f0d942568107005e1bc2066c111005617bc00980030082197433d87c3080a1edc81e87b9210607c433c81350242082c1c68379019a12cc1188235031e157c24e86ad0d5e15a4296837f055205dc5c2402b8222004c01580410cba19ec3dc908b02be010432e867b0f72422c2fb85f50392273a015c02b0082197433d87b92116045c3bb907b035e24aa08bc0410cba044433d802b0026096c3db903d0f72422c08b85f5039341ec08386ef021e260a015c0410cba19ec3dc908b14b600ac83d41ad82ee06b41278d6d0c12182c0c488ed11d218120e2cc77049e31c20afc5f718d228b44e74117822e2d9455341298bee279a088c2af01320d143f340c98142003a017c63d0251004e06481c500262ba457986c91279004e0e28c8d00260c4c143804101320b4c0e2867b0f721cf40648c6902220104169867b0f6e1e0c399812f083600bc611839f051500be2a788088027071464680c9038a0c4c04c804105a619ec14381f118e61ee439e83850906094c020867b0f6e1e0c16c812f0836004c1188235044207ac0178ebb1eea3df47bc80db007a0a040e481cd0e060c6486286d102be0e7c03943858a3e2432143c287144d044608889668627071455080c90626273457443138082071434087b921162a840648b1720f508462f98ad6838b07140648af50a8a2baa0e2c2110bb20abc04c831303e640ec3db87830bee161450a839f03890c4e157838503e21764189903b0f721cf426d904b05260d94323853889b707c411a82310442174409784da870b0e1415745d98192084402082af18b604bc009822b046a08c41108c690ba30b6412981eb0ba200be09e813f005e031c12845d19eea3df47bc8ebb0502073406d840b056108461578211101a33bc2a7c5dd03e22b222a2c6c9127d084610884db062514e66ad86f089b706bc4cf421186260844364903b0f6e1ccc2a78952870b0c4c04c83458be60d12108c2af01921d5c2ee821086272b3c33c838501320c4a1c2cbbd01923494020867b0f6e1ee41c287830e7a04bc5d98111083625941cf8b9280273e64422801307db3dbc0a78ef6870b0abc3f385dd03e22b241bf43618bea2e6a193c5dd07020fa411482428647) (ReplayFast.packedGroup 6 0x9f42ab85471ea900560f7808704b6005c6c4850105a205d42ca85c3060e0284208864f012e05640778235078610a4210869d064a09ac009831b0a8a1a043dc822118ba1cf40f887770f3a01940e38f4b1ed23d947b080470029005e6c481ef04b60284129864f0b0e0e2c370824106ee08c4043825700060c9400b826b0846109c0a28013018a075c01a80ef022e14041108307046a317412541178b86185c20b867d0f6e40f40da83e31716286c08b41b5863640ac7f38fb9203e409411a822101c60d6c77c8fcd07761852040c067010200520a2c64f014207bc120823104ae176c4e28017084e0c9425581b4802f08c42ed8017060e193c05081ef048233ac12b401783de08c432780a10482095c00186e10bb636245f881ef0482021c1bb86e107160c1c208864f0b0e08d41108c5d002e1ddc005833b1e95005e0df8035002e07dc0e08ec11eea05147a541f783ee3b22163c9c5058e2e0a19dc33b1ea9092e3bb8f4b1ed63d94754824b1e9d06d65f381b51979095e34e842b04f5028631f86890d1e096c0f788fd0c2e0904050800f04ae136a050c231014110060f7816e87331fa4126897081e303c41cc431780ea09320fccb19049a2c220f9c5070a99068627689d081830684060406b92ee10042548c2700d6099c5f785f90bfa30740f789f080d712a4613806b17f207cc18b80dc83e712a40208c2680d701ac60e889d03e607a60f481f911e112a625484cc8a9f04bc6dd86c48a1b198c1788d91210113361888b9288030c1c534436f8e7a422c1b743ff898213347cc413587fe100409a447f9f8a130c7bb437f80ce020421f912280bf0a0402f41b18d362bfa04cc50d036202645e7433580ba11fa14acd9f02a2055414a41a986fe06a2078c0f1066915167678fd7076a3f52108c01b042114e629589f4889f113c30f40c99ae6032228fc38704850e461c880c884d305642cb826888b314c422c41f98c8a07e4036402d903200b2054c0a904e914760b286171ee114560d889c483cf008c6a681e711e104a60948be08a0726f454e811518dd13b650581151231138e28e8393046505e60bc91748513161c44b4087810e0a22256d177116d127e27e8aa283fb07f42dd449d9fe616b47df424d80820934249c58716d512262fd89ce849b17cc1838aa113aa1ee4845824c88b314cc4cb445186ce12721bec7b92116420c09a436f822a0b8c2c88ca686c31cd4845858d14490d7e183835581122a62133c147101d09364e187af1625080633382008047124c011422786be0d520cbc0e1032d087634485148433086410e41c989f203720b5c5f918ad02262fc8a76810b0214044824c828f11640644117822e138c59b4123895a27f2008c12300210466588856a819b07242b840c982d6032408c84510a0a127c2fa8bc4819304640b580c9060e068c11380cd0bea172c2768c22823305ac08c83810c45046608c830704ce01040b5836106de315c62786810f6e40f43df83a90f72420c845814686df19e435686810f6e40f4404837d0006238462b8c510c0630fc1d58c3886c3046413385f519c904660b58119044f0e04468870a8233046462b8119060e03240b581a306fa31442bc86030b9631ac5f7411982320c1c13380410d021ee4841908b0b0217d45f089c3026a2dfa0a3c36f028e0d842448503044e04d44be4503968a1dcc358436f974626040da8c3c86c30dbc4bd813514dd051e2fa814706c1122653881b512410dbe5a185f516b90d861b08bba864312246f7416b86de0c1c020816b0b020374190450185a213e40ba44f5871a0de40a9424b8776092a198c48f0dc6144c2c1811a84cf0c2406441198bea335a06ec1150f4e2cb433d40c980260d2c18385870cf2202412989e11942096c15c856f039e08dc2ee80c9023e046423a8a9b0eee3aa47b58f4f1eaa3d2c06e803d03820a0438f82b482330324009880913c215bc15c825b1942073c11b85dd064a0c1c020864f050e1ddc18b8b1b0cf61ee4845873d023241ec16f8b1515d50466541879d151d0326009880913c215bc15c825b1942073c11b85dd060e032408c8505066104662cd8b1b023220342fa82c31bb2260a064c2b904b60c94327820b050e099c30b80c8860314142788c0282b70abc0ad839f0601136e118827a898f1a6c13d44ad8bfa28ca24fcbef09fe30fa18bc505062d0a1e3558286893b13e42524497892e277a24dc4f1192502d605a8d3e8627128424d42d38e920c4c16984f518d9030e06183ea893707442ff401586b6005443b44978bfa2d32241c9d70bfa2b9220dc41b146111fe02b816e82bf0e7c0af4451870222ba221ca0b185e02344c9441b8bfa315220cc3df04350b4e16985fb09ea2822187cb750bf6277a183c307061d0b26164855111dd104e1bd8760861f0c3c18683d78026070e0e18be6870b279c2fd8bd686ff05540a58eb286a318dc6c5434582923e1219fc25f14610cae51182588647053c7ad431399620b4e2fd8a2084fb0c4c169827c86273fa476983bf1fd50b4e1e583b11da9032e0658c1885a331dc5668c728597169c2d28fba85932dc45e9832b16090afe05b80b90c3d0abe3b78a0f06662ac459142a9885605ba048c58901210a2e5728c5706662d32143c6890aa509fe2fc8ae484fb3b641da8fee84f331542fc8cc8849f))))) (q (q (q (ReplayFast.packedGroup 6 0x37cc0354335865e153a10ccd2304322442156c0d504be0ab2196c24d196107de54a81f71359021e09187b92116021c520830e863f0c1c043877716710a4e1148235052504263fb8108817b0c1c05e89ca859b13e4166424b83b2092a18dc307010d04ce1aa8a4102650c5e13381d921160d545208b748357175c0d54313849a19e404381f90b2626e2182c355193a0442174c04104ce0764691811182222c1a125c24b139507d62fb89c281d307d407442d789820e6a16ac0f119120b2e16583ee84d309a41a484591345093e091824e85970b2c24e42cf8ab63ffa138c3f71449028629480a10acd092e5208496824701d44ea81231afa092a091c271000601d44ea8a33024601d44ea8754824709c43868271000601d44ea812300ea27542f542cd89fe3192138c0750d0213f403a89d518ed0676318864f0b8101f603e819c84df01f419e403780fa00da0cbc07d032d08b603e88b2841301f441341fb80fa1d2a0f0c07d087901c603e807083a701f416641d180fa08b20e5c07d081106de03e9122836701f417441a380fa43ca0c5c07d215d02fe08a80be82df07bc06441538226159209cc6910d320d4c28b41378082276a08bc3070eed03ee4b88075073103a67658eeb0b5a3bea05ecc9d0905023627d806a810729e4496808d13a101fe0ec826680fb0c1c0748083022e093407d808300fa34bc020867c80fb020c03e804113a901f603e807f11ca21ec05e85d2822f03ec04181fb121103ee43883070f72420c42e80e9810e020a06bc11f0ca22292041c083111606bc40240bd83b21ada041c311120501661378a94802b08ac1f44003891e19d4041800301f6005402e80590c7e05bc2a440598052020c00180fb002a0dc402e8675091e19440e883130c5604dc0c581d3017a187446340158b421ba4346805903c2054c24780150c5500a61848651091e19d4041800301f600a418580d7062606dc2a040d7860e068c11580d700ea21a206bc22901ad00a607d81ed0106072c0748029027103a60e581b30a56020c074842f022e1e420e5c0fb0c7e19d410b822b0b7906ce001880e82a70c1c59340fb861203ec3c8830b02a614ac133886882a7123c12c80fb82a603ea09cc48f0ca209c409c4153860a000c18586ff002a072c29582b6802b04dc08b400381420c2c001848f03de054c1c688d7002a1ae410480530365005618586930a5600543e64153800607bc3cb8083014207842be827102a505be18382710235020e3238083128e05ba0e5c26704f105be16782d505ae020c407816f0236072a041c31705aa0b5c18d8083006a0dd432184f5101d0c6e16781a305aa0b5c18d880f05aa000c200431b891e15dc295842f03490c5e16a8003066905be001848f012e1a1402c816e80bf036c140905f00bd0c1618382e7823e12cc198410185ce052c0804269897e0d242998268860308ec026824485db055475b410182aa3afa018c48f1b0a136408084990062006c37485490b2a138a163cb7706422a72154c1cd00d5058e0b1806a84fb171c03540bb89e6126c31b82a904160764020867913aa1ee484583010176041c171827c85530aa42788c84855317cc2788c8c84fb0c1c08c426f841e2db2135c307152909a629789aa84af13a409782ec821f0c1c0df810f0bc62712128c48f18b1092e03a867c848b03f411d420b9a9a051a0f3c651041503262e980c8829b05340f34119810e2a92017c4e7005d021607b8118802302140084225875a08920b9c1730c521dea121cdf70dc5090601e83c700bd08660ec81070ba60e4200ac1ef002a051a0fdc07513a907de0e48c6483e3344c73283b51ca107ae0df811300ea31d20f4c41104cd06ce4f086ac834b008c29a408992e21352043caa70cae021c5418089151e2a0449540898aaa06940448146834b021c54184fd0b362a840438a4f00821a043dc892b0c321cf484185250aaa1a24283864f150620ec41f85570fba296c55383591bfe0cb4304860b0bce06cc0d2831f094e0cf2044c1ef1395021e0f489cb01122a640f48086811302240f4c5551542186442081e883af014c5d741c7823e356200fc033003e07ea0dfcdb7154906d606d8245007a12da0cdc52d09ad05d61a28eda82bf05848b24159880e0fea0a2c19b0a9904ee1e5806a81fb047c08d80fd0435045e183811a81ff173418b85ce818f35846af869c810f07bc0a3402580ea276200bc72720f5005618381ef1b12005447e8639002e099428f811f0486000c5f880250eee3dba012c36500820b1a00bc64f014207bc00a824318560aa434e40158bb6005400b85951b1207bc050864f004a41146a68003060e047c4b88c2717e23d847b28235076a3aa2012c3070bb6096c00a8ccf002e16543228d89010e1a6c00180250436047c4b88c2702be3d92043c0150bb6362412d8307014209bc08f89711536147200ac0170afe07bc00a80030f2e09a404382710025021e2bf82b91942366c1a9401583de353412d8d89002e16542ed80a10c9e005430b8087064a235434e8d090a4a10a426f854d2056404480f902f075e07aa043c61700260c1c62e8bf10eee3dc200ac23104b6005c6c4850102ea16542bf86390c8e07bc1838253002a09d413d88d50d36004c21884330432366c128844b060a02dc063823518ba11f43bb813b01fe) (ReplayFast.packedGroup 6 0xe402180211cdd010e19e8e211b821a6443a841f04f634dc13380d48043034c1d680391a160cf471080151b8200f422b86cf142e3974010801f06b62fec0cf85a3009e3a3201cc039003e170c07280d28073022406c80830116005400f80d301a2010c0538db51a3e00e404940a781a20cf434c827b0c9e1944053864d0ca600f40498d2d04be292413381a11aa5024e1d68bfb0c5e168c27289ba8087005400f80210086034c1d6833d1c2a36a401e862f0d3e13142d18d7105fe0852044c0830116005400f80d30042010c1d6806f0b860cf43268651082211bc2348427018603440c080891c2a36a401e876d0c5d022606880891b6a347c21f803903f62fec31782850506168c2608dcb1b5a11546e14089807a115c368914d012634b45fd85a30b4a186c69e40838116034c1d68015067a020c208841f084e36e470c81691a61020e00f80d30b8603943278651014e005419e86990c9a194c13d8a4904ce02246d48d271a96110c04183550341022600a8267067a1a6413d864d0ca2194c044801504ce1934328865301aa25c46a140d58c9a0cfa045c0150116340c43a841f01a9010e2e186310c5a0a8c2db80428117007c06985c301ca022c00a80d599d20cf46798cdb04be1a6413d864f0ca2029c32686531492099c0d08cde8117034c67f835b01160054674833d19e600841d6801f0822109c66d80930dba446438b88991a2e168c37640d3802a0cf400f85c30c9a193c11b8199042601ac328865301a62b1c1cc8d530782337a04fcce90b1e33ea027c2a3089d010e326833d0d320a6c139804114620ebc7158dcb04aa382a010c01f0b86005404f401f809e010c1d6801f002a039c7458dc107b6392c0ac80d5007a0cf471084570d9e285c72e835704da036c030862d0c660a04120802103a60bac74680ef08aa3a242698445028206dc2b681311b05039e0aa804e813b1a5c348856a809f010c027808b99fe342c318862d0c6a1934319844b089a11a46818d0f09a6087405d84c1186d013e0218d1307b6005400f83ad0bae12f468b822102c9010e00a806b0086342c49d8ce91a160cf4679806b0c9e1a643268651071e109c13d808b19b5010e327864d002a010c2f085a3008601ac19e864f0ca2013c04e80e68087344c6e3809d1d1500fe1108d12803f00fc00a8043003e175c6e3401f808600fc00f85d71cc9007e021817d07b6007c71f417d807e142c0214159875a168c19e8e8b1a16388472e83db007a036c725807306ae1b3c50b90c5074a111c74685b51bca07043084043807e168c00a833d0c9e1944035804f00863a2c68580e79c4239741da8e4b071e109c69b81ad01ab08846f2404380d6005419e864f0ca202746798cf719fe0a0c03383b119f60e3c20f84270822340c66d843f0086035412f818701cd0276035833d0c9e1a64326865107960efc7228e15071e109c13d8d2d0117097c112404f99d236d41df8dc0807f00fc327880e807f005419e864f0d32193404e827b04e6109c0be862d009e185c00a833d0c660eb40c584d3011645f401f80db02b238aa0c5c33d1a26389c6e38e3f1d223a5c06d803d0506065422481fa82fb01ac2f081f082d312b4049416599f633fc674802119d9056619e8e111c2a36a40108dd081a30cf406d80d11a4d027e19e8236807f0eb430b80150c5a193431983db007e134c03986cf142e027c0b280bb1cba0a3c6f2409f9cd23a347298e9306ae12e204ec64f144d022e30b864d1a160e6c68b404f867a013c7138d13002a371c06d8159007e027436a8725011608da04ec07302aa0dc2045c33d1c4e38fc40a809f053e381a027c01502b200fc327864d0bc20eb4023817d009e0554326833d0c9e17842378411075a005401f8cfb19ee33fc67480df11ce0a0c0c3808b00ce0d5c66d84211a0610fc1bf818b0eb617ec1b6404f802a00fc327864d0bc20eb4023817d067a05a41ac815519f633dc67f8ce911ce019c1ab822119da070404e8721146a06cc101804f01de0bac2cf8ce2813b0a0c04f82ad04a6027466d417d9b82342c71c8e5d01b60a0c0c3807303f61b54223843f0e4a3a34737881508a638020b4ccf9029e342a023c33d19e60554710403f807e33ec0238ce881171944326864f0bc20eb419e86990116024c13d86dd04da22dc1698d0a82b3193c326815907b617820acc0151b8e38fc732801f9a2600f419e8e2705061a5c32786990d2219440c3801f087e39d443a835d083e34ec26e817d018d007e689833d1c4e036c1c881fa802b08ac10b864d0c5a18c42de8015199e185c40588a8802b005410b862d045618c402e85bd072e0d9419e864f0ca2194c02086171cca39d46898e271bda3a5c5ef843f06b6036c2d682d1086a0eb427c824f071e33c43dc8411084e007c39e8d3b04a612940ac8168871716a466743778c9a19441a84015802a08ac03581f106ee01ac1e6838a86ef08ac0358cfb06ee392a1cbc64f0ca20d7420f8396875f19340b2439b817605921c8c3bf1d150e2e1e48d0a86ef0f541e58e5086e3392c1e68e8a807f00fc01e8db081a70dc40698cfe86e30ecc1e08cfa867b08c4327864d0ca2194c117833d023e03ec1acccdf02aa357219ec6970d321a4432886531a26053c19e435583ba257a1a4c1dd19910d163288653023d0cf608f80c68677)) (q (ReplayFast.packedGroup 6 0xc34020802716160b0c32e8d23226207640838503003e099a013c00500821aac192803d049a0c3401f8043208e0a1c00a802713aa24443dc908b2106057c08386650211009e002803d007e0c940218287002a14a43ee8027049a010455b816102ce08d46d04043849a0ba201fc041049a24e44db82c313aa1ee43db903d000a420c32b8325050e254400a8343191e0ccc46285ed1b3100f6126830d153100ee1618334804b0b14012403984ba2312019c36700d500963e184050f72420c86484b51b2500564d381af0029008606f81a2802b2f1c1848014803f411c332401586220054654824d193d00561888ca9002a2bec4d380410586086405f8c62802b0c1c54740119586230c625400d849a332a005c2eb0025001e06f8189034500163288653023e00140058015075a004400386970d321a4467c8d631aa208a410f82351a86351400680c6802b001400583df000e1e8c00886970c5a1a64348864d0ca218cc00f84d919f204746b18d53018e280400a401f86ee0042005c005003e033c00380050c9e18c4316864d001600840358c790021007e003806b0022193c326800b0f46066473283b71d050046008801f000e001432786310c5a19343288e8b023a357410f85b9021d00860cc821f0b71007e0088d83000e3a34327862d0c9a18cc7458e5d09b21e8c2d28257199d00562d28cce8017001c002862d0c9a088c0ce4007800a08a400580071be9002e00380050016004410f8de51d1618c4316864d1cba16f41c54011846a0012005c005046a1934003864f0016004400a83451a86163c6644015800a1a5c34c86910ca2031c08e814b1b0d004600286511aa204740a58d768017001434b86910c9a194406785710121001e32886010ca6001c296800b00221eec0f240118022001c002833d00de01d403b80b30271004600580070a5a1804327806b19f2004432084e08023002c67c8005046a3a2a005c011000a0cf4025822903d20d146a5800b1a86087c6a28281052d0046003852d0ca2180400286970d321a441a28d5d0082031c3dd83e10ae2127a003c09d000a18b43198007068a00441f084d3002a007c67c8e8a803f1944327864d0ca603ea00ac64d0ca21d346ae4011800e027432886530022005400f8e7b0ab21f6c632401f8ca2128c5654015868a00546ae401180220056328862d0c9a18cc269874c802300143278e7b1c9615641ef8e8b00ea0cb2003c09d0ca2001434b864f0c5a194c319806b059a001c7448e7b002a15647258c65152a01441088395149200cc2698d5d0022045413440158ca20b3432786531cf615641e28c6506ce07da003c00501d632aa002c64d0ca6046419e8015004234a400f8047000e193c34c869100720a04012834b06120d4c15a81f906521c84161826d146a184c039800500762cac17086670e4e1ccc0a482f2804b011c00a8007003e008401c864d0ca60464328851705d6090401e802517ce2ecc0918113079d0096326865302320a040308651032e0d3401f8025139a31da01fc64d0d2e1a440dc8571197900f63268dbd029208ac6bf8e8305fa01d471a834d17cd00e619e8d291bc200f401c80730daa1c940c68dd50a2e0bf40a48d6a807b01ac19e86310d321a441a5830906a6081401c80730daa1b5c3928363056a13440c980ad1be237a423380b308aa155c0d5854a807300ec3288653023e3512010c021003e01ac00a83e480430084115864f0c9a04dc6894021802a011c0038ced0502019468380e3003e19343288d0b19fe10e40108039097e0d4201cc8751a06342c328865319f20e8c66f91191492075c0db80f703050086685833d19d2011c00a86970d321a44326865104f6336c12f85710f91007e00a801f1a0e33fc1db8d0a803f005400f8e59077e39ea00fc3bb07a23972003c007002a193c3268653003e088474181bf008200e41a4833d002a001c327864d003e088474182170d321944329803f04e6073c0f581c6803f085c00f825303aa094c110864f0c9a0084020874880430cf47138dc704aa381a00fc221042e0cf400f80070c9e193432886530042073c17d82ff007a01040f5804318ba350a021c64f0c9a1634664403d867a005469480611c4e371c71f8d87007a0a0c0c881e11d2e114c19d8e75075a10dc0fd40218442085c19e80150d3209cc01f8df304420cf40038699042e09cc01f8021003d00fe32680411461008619e8e271b8e020c30b8e96803f085c00382211a260104326864f067a33cc00a8d07199223fc32981bf01c61a64674809f1ace077413d827310ea073c68182fb05fe10dc67b8ce3050606440d14007800e00fc110833d002a013c00f80070b461a647418e651be6010c10b8020810700f414282611071013e19e8015009e34a4106801f000e168c327865304423a0c7328df3008610e4419812d1b8e00f422b86cf0da2285c18c88991cea21d40ea8e07040e06d42f981e2809f001c01f40439be60f9c035402184f6371c43a803d08ae39d411f8884803f001c00a833d1c4e38746798e150776175c0354007803e168c00a821300420eb410b8043067a34a42d1879f06d6285c36b80730c26001c01c84151b69010e2e7824d0b9900e610b8dbc804301ac1e083d31cb1007e00a8d07003e01ac1dc8cfe803f170c1f58015803e170c06983e9002a) (ReplayFast.packedGroup 6 0x3fa035c3d900d502b61db806a81530ed403540a7877601aa050c3bf00d5027e1e0806a813b0ef40354097876201aa04ac3d100d5024e1ea806a812313bc035408f873e01aa045c4e700d5005612480148113150c00a40878a460052042c521002901fe344801480f314ac0d240759ffa13147c2407380ea01e403982f680f316941ff407585ae0bdc261901e80e711fc26185a72039011e1f482a8807f011c54a4005800a00fa030c005199d0106002841a806f001413c402f800a070a014c005011d009e0028c90804b001462a4023800a28c2006c005001a02844ed4013800a3352008c0051a41003600287cc8017276c002c00b00260104006814d0016048c0028307006e0094187400d82461ee48458011000b0c1c002802304ce07bc0068123062e1ee2011c023008200f4035802f0a0a07b403a8307045608a40454023808214ac011806100fe002c2b88072804701fc013877f0045009e03f8005001637e2011c041005e021c01180c500c201fc01e806b0052141401380cf0a56107c2b180150d5e01d433c846b010a088411885e104ea19cc8ee857300f10216080808507d9009e0138040810f0104011806100fe00bc01e802900d614ac0058307000a006400d8389012e144c1808433086208ec0e6844b044208c46fc80a908e602142b580c108c901e6002808702461edc18380050cb621841634061808200bc0488673016202241c48375018a1a543458075060e018403c906501ae024c11881008127084c487829d04e501e6020802f007a00a4044838906ea024410980610d2a01fc29584e306561254118827b0d5e0a540058005162215a46fc4061808202241c4869500c200f403c4091808202241c4869500c201fc01e8079008200f4017838900ea01ac33c85050bc20c1c045c3ed20ca0402044c0410a560c1c37f823b056e03f2043c88d1905020e248801480ff05340204011860e092c133400b86120814020800b00fe004402085dd0dd6118409580f70ec9004603f80110082002c05d80c903b200bc05e407f8022010401789f480230c24006c041001a00bc183826703b20042020c087010601fc0b7806b0a0a010418d8117047a2d5a043c31b139a0014636408393f201044ea87b9211631a418d808303b20b8c08a80868107010463480830636032403581c9010f07d448b4083940601fe27e831e801b05bc0064073800a37e201bc005199500be01e800a804b001433c89b902320df45eb40118082001454b8011191604845b94005849a0c1c09187b9211600142c3807f0265001601785f30636093409187b9004a0014001836f18e500162f98c8d000a00be2c388b8800b093409187b90e7a021c03589e50636422c2f98c73000a041c0174005863617cc12681230f72422c002802f841e2dfa002c24d00ea0c6c24981230f7201cc207836510da162c0ed81df0be6021c035908b0216196c3db903d0f86009416d831509162dfc09a8289064a001465c88f70d66069c358802f0366038401b40738636093409187b921161edc00a8083148202242c5807281130224126802500060a62044c24d02461ee400a873d010e01ac22884708107020c59781af12a5021e043803d049a048c3dc831b0b7e422c10782df0c4e18a4312859117ea2d5a043c03d06360b643bb4025804a020e184824c8103091c00a407789960052012c5fb0b0e0e14012824c80e7196c19040258246161c18385f3010e0c3c24480251465018604a826680ab0f0c1f2806a800b00141434053800a14fa027c0051b1d012e00284a0808f1b6c5b640458cd20bd2021c5df07d100fe28a8cbc807b0c1c1bd852b007a006c122403d860e14f4295837b0236014c2098c990861009e2958307048900360f7800c8017009c0a6800a804f00341d3800a803f11d41e1806a801b002c10580130016051c035800d003e0b340508c68803f0c1c0068679023226442c98aea801b002c2e9804100d613e40a38411060e34bc33d87bf07521ee43d28679023203744e1893f137e271c40082c31a4624442bc82010c0616c43668045021a16bc1a181c1090e12140d980810e3217dc8a285f080170934006800b16110036035803d001a007c282824d008e1ee40a98a02803f01ac282803d003e0934013401f803e00fc00a824d001a00f484387b90f6e422c8418783008623cc51281070f223414508803916b5010e845824d099e325a00fc67903f201ac126803d001a00fc00a8c0f003e011c3e083f90f6e1ccc81e87b90f12197416188470096332c29885190085012e8458a25210632cc50e803916d9010e2988dd70756144422e8339066e212c22f822d03a2015437c80af0d82143c2f2848d07f900fe186824d008600fa023d08711f5010e35584b1049a071200fc67911e607e2006c24d061a01ac00f800d008613fc658404384ce07641268304807f303c18940279616164c4de400d861a00f400f800d00d60ae41668679049a0c940fc8c9d11e627dc84381d90f7209cc845908304722314084400d849a007c658852b082200f4035800d007e009c00a403f801a19e412681f900d613fc84387b7063a2dd2013c4ff210e1edc81e87b90f12422c32b8253049a19e4298851107561a94070845b0522061c4dc81f911b641ec0e5810702f20c0c371888c803f1aac192803d049a))) (q (q (ReplayFast.packedGroup 6 0x4161860d0c1e0024835836100cd00862fd800180020026301804e8003180c2d180090062000483d8021020e009451682c1000a0b42000c2c30e4e1cac399800120d500866468a2d00060b42000c65f0c1e183400080650b5607fc01086e50b5a169c19782c30ea61f441a7817703120aac03e875b0bfa098413182dd0e5a1c9c1d08315099203d40a181490372052c038826f00d6121424680b100920822010c32f0e6a1034845875319a5002600082c3004241ac0048b7480430b0c01087410e5610346e940218cbe183c306800100ca16ac010803916e9008616182dd08c6359428d872703120aac86b8315099206e41378509090a45945aa800316b5002639a840d2116420c3a982708003180c02782c30c1e197c197800700c6000400480a3108e118c20681e30ea6102c158834e800f180c0398c8d00da0cbc161860d0c1e197c003906b0dca16ac09380950a5a00843a887b30902135a010c021069d01ce16186030c1a183c32f8072812b008440f4073865e23dc003870e8043061401040078d9610343ea87530d4a001c1a740678aea0b0c197865f05e214340c48739081a0ea43a985b3069e019c010402f9f7a3ff47d98fdb005e3fba025c3f518fd00ae01b802b009500ce0198d5480b701bc2b54053806617a402d405180ae014a006c00d00e602540568ed4808b0114153805080e73b640538fee80a70b54052809900e6208a020c05300822922029cac705ca014a011c02302b5027e0118128813b008c164409980460aba002c4030009025e01180988127008c44b407b804601ea044c02313f5021e41880048103346c002407f961a001203cc265000901be354800480db19b400240698cd60012030c023177901760118bb280b7008c4b4405780460d0202ac02317ad01460118a5e809f008c5f0404d80462f6a025c023159d011e0118bce805f0a042d4802f051900ee01d8990808b008c1b98a388087023454140418b2a013a01dc023035e2eca01bc30b000900d62ef80048063176c002402f9bf602ba011c3110009007600e80231daa04ec7f74023812e02a476c401d9fd63b4c0508fe8803700644228d4104b1006600286930a56149c00c82650c760074011801b13e9008e00286930032099431d801d0a56008c0b1822713e9008e00286930032099431d852b0c720a4c00e89f4803300142ef80050bb6006200fc5d50009006629c80190a4e14ac23a802e803312bc00c801e803b006400e801f800a12cc001801f0bbe176c11a80230529007e0028527061612cc2958003003e033c05a813f0529007e00f83eb02c5007e2b782290361007610d8233105e007c00e802f008e15bc0d8402f846a015200fc16d003a131c1178231008d0076114822b008d006e002822708e900660028019070608cc02680428033144c293801d0032006c03c802f0466013400f402f8a26149c00e8019003601e423a851300ba015c26380510462058a016c6830009007e02d801e80470014295868d0726204c09e83070cde0be40114005800a00ba014c6610d4a14b429b8076804f022c80e4015810e020c20c401181060052006ced71fee02847f640038022000c002c00d0009000e008800307ad004600886e30d26355c121866d000600c2008c66d04a2000e18580030e1a0042001c00300810046183830b0021008e025802c80230cc4295800300510036188801106220032007c527047615c42b580cf11420a52005c00b0622170c005800f0cd61d6404c400b80160e1c007825b008100560438080801f0054007803500460662012c4eb0a660cbc0b940158622003c00a84750a5603cc01a802705d6170c0228037004a369408180f1007501160078035002a0114013832f170101165ed827d17ad00ee644827d190900de6ba80cb08f900560078035004e0bac2e183dd007a02d423d8311068e00dc012813f002900de18885c305d602d423d8347004a369409f81a9006e2f3c5f48bbd09d614cc4354037865e05aa013c00f061600d40138b08806b0e040dd40278616009c13e803d04fd009e1858b0e804b090c3368250802f041c009c083010e0962007c00f07ba0e040098017007a0d7a00bc5c308da008c201810706221aa40558527002e2f5c0bf8cca802f170c201810705d62114188802517b62ef400b812f05861ccc02285a905da3e32012c5c30806041c17588450d52149c83d815d192633442ba85fb1466041c83d87270e660b0c293806f00d215ac04482bb115a0d343874013801e0e04009830b004700f401b4013807a09fc088400f801e170c41884030eb219bc42287b1002632240488023025e2c3a011cf8d013e3aea009c00f0622170c418830708061d6433787950d52149c13e80130a4e0e1c6428ccb15322f5c01d8b0880271aa4066827d0b8620c442287b108f20afc6ba8015002602742d2809f1df100566658bd716120cbc0d440139b5e12ec2e18831108a1ec418386a90aae033423c80ed057e35d42e186f7042e0af407482cb01f2024c7d38f2b115a05ec0de400f8332004c1c3889506f20094007807f0029003e01280b3002a0acc007401583ce17f401140138b8601840cc855d004a0c1c1bc838d0a4e01bc1eb8cfd00da00d421282e701f2009c048808f00261c7480983f3002902ce22582a081630eb41b440af875a) (ReplayFast.packedGroup 5 0x145508045154e28f4003812f04ee1de481e87330d460bbc30081fd1589001e04b8087060e2a2c002c02b0006001c002805d05861d8c1b2809f00fe024a003c003000a017427284f700c2021c0234005a0f61c9c3998005054a001400384e509ee32fc0438c92800f000c003400580060014003c007037231940438c5a800f000c83d87270e6604bc37281af1329001683d872f07e21e744128007000a01bc042815d1925001e83d8727207a1cbc1f88cf509021ccc043884f00da1b940bb8127033500160dc804a800700dc00380250016000c00380050aae00240f98013108a015c0d48015005d002e001800503720182004c007000a015c001801b0016110400481a8801700940034009803200241f083dd1af201e2003c0050aae00240018019000e01e431d806904b221140058163043e379c05b80b90a96187c028400b8012001c03c8069003218ec10d80050aae015c001804f0016003404c8023004d00361678ffc800f000c002855700ae003c003800d03e61104001801b019e06a2006c019000a155c02b80030106004c11a800d009e01dc00884770249001e00180170026211411a8006802f08d400280030132022c297855703e6005c7b6814f1de9005e00280030132022c42282351f2e052477a400f803200142ab80570006086c041823503e6007404c808b0a5e3bd480680a9203500160018017013a00e4002800f108a1ec401080078132007c05280230122219c0034021802e027401c80050006149c02d800900f218ec034870b0a26008c005809b00f60414796817b1f51001600b809d00720024001803500f2001431d88450e16002c1ee8100802f00a402b803d002e003c01087b10016012476d8ffd01423fca01ec039002f000c00b8c7e8053000c00b8327007a00a401c843a8053015c01a80190012000c03c863b04b2086c422800b07ba05d200bc0570012000c00b8029007e006402c8845047609641ed808080b300f4001842d01e100fe01f8016809f11346d28477028900fe001802900ae006c6ce80f08053015c014800b007e0124007c009001d012600183db00ae21143d881a8807f000c0028ff3108a01d2014c057001214ec385863b00f200d4010c7b10039005e01c826b0072015c16c8017004200fc65f853700523fec3e7908b02a2016201fc0030e2a03c2010c03900ee004c0ab8107004100e6004841c802f000c0f9852d05b232fc33086a50f9e422c00b8058805f06a42758229045e087c0174025807a0c9c14585f901110086220803e801301bc04b4007811e0244773400180560004301830715410006004800100ca008400340018042)) (q (ReplayFast.packedGroup 2 0x3401a800700120b0c000805d00a60152000c2c30002332c019800a800300041ce400d806a0234005c00300750026001800b0012010a005c003006e0114002823500ae3b640c7802d001200740208322801300d400240078062001618380030eee001401b83071486000c18380051506025c0438307006e) (q (ReplayFast.packedGroup 1 0x160008005003e0132001c01f000900060028003000e00dc004823504620884115800d00022c2457581130bf6047c7aa8f4b1d52017c7a740018006) (ReplayFast.packedGroup 0 0x60e0014000800302e1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31323 : (runProg 6 (evenMask 217) (s31323,get4 s31323 0) p31323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s31323 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4109 u56 56) u78 78) u120 120),Z7796,(R u1 Z3 1)⟩,⟨Z935,Z5270,Z935,Z935⟩,⟨Z1897,Z5673,Z1897,Z1897⟩,⟨Z2825,(R Z6478 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4440,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5376,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5800,Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6680,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4722 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1377 92),(R Z5490 u117 117),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u12 Z2260 12),(R Z6004 u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3472,Z6887,Z3472,Z3472⟩⟩,⟨⟨Z705,(R (R Z5008 u78 78) u117 117),Z705,Z705⟩,⟨Z1752,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z6216,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R Z7261 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4246,(R Z7830 u99 99),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5295 u56 56) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1954,(R (R Z5699 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6518 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4518,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R (R Z5829 u56 56) u120 120),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z6739,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4941 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6048,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3547,Z6957,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R Z5027 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z5603,Z1779,Z1779⟩,⟨(R Z2612 u118 118),Z6288,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3799,(R Z7339 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4304 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5323 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z5736,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6596,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4614,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨Z2194,(R Z5852 u127 127),Z2194,Z2194⟩,⟨Z3327,(R Z6802 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z545,(R Z4964 u78 78),Z545,Z545⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5532 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2428,Z6104,Z2428,Z2428⟩,⟨Z3593,Z7054,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5050 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z5625,Z1828,Z1828⟩,⟨(R Z2665 u99 99),(R Z6386 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3863,Z7604,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1089 54),Z5352,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2052,Z5761,Z2052,Z2052⟩,⟨(R u57 Z3030 57),(R Z6642 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4684 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5458,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2244,Z5960,Z2244,Z2244⟩,⟨Z3378,(R Z6859 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z609,(R Z4983 u78 78),Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5559 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6164,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R Z7148 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5234 u93 93) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1863,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1863,Z1863⟩,⟨(R Z2713 u120 120),Z6430,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4060 u78 78),(R Z7715 u99 99),(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4116 u78 78),(R Z7801 u99 99),(R u1 Z10 1)⟩,⟨Z943,(R (R Z5274 u56 56) u120 120),Z943,Z943⟩,⟨(R Z1920 u117 117),Z5680,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2839,Z6488,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4458 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5384,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R (R Z5808 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z441 12),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5496 u56 56) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2308,Z6012,Z2308,Z2308⟩,⟨Z3495,Z6892,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5013 u78 78),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1756,Z5588,Z1756,Z1756⟩,⟨Z2564,Z6228,Z2564,Z2564⟩,⟨Z3735,(R Z7268 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4254,(R Z7844 u108 108),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5301,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1965,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6528,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4544 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5417 u127 127),Z1182,Z1182⟩,⟨(R Z2160 u58 58),(R (R Z5835 u56 56) u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3302 126),(R Z6744 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4946 u78 78),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1553,(R Z5515 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6060,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,(R Z7005 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z5034 u78 78),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1790,Z5608,Z1790,Z1790⟩,⟨Z2623,Z6358,Z2623,Z2623⟩,⟨Z3821,(R Z7381 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z61,(R Z4313 u93 93),Z61,Z61⟩,⟨Z1049,(R Z5327 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6612,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4638 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z5437,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2202,(R (R Z5860 u56 56) u120 120),Z2202,Z2202⟩,⟨Z3337,(R Z6814 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),(R (R Z4968 u78 78) u93 93),(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5537 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2438,Z6124,Z2438,Z2438⟩,⟨Z3610,(R Z7064 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5056 u78 78) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,Z5630,Z1832,Z1832⟩,⟨Z2674,Z6396,Z2674,Z2674⟩,⟨Z3875,(R Z7623 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5360 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2057,(R Z5773 u127 127),Z2057,Z2057⟩,⟨(R u57 Z3034 57),(R Z6650 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4697 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1339,(R Z5469 u117 117),Z1339,Z1339⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3385,(R Z6866 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z620,(R (R (R Z4988 u56 56) u78 78) u120 120),Z620,Z620⟩,⟨Z1733,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1733,Z1733⟩,⟨(R (R Z2502 u80 80) u108 108),Z6180,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3661,(R Z7159 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z897,Z5247,Z897,Z897⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u54 Z2726 54),Z6438,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨(R Z4069 u78 78),(R Z7769 u99 99),(R Z4069 u78 78),(R Z4069 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4214,(R Z7814 u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),Z5279,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,(R Z5689 u117 117),Z1924,Z1924⟩,⟨(R Z2848 u56 56),Z6502,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z269,Z4474,Z269,Z269⟩,⟨(R u7 Z1149 7),Z5395,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R (R Z5814 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),Z6702,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4925 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5502 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6020,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z6897 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5594 u117 117),Z1760,Z1760⟩,⟨(R u54 Z2579 54),Z6248,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3754,(R Z7276 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4274,Z7852,(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5310 u56 56) u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1975 u118 118),(R Z5716 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),(R Z6576 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4578 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5422 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2171,(R (R Z5840 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3318,Z6753,Z3318,Z3318⟩⟩,⟨⟨Z512,(R (R Z4952 u78 78) u93 93),Z512,Z512⟩,⟨Z1562,(R Z5519 u93 93),Z1562,Z1562⟩,⟨Z2404,Z6078,Z2404,Z2404⟩,⟨Z3570,Z7037,Z3570,Z3570⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5038 u78 78) u117 117),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1820,(R Z5613 u117 117),Z1820,Z1820⟩,⟨Z2635,Z6370,Z2635,Z2635⟩,⟨Z3833,Z7520,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4334,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5339 u93 93) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6622,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4648 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5441,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2213,Z2213⟩,⟨Z3352,(R Z6835 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R (R Z4973 u78 78) u93 93),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R u92 Z1637 92),(R Z5542 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2451 u127 127),Z6138,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3615,Z7109,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z5636,Z1836,Z1836⟩,⟨Z2695,Z6406,Z2695,Z2695⟩,⟨Z3883,Z7631,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1119,Z5366,Z1119,Z1119⟩,⟨Z2069,(R (R Z5780 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u121 Z3058 121),(R Z6660 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5476,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2252 12),Z5984,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3425,Z6875,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u78 78),(R Z4994 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1740,(R (R Z5571 u93 93) u127 127),Z1740,Z1740⟩,⟨(R (R Z2506 u80 80) u108 108),Z6190,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3689,(R Z7169 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z905 84),(R (R Z5255 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1876,Z5663,Z1876,Z1876⟩,⟨(R Z2745 u61 61),Z6446,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4081 u78 78),(R Z7779 u99 99),(R Z4081 u78 78),(R Z4081 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R Z7825 u99 99),(R u65 Z20 65)⟩,⟨(R u84 Z1000 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u54 Z1930 54),Z5693,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6510,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4494,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5405 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z5819 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z6712,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z486,(R Z4935 u78 78),Z486,Z486⟩,⟨Z1464,(R (R Z5506 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2344,Z6028,Z2344,Z2344⟩,⟨Z3521,Z6901,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z5022 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z5598,Z1764,Z1764⟩,⟨Z2596,(R Z6268 u99 99),Z2596,Z2596⟩,⟨Z3763,(R Z7288 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5314,Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6586 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4594,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),(R Z5426 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2186 u108 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3322,Z6759,Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),(R Z4960 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1572,(R Z5524 u93 93),Z1572,Z1572⟩,⟨Z2415,Z6092,Z2415,Z2415⟩,⟨Z3577,(R Z7046 u99 99),Z3577,Z3577⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1824,Z5619,Z1824,Z1824⟩,⟨Z2661,Z6378,Z2661,Z2661⟩,⟨Z3859,(R Z7563 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1080 54),(R Z5348 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z6634 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4674,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1288,(R Z5450 u117 117),Z1288,Z1288⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3372,(R Z6852 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z602,(R Z4979 u78 78),Z602,Z602⟩,⟨(R u1 Z1666 1),(R Z5552 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6150,Z2459,Z2459⟩,⟨Z3632,Z7139,Z3632,Z3632⟩⟩,⟨⟨Z864,(R Z5222 u93 93),Z864,Z864⟩,⟨Z1843,(R Z5642 u127 127),Z1843,Z1843⟩,⟨Z2706,Z6420,Z2706,Z2706⟩,⟨Z3939,(R Z7674 u108 108),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4418 u93 93) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1127 u118 118),Z5371,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2079 u120 120),Z5794,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,Z6672,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1370 92),Z5483,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2256,Z5996,Z2256,Z2256⟩,⟨Z3446,(R Z6880 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z653 16),(R Z5002 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1746,(R (R Z5577 u93 93) u117 117),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6204,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7223 u108 108),Z3707,Z3707⟩⟩,⟨⟨Z909,(R (R Z5265 u56 56) u120 120),Z909,Z909⟩,⟨Z1888,(R (R Z5669 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6464,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4089 u78 78),Z7788,(R Z4089 u78 78),(R Z4089 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7798 u99 99),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z5271,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R (R Z5677 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2836,(R Z6480 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4452,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5379 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5803 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u92 Z3106 92),Z6682,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4723 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5491 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u12 Z2261 12),Z6006,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3488,Z6888,Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1753,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z6218 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,Z7262,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4248,(R Z7831 u99 99),(R u65 Z25 65)⟩,⟨(R u84 Z1006 84),Z5296,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z6520 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4530,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1174 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z5831 u127 127),Z2151,Z2151⟩,⟨(R (R Z3233 u61 61) u64 64),Z6740,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4942 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u126 Z1539 126),(R Z5512 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2380 126),Z6052,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,Z6980,Z3548,Z3548⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R (R Z5028 u78 78) u127 127),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1787,(R Z5604 u117 117),Z1787,Z1787⟩,⟨Z2613,Z6292,Z2613,Z2613⟩,⟨Z3800,(R Z7349 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5324 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z5737 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6600,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4616,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5434,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R (R Z5854 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3328,Z6806,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),(R (R Z4965 u78 78) u127 127),(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5533 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2431,Z6114,Z2431,Z2431⟩,⟨Z3595,Z7056,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z5626,Z1829,Z1829⟩,⟨Z2666,Z6390,Z2666,Z2666⟩,⟨Z3864,(R Z7608 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4388 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1092 54),Z5354,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2053 u56 56),(R (R Z5765 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3031 57),(R Z6644 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4686,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5460 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2245,Z5962,Z2245,Z2245⟩,⟨Z3380,Z6861,Z3380,Z3380⟩⟩,⟨⟨Z612,(R Z4985 u78 78),Z612,Z612⟩,⟨(R Z1706 u99 99),(R Z5560 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2482,Z6166,Z2482,Z2482⟩,⟨Z3649,(R Z7153 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R Z887 u20 20),Z5237,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5648 u117 117),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u54 Z2720 54),Z6432,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨(R Z4064 u78 78),(R Z7723 u108 108),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4120 u78 78) u127 127),(R Z7808 u108 108),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),Z5275,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1921 u117 117),(R (R Z5684 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2840,Z6490,Z2840,Z2840⟩⟩,⟨⟨Z247,(R (R Z4459 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5387 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),(R Z5810 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3195 126),(R Z6694 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,(R Z4730 u127 127),Z446,Z446⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5498 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2310,(R Z6014 u108 108),Z2310,Z2310⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z5014 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5589,Z1757,Z1757⟩,⟨(R u54 Z2567 54),Z6232,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3737,(R Z7273 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4260 u93 93),(R Z7845 u108 108),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5304 u56 56) u120 120),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1968,Z5710,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6530,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4546,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,(R Z5418 u93 93),Z1196,Z1196⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3306 126),Z6748,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z497 12),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1554,(R Z5516 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z6068,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3566,(R (R Z7018 u99 99) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R (R Z5035 u78 78) u127 127),(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1791,Z5609,Z1791,Z1791⟩,⟨Z2626,Z6360,Z2626,Z2626⟩,⟨Z3823,(R Z7384 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4316 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R Z5329 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5742 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),(R Z6614 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4640 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5438,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2204,Z2204⟩,⟨Z3339,Z6816,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),(R (R Z4969 u78 78) u93 93),(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1606,(R (R Z5538 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2440,Z6126,Z2440,Z2440⟩,⟨Z3611,(R Z7091 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z827 1),Z5197,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,(R Z5631 u127 127),Z1833,Z1833⟩,⟨Z2680,Z6398,Z2680,Z2680⟩,⟨Z3880,(R Z7627 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z5361,Z1110,Z1110⟩,⟨Z2058,(R Z5775 u117 117),Z2058,Z2058⟩,⟨(R u121 Z3046 121),(R Z6652 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4698 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R (R Z5470 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u12 Z2249 12),Z5976,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3386,(R Z6867 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z621,(R Z4989 u78 78),Z621,Z621⟩,⟨Z1734,(R (R Z5565 u93 93) u127 127),Z1734,Z1734⟩,⟨(R (R Z2503 u80 80) u108 108),Z6182,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3663,(R Z7163 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z901 84),Z5248,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5652 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u54 Z2729 54),Z6440,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4070 u78 78),(R Z7772 u108 108),(R Z4070 u78 78),(R Z4070 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4216,(R (R Z7819 u99 99) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R Z5281 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,(R (R Z5690 u56 56) u120 120),Z1925,Z1925⟩,⟨(R Z2849 u56 56),Z6504,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z270,Z4478,Z270,Z270⟩,⟨(R u71 Z1158 71),Z5397,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),Z6706,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4928 u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2325,Z6022,Z2325,Z2325⟩,⟨Z3506,Z6898,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R Z5019 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R (R Z5595 u56 56) u120 120),Z1761,Z1761⟩,⟨(R Z2584 u58 58),Z6252,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3756,(R Z7277 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1976 u118 118),Z5718,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),Z6580,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R Z5423 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2180,(R Z5842 u127 127),Z2180,Z2180⟩,⟨Z3319,Z6755,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4953 u78 78),Z519,Z519⟩,⟨Z1566,(R (R Z5520 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2407,Z6080,Z2407,Z2407⟩,⟨Z3572,Z7039,Z3572,Z3572⟩⟩,⟨⟨(R u16 Z772 16),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1821,(R (R Z5614 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2637,Z6372,Z2637,Z2637⟩,⟨Z3835,(R Z7535 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5341,Z1076,Z1076⟩,⟨(R u71 Z2019 71),(R (R Z5749 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6626,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4662 u56 56) u120 120),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 Z1271 121),(R Z5442 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5868 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1656 u80 80),(R Z5544 u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2452 u127 127),(R Z6142 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,(R Z7114 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z847 65),(R Z5207 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R Z5637 u127 127),Z1837,Z1837⟩,⟨(R u84 Z2696 84),Z6408,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3885,Z7641,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1124 u118 118),Z5367,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2071,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2071,Z2071⟩,⟨(R u121 Z3059 121),Z6664,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4706 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5477 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,Z5986,Z2253,Z2253⟩,⟨Z3428,Z6876,Z3428,Z3428⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4995 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1741,(R (R Z5573 u93 93) u117 117),Z1741,Z1741⟩,⟨Z2507,Z6192,Z2507,Z2507⟩,⟨Z3690,(R Z7184 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u84 Z906 84),Z5261,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6448,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4082 u78 78),(R Z7780 u99 99),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4240 u117 117),(R (R Z7827 u99 99) u108 108),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5291 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1931,(R Z5694 u117 117),Z1931,Z1931⟩,⟨(R (R Z2874 u117 117) u120 120),Z6512,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4502 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6713,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4937 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2345,Z6036,Z2345,Z2345⟩,⟨Z3524,(R Z6913 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z5023 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,Z5599,Z1768,Z1768⟩,⟨(R Z2607 u118 118),Z6272,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3776,(R Z7289 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4301 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z5732,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6588 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4598,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1220 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2187,(R Z5848 u117 117),Z2187,Z2187⟩,⟨Z3324,(R Z6760 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z541 u76 76),(R Z4961 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1574,(R Z5525 u93 93),Z1574,Z1574⟩,⟨Z2423,Z6094,Z2423,Z2423⟩,⟨Z3579,Z7047,Z3579,Z3579⟩⟩,⟨⟨(R u16 Z778 16),(R Z5045 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1825,(R Z5621 u117 117),Z1825,Z1825⟩,⟨(R Z2662 u99 99),Z6380,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3860,(R Z7598 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5349 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2035,(R (R Z5758 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u57 Z3021 57),(R Z6636 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4681 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,(R (R Z5451 u56 56) u120 120),Z1296,Z1296⟩,⟨(R (R Z2240 u99 99) u108 108),Z5954,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3373,Z6854,Z3373,Z3373⟩⟩,⟨⟨Z603,(R Z4980 u78 78),Z603,Z603⟩,⟨(R u1 Z1672 1),(R Z5553 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u16 Z2461 16),Z6152,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3635,(R Z7141 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z873,(R Z5227 u93 93),Z873,Z873⟩,⟨Z1856,(R (R Z5644 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u84 Z2707 84),(R Z6422 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R (R Z3963 u56 56) u120 120),(R Z7701 u108 108),(R (R Z3963 u56 56) u120 120),(R (R Z3963 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4419 u93 93) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5372 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2080 u120 120),(R Z5795 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6674 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1372 92),(R (R Z5485 u56 56) u120 120),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u12 Z2257 12),Z5998,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3447,Z6883,Z3447,Z3447⟩⟩,⟨⟨(R u16 Z654 16),(R Z5003 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1749,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R Z6208 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z7234 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z915,Z5266,Z915,Z915⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6468 u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4091 u78 78),(R Z7791 u108 108),(R Z4091 u78 78),(R Z4091 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R (R Z7799 u99 99) u108 108),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z5272,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1918 u117 117),Z5678,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2837,Z6484,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5381 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5804 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u92 Z3115 92),Z6684,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4724 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5493 u127 127),Z1393,Z1393⟩,⟨(R u12 Z2262 12),Z6008,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3489,Z6889,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5010 u78 78),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1754,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1754,Z1754⟩,⟨(R Z2556 u117 117),Z6224,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,Z7263,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4249 u127 127),(R Z7839 u108 108),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5299 u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1961,(R (R Z5704 u117 117) u127 127),Z1961,Z1961⟩,⟨(R u57 Z2941 57),Z6524,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4534,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z5415 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6741 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4944 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u126 Z1541 126),(R Z5513 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6056,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,(R Z6988 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u16 Z761 16),(R Z5029 u78 78),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1788,(R (R Z5605 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2619,Z6352,Z2619,Z2619⟩,⟨Z3803,(R Z7366 u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z5325,Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z5739 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z6602 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4618 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5435,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2198,Z2198⟩,⟨Z3333,(R Z6811 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4966 u78 78) u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5535 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2432,Z6118,Z2432,Z2432⟩,⟨Z3596,Z7057,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1830,(R Z5628 u117 117),Z1830,Z1830⟩,⟨Z2668,Z6392,Z2668,Z2668⟩,⟨Z3866,(R (R Z7614 u99 99) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4390 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,Z5356,Z1103,Z1103⟩,⟨(R Z2054 u56 56),(R (R Z5771 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3032 57),(R Z6646 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4691 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1317 92),(R (R Z5461 u56 56) u120 120),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u12 Z2246 12),Z5964,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3382,(R Z6864 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z615,(R Z4986 u78 78),Z615,Z615⟩,⟨Z1712,(R Z5561 u93 93),Z1712,Z1712⟩,⟨Z2488,Z6168,Z2488,Z2488⟩,⟨Z3651,(R (R Z7154 u99 99) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z891 84),(R Z5243 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5649 u117 117) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u54 Z2722 54),(R Z6434 u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R (R Z4065 u78 78) u93 93),(R Z7727 u108 108),(R (R Z4065 u78 78) u93 93),(R (R Z4065 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4192,(R Z7812 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z947 84),(R Z5276 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1922 u117 117),(R Z5686 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2842,Z6492,Z2842,Z2842⟩⟩,⟨⟨Z267,(R Z4467 u127 127),Z267,Z267⟩,⟨(R u7 Z1146 7),(R Z5393 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),(R Z6698 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z450,(R Z4732 u127 127),Z450,Z450⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5499 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6016 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R Z6894 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z5015 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5590,Z1758,Z1758⟩,⟨(R u54 Z2573 54),Z6240,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3739,(R (R Z7274 u99 99) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R Z7849 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1012 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1971 u118 118),(R (R Z5714 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2949 121),Z6532,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4554,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),(R Z5419 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5837 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6750,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4950 u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1557,(R (R Z5517 u93 93) u117 117),Z1557,Z1557⟩,⟨Z2401,(R Z6074 u99 99),Z2401,Z2401⟩,⟨Z3568,(R Z7020 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u16 Z768 16),(R Z5036 u78 78),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨Z2632,Z6366,Z2632,Z2632⟩,⟨Z3824,Z7397,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5330 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6616 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1253 57),(R Z5439 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2207,Z2207⟩,⟨Z3341,Z6817,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4971 u78 78) u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u16 Z1614 16),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2448 u127 127),Z6128,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3613,Z7098,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z5204 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5634 u117 117),Z1834,Z1834⟩,⟨(R (R Z2689 u20 20) u56 56),Z6400,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3881,(R Z7629 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4408 u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5362 u127 127),Z1114,Z1114⟩,⟨Z2061,(R (R Z5776 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u121 Z3047 121),Z6656,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4699 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z5471,Z1358,Z1358⟩,⟨Z2250,Z5978,Z2250,Z2250⟩,⟨Z3388,(R Z6868 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z625,(R (R Z4990 u78 78) u127 127),Z625,Z625⟩,⟨Z1735,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1735,Z1735⟩,⟨(R Z2504 u80 80),Z6184,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3668,(R Z7167 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u84 Z902 84),Z5252,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1870 u108 108),(R Z5659 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2732,Z6442,Z2732,Z2732⟩,⟨(R Z4072 u78 78),(R Z7777 u99 99),(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4220,(R (R Z7823 u99 99) u108 108),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5282 u56 56) u120 120),Z969,Z969⟩,⟨(R u54 Z1927 54),Z5691,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2850 u56 56),(R Z6506 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z289,Z4482,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R Z5400 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3203 126),Z6708,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z459,(R Z4929 u78 78),Z459,Z459⟩,⟨Z1458,(R Z5504 u117 117),Z1458,Z1458⟩,⟨Z2334,Z6024,Z2334,Z2334⟩,⟨Z3517,Z6899,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5020 u78 78) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,Z5596,Z1762,Z1762⟩,⟨Z2589,Z6260,Z2589,Z2589⟩,⟨Z3760,(R Z7283 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4278,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5312 u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1977,(R (R Z5722 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6582,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5424 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2183 u108 108),(R (R Z5844 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3320,Z6756,Z3320,Z3320⟩⟩,⟨⟨Z531,(R Z4956 u78 78),Z531,Z531⟩,⟨Z1569,(R Z5522 u93 93),Z1569,Z1569⟩,⟨Z2409,Z6084,Z2409,Z2409⟩,⟨Z3574,Z7041,Z3574,Z3574⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z5041 u78 78) u127 127),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨Z2646,(R Z6374 u99 99),Z2646,Z2646⟩,⟨Z3854,(R Z7557 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5342,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5750 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5443,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3357,(R Z6849 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R (R Z4977 u78 78) u93 93),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1659,(R Z5545 u93 93),Z1659,Z1659⟩,⟨(R Z2453 u127 127),(R Z6144 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3619,(R Z7124 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R Z5639 u117 117),Z1838,Z1838⟩,⟨(R u84 Z2701 84),Z6414,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3886,(R Z7663 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4414 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1125 u118 118),(R Z5369 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2077 u120 120),(R (R Z5786 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3060 121),Z6666,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4707 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R (R Z5478 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z5988,Z2254,Z2254⟩,⟨Z3441,(R Z6878 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4998 u78 78) u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1743,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6200,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R Z7211 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z907,Z5262,Z907,Z907⟩,⟨Z1883,Z5666,Z1883,Z1883⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6452,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4084 u78 78),(R Z7781 u99 99),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4242 u56 56) u120 120),(R (R Z7828 u99 99) u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z1003 84),Z5292,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u54 Z1934 54),(R (R Z5695 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6514,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R (R Z4504 u56 56) u120 120),Z296,Z296⟩,⟨(R u71 Z1169 71),(R Z5407 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5822 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6731,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4938 u78 78) u93 93),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5509 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2346,Z6040,Z2346,Z2346⟩,⟨Z3545,Z6920,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5025 u78 78) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1771,Z5601,Z1771,Z1771⟩,⟨(R Z2608 u118 118),Z6276,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3789,Z7290,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4302 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5318,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z5734 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4602,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1222,Z1222⟩,⟨(R Z2188 u108 108),(R (R Z5850 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4962 u78 78) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1577,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1577,Z1577⟩,⟨Z2425,Z6098,Z2425,Z2425⟩,⟨Z3589,(R Z7049 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z5046 u78 78) u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1826,(R (R Z5622 u56 56) u120 120),Z1826,Z1826⟩,⟨(R Z2663 u99 99),Z6382,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3861,(R Z7601 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4369 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1083 54),Z5350,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2041,Z5759,Z2041,Z2041⟩,⟨(R u57 Z3022 57),(R (R Z6638 u99 99) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4682 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5453 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u99 99),Z5956,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3375,(R Z6856 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z4981 u78 78),Z605,Z605⟩,⟨(R u65 Z1692 65),(R (R Z5555 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u16 Z2463 16),(R Z6154 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3642,Z7142,Z3642,Z3642⟩⟩,⟨⟨Z882,(R (R Z5231 u93 93) u117 117),Z882,Z882⟩,⟨Z1857,Z5645,Z1857,Z1857⟩,⟨(R u84 Z2708 84),(R Z6424 u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R Z4056 u78 78),(R Z7713 u99 99),(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5374,Z1129,Z1129⟩,⟨(R Z2081 u120 120),Z5796,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6676 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4720 u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1373 92),Z5486,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u12 Z2258 12),Z6000,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z663 16),(R Z5005 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1750,(R (R Z5580 u93 93) u127 127),Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z6212,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,(R Z7244 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z917,(R Z5267 u127 127),Z917,Z917⟩,⟨Z1894,(R Z5671 u127 127),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6472,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4093 u78 78),(R Z7792 u108 108),(R Z4093 u78 78),(R Z4093 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4114 u78 78),(R Z7800 u99 99),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R Z5273 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R Z5679 u127 127),Z1919,Z1919⟩,⟨Z2838,Z6486,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4456 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5383,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),(R Z5807 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3118 u108 108),Z6688,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z440,(R (R (R Z4726 u56 56) u120 120) u127 127),Z440,Z440⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5495 u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2295,Z6010,Z2295,Z2295⟩,⟨Z3491,Z6890,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5011 u78 78) u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1755,Z5587,Z1755,Z1755⟩,⟨Z2560,Z6226,Z2560,Z2560⟩,⟨Z3733,(R Z7265 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4252 u127 127),(R Z7843 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1963,(R (R Z5705 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6526,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4542 u56 56) u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1177,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5834 u117 117) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6743,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4945 u78 78),Z493,Z493⟩,⟨(R u126 Z1544 126),(R Z5514 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2386 126),Z6058,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,Z6990,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z762 16),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1789,Z5606,Z1789,Z1789⟩,⟨Z2620,Z6356,Z2620,Z2620⟩,⟨Z3810,(R (R Z7379 u99 99) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4310 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z5326 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6604 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4631,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),Z5436,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2200,(R (R Z5859 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3334,Z6812,Z3334,Z3334⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4967 u78 78) u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1604 u127 127),(R Z5536 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,Z6120,Z2434,Z2434⟩,⟨Z3609,Z7059,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R (R Z5629 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2669,Z6394,Z2669,Z2669⟩,⟨Z3868,(R Z7615 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨(R Z2055 u56 56),Z5772,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3033 57),(R Z6648 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4696 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1326 92),Z5465,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨Z3384,(R (R Z6865 u99 99) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z618,(R (R Z4987 u78 78) u117 117),Z618,Z618⟩,⟨Z1726,(R (R Z5562 u93 93) u117 117),Z1726,Z1726⟩,⟨(R Z2501 u108 108),Z6172,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3656,(R Z7155 u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5244 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1867 u99 99),(R (R Z5650 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u54 Z2723 54),(R Z6436 u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨(R (R Z4068 u78 78) u93 93),(R Z7729 u108 108),(R (R Z4068 u78 78) u93 93),(R (R Z4068 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R Z7813 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),Z5278,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1923 u117 117),Z5687,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2843,Z6500,Z2843,Z2843⟩⟩,⟨⟨Z268,(R Z4468 u127 127),Z268,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R Z5812 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3199 126),(R Z6700 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4923 u78 78) u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5500 u56 56) u120 120),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6018,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5017 u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z5591,Z1759,Z1759⟩,⟨Z2576,Z6244,Z2576,Z2576⟩,⟨Z3741,(R Z7275 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4270,(R Z7850 u108 108),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5309 u117 117) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1974 u118 118),Z5715,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2950 121),Z6572,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5421 u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2167,(R Z5839 u117 117),Z2167,Z2167⟩,⟨Z3317,Z6751,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4951 u78 78) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1560,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1560,Z1560⟩,⟨Z2402,(R Z6076 u99 99),Z2402,Z2402⟩,⟨Z3569,(R Z7031 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5037 u78 78),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1819,Z5611,Z1819,Z1819⟩,⟨Z2634,Z6368,Z2634,Z2634⟩,⟨Z3830,Z7510,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5337 u56 56) u93 93) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R Z5746 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6620,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,(R Z4646 u127 127),Z334,Z334⟩,⟨(R u121 Z1265 121),(R (R Z5440 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R (R Z5866 u56 56) u120 120),Z2212,Z2212⟩,⟨Z3351,(R Z6825 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z4972 u78 78) u93 93),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5541 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),Z6136,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3614,(R Z7103 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5205 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R (R Z5635 u56 56) u120 120),Z1835,Z1835⟩,⟨(R (R Z2691 u20 20) u56 56),Z6404,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3882,Z7630,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4410 u56 56) u93 93) u120 120),Z141,Z141⟩,⟨Z1116,Z5364,Z1116,Z1116⟩,⟨Z2067,(R Z5778 u127 127),Z2067,Z2067⟩,⟨(R u121 Z3048 121),(R Z6658 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R (R Z4700 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1362 u28 28),Z5475,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2251 12),Z5980,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3390,(R Z6874 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4993 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1739,(R Z5570 u93 93),Z1739,Z1739⟩,⟨(R (R Z2505 u80 80) u108 108),Z6188,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3670,(R Z7168 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z903 84),(R Z5254 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R (R Z5660 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2735,Z6444,Z2735,Z2735⟩,⟨(R Z4074 u78 78),(R (R Z7778 u99 99) u108 108),(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R Z7824 u99 99),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5284 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1928,(R Z5692 u127 127),Z1928,Z1928⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6508 u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4486,Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5404 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z5818,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),Z6710,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z476,(R (R (R Z4934 u56 56) u78 78) u120 120),Z476,Z476⟩,⟨Z1461,(R (R Z5505 u117 117) u127 127),Z1461,Z1461⟩,⟨Z2342,Z6026,Z2342,Z2342⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R Z5021 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5597 u127 127),Z1763,Z1763⟩,⟨Z2590,Z6264,Z2590,Z2590⟩,⟨Z3762,(R Z7287 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,Z4290,Z35,Z35⟩,⟨(R u84 Z1019 84),(R Z5313 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1981 7),Z5723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z6584,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),(R Z5425 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2185 u108 108),Z5845,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3321,(R Z6757 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z535,(R Z4958 u78 78),Z535,Z535⟩,⟨Z1571,(R Z5523 u93 93),Z1571,Z1571⟩,⟨Z2413,(R Z6086 u108 108),Z2413,Z2413⟩,⟨Z3575,Z7044,Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R Z5043 u78 78) u117 117),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1823,(R Z5616 u127 127),Z1823,Z1823⟩,⟨(R Z2660 u99 99),(R Z6376 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3858,(R Z7561 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4358 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5345,Z1079,Z1079⟩,⟨(R Z2024 u99 99),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3019 57),(R Z6632 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4670 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2238 u108 108),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,Z6851,Z3359,Z3359⟩⟩,⟨⟨Z599,(R (R (R Z4978 u78 78) u93 93) u127 127),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6148,Z2454,Z2454⟩,⟨Z3620,(R Z7138 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z859,(R (R Z5219 u56 56) u120 120),Z859,Z859⟩,⟨Z1839,(R (R Z5640 u56 56) u120 120),Z1839,Z1839⟩,⟨(R u84 Z2702 84),Z6416,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3923,(R (R Z7669 u99 99) u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4416 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1126 u118 118),(R (R Z5370 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2078,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨(R Z3069 u127 127),Z6668,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),(R Z5480 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2255 12),Z5994,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3443,(R Z6879 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,(R (R Z5576 u93 93) u127 127),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6202,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,(R Z7220 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z908,(R Z5264 u117 117),Z908,Z908⟩,⟨Z1885,(R Z5668 u117 117),Z1885,Z1885⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6460,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4086 u78 78),(R Z7787 u108 108),(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4244 u56 56) u120 120),(R (R Z7829 u99 99) u108 108),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5294 u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨(R (R Z2876 u120 120) u127 127),Z6516,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),Z4506,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z5409 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,(R (R Z5825 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3231,Z6732,Z3231,Z3231⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4939 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5510 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2347,Z6046,Z2347,Z2347⟩,⟨Z3546,(R Z6928 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z5602,Z1773,Z1773⟩,⟨(R Z2611 u118 118),Z6284,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3793,(R Z7316 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4303 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,Z5319,Z1034,Z1034⟩,⟨(R u7 Z1990 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),Z6594,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4610 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),(R Z5429 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2189,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2189,Z2189⟩,⟨Z3326,Z6762,Z3326,Z3326⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1579,(R (R Z5531 u93 93) u127 127),Z1579,Z1579⟩,⟨Z2427,Z6100,Z2427,Z2427⟩,⟨Z3591,Z7050,Z3591,Z3591⟩⟩,⟨⟨Z811,(R (R (R Z5048 u56 56) u78 78) u120 120),Z811,Z811⟩,⟨Z1827,(R Z5624 u127 127),Z1827,Z1827⟩,⟨(R Z2664 u99 99),Z6384,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3862,Z7603,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R Z4372 u93 93),Z88,Z88⟩,⟨Z1088,(R Z5351 u127 127),Z1088,Z1088⟩,⟨Z2048,(R Z5760 u127 127),Z2048,Z2048⟩,⟨(R u57 Z3029 57),(R (R Z6640 u99 99) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4683 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5457,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2243,Z5958,Z2243,Z2243⟩,⟨Z3376,Z6858,Z3376,Z3376⟩⟩,⟨⟨Z606,(R Z4982 u78 78),Z606,Z606⟩,⟨(R u65 Z1694 65),(R (R Z5558 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u16 Z2472 16),Z6162,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3644,(R Z7145 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z884,(R (R (R Z5232 u56 56) u93 93) u120 120),Z884,Z884⟩,⟨Z1860,(R Z5646 u127 127),Z1860,Z1860⟩,⟨(R u84 Z2712 84),Z6428,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R Z4058 u78 78),(R (R Z7714 u99 99) u108 108),(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4437,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5375,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),(R (R Z5799 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6678,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4721 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1375 92),(R Z5487 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2259,(R Z6002 u99 99),Z2259,Z2259⟩,⟨Z3469,Z6885,Z3469,Z3469⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5006 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1751,Z1751⟩,⟨(R u121 Z2542 121),Z6214,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7258 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z932,Z5268,Z932,Z932⟩,⟨Z1895,Z5672,Z1895,Z1895⟩,⟨(R (R u54 Z2795 54) u56 56),Z6476,(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨(R (R Z4108 u78 78) u117 117),Z7794,(R (R Z4108 u78 78) u117 117),(R (R Z4108 u78 78) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31323 ok31323)
