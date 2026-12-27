import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s26415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154362794060) (lf 57349) (lf 57349)) (node (lf 102816082665643) (lf 7379535399074901999670) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695947) (lf 9371972933313251541088) (lf 1695947) (lf 1695947)) (node (lf 2056413) (lf 828750302298767380) (lf 2056413) (lf 2056413))) (node (node (lf 9664831620) (lf 1144013269854748700) (lf 9664831620) (lf 9664831620)) (node (lf 3691421747) (lf 8265006138411358617658) (lf 3691421747) (lf 3691421747)) (node (lf 696393) (lf 1130488178931875862) (lf 696393) (lf 696393)) (node (lf 3277089) (lf 107759119417412) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 810742496027377708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916399648923) (lf 8043744292016778559552) (lf 103916399648923) (lf 103916399648923)) (node (lf 7181492323) (lf 1130525563669954602) (lf 7181492323) (lf 7181492323)) (lf 3277151)) (node (node (lf 2617548835) (lf 819754093328646196) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1117012562409111628) (lf 14161633475) (lf 14161633475)) (node (lf 17114718383) (lf 6272586614173472079880) (lf 17114718383) (lf 17114718383)) (lf 1008900883591462956))) (node (node (node (lf 1597573) (lf 1008923973335646294) (lf 1597573) (lf 1597573)) (node (lf 103915460059301) (lf 8412580088802280210486) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 1130485978969063432) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 8191075027137100775446) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433735) (lf 1144016568389681180) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 1008908577555447866) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510733373595) (lf 138001058578458) (lf 121510733373595) (lf 121510733373595)) (lf 3211569)) (node (node (lf 270345) (lf 864785691555921964) (lf 270345) (lf 270345)) (node (lf 35738356244535) (lf 1116998268758081600) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 138003608961118) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539307)) (node (node (lf 15369281699) (lf 9371783757939645825076) (lf 15369281699) (lf 15369281699)) (node (lf 954873085387358340) (lf 8043744303011894837332) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056439) (lf 855785093397463048) (lf 2056439) (lf 2056439)) (lf 1026919677798285323))) (node (node (node (lf 9463472261) (lf 1117015861950873696) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 1130525561388253192) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 7010483408616565243930) (lf 3195139) (lf 3195139))) (node (node (lf 1187977) (lf 1144024264971190300) (lf 1187977) (lf 1187977)) (node (lf 11437512780695877238806) (lf 1008908578226700346) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 137999447277600) (lf 69825498701915) (lf 69825498701915)) (lf 3440955)) (node (node (lf 18143888236557) (lf 1026915279751970860) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866543) (lf 8265105225299742343240) (lf 140200551866543) (lf 140200551866543)) (node (lf 135255434215590) (lf 138004682096710) (lf 135255434215590) (lf 135255434215590)) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 9150485879449511854132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899528713) (lf 8486529211176512684116) (lf 4899528713) (lf 4899528713)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079)) (lf 864793387331960843))) (node (node (node (lf 1368199) (lf 94563100622876) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681342992) (lf 8412724203990356328502) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135254830145686) (lf 137998105378828) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260687) (lf 101166076461092) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 981902372551442460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297269) (lf 900825485704495168) (lf 136901614297269) (lf 136901614297269)) (node (lf 140202699579599) (lf 1103478676869480486) (lf 140202699579599) (lf 140202699579599)) (lf 3227975)) (node (node (lf 6375596055) (lf 8486484153190006341676) (lf 6375596055) (lf 6375596055)) (node (lf 106115557171361) (lf 1144024264971468872) (lf 106115557171361) (lf 106115557171361)) (node (lf 876621) (lf 5682263782215928414216) (lf 876621) (lf 876621)) (lf 116553869918219)) (node (node (lf 11879620745) (lf 8043744285419708792884) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 9371972927815693402198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783927) (lf 6493929530858903093260) (lf 17114783927) (lf 17114783927)) (lf 1008911876090232839)))) (node (node (node (node (lf 548869) (lf 126452897726540) (lf 548869) (lf 548869)) (node (lf 102266259734699) (lf 8043618185729653817398) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714443) (lf 9372063005305799114848) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 6272631656766815633428) (lf 2105533) (lf 2105533))) (node (node (lf 139271) (lf 100060658843676) (lf 139271) (lf 139271)) (node (lf 12550840499) (lf 9150449853951027707962) (lf 12550840499) (lf 12550840499)) (node (lf 991329) (lf 1130507970141470742) (lf 991329) (lf 991329)) (lf 3211559)) (node (node (lf 963870385950048390) (lf 6863008545114027376684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 9150566950839874437184) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007363) (lf 1130507971886301232) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 11476967587) (lf 819754095341912116) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 123152416637004) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248936113) (lf 828750301493461000) (lf 17248936113) (lf 17248936113)) (lf 819754091852234763))) (node (node (node (lf 1335443) (lf 1117010364392734806) (lf 1335443) (lf 1335443)) (node (lf 846773498580123788) (lf 900819986133090358) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 1130493675550572552) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099197104318) (lf 7010510428015306260502) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1187857) (lf 981890277923356700) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 1144016568389828666) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 1130514567479771162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375413)) (node (node (lf 50029725442067) (lf 9150449846254446313516) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148527) (lf 1008916274136842312) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616135) (lf 1130511271360757822) (lf 61029942616135) (lf 61029942616135)) (lf 3482023)) (node (node (lf 11611185285) (lf 8265006135112823734324) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276696404100) (lf 9150548947436481200212) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056419) (lf 7231979435594699227144) (lf 2056419) (lf 2056419)) (lf 837769590141796359))) (node (node (node (lf 10000375941) (lf 125351439925259) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 9371900852629469298742) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653250196) (lf 1103463281961631756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3449251) (lf 828755800259641370) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 125351037075484) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 9150611983537613340730) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451407) (lf 137999447556128) (lf 69825364451407) (lf 69825364451407)) (lf 3211583)) (node (node (lf 1279039888305635348) (lf 1144008871808434220) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1144019871287689390) (lf 9371909869724328706120) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 57731273498697) (lf 138003608305758) (lf 57731273498697) (lf 57731273498697)) (lf 3383707)) (node (node (lf 12282355879) (lf 1008905279020564532) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1035944469642133588) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679)) (lf 981886979388424203))) (node (node (node (lf 13490069641) (lf 1008900880973791260) (lf 13490069641) (lf 13490069641)) (node (lf 1450159) (lf 1026920777712959542) (lf 1450159) (lf 1450159)) (node (lf 8120885333) (lf 1103473178103300116) (lf 8120885333) (lf 8120885333)) (node (lf 3227927) (lf 855777394668585002) (lf 3227927) (lf 3227927))) (node (node (lf 5704687637) (lf 1008926169741606940) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 1008911876090331200) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446862) (lf 134701315047462) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3195211)) (node (node (lf 4362346525) (lf 9150593961442522431532) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933595545776) (lf 116555346772044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 630829) (lf 7231790284410349322248) (lf 630829) (lf 630829)) (lf 7113768971)) (node (node (lf 96768164659336) (lf 8412697181293080428596) (lf 96768164659336) (lf 96768164659336)) (node (lf 14631395522) (lf 8412724223781565628506) (lf 14631395522) (lf 14631395522)) (node (lf 9372063017957162926262) (lf 7010483400919983849484) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1144019867529101376)))) (node (node (node (node (lf 548875) (lf 136347495530507) (lf 548875) (lf 548875)) (node (lf 26941055131685) (lf 837769593363054646) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843407) (lf 1144039658134257764) (lf 1843407) (lf 1843407)) (node (lf 1153058959936684220) (lf 7010555462912068419604) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 647179) (lf 1116992771199516700) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 7896107285733515526202) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1130525562327777302) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 1543675913) (lf 8412535047308448284716) (lf 1543675913) (lf 1543675913)) (node (lf 12953559227) (lf 1008911876761583680) (lf 12953559227) (lf 12953559227)) (node (lf 7047258211) (lf 1130514568956166192) (lf 7047258211) (lf 7047258211)) (lf 3178857)) (node (node (lf 12013887651) (lf 7379535397975390371892) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 125351439925324) (lf 117111478853827) (lf 117111478853827)) (node (lf 974899) (lf 8191075019440519381000) (lf 974899) (lf 974899)) (lf 900818890580885556))) (node (node (node (lf 1089541) (lf 1035947770123173978) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 9371846809433940754486) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 765694407004733462) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214731785) (lf 105560230330396) (lf 2214731785) (lf 2214731785)) (node (lf 9002839869819446395028) (lf 9371909862027747311674) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 1130493677161185312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 7896107278036934131756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405495) (lf 1117002666804346952) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808136231) (lf 138001460822078) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 15369281669) (lf 900818886621462580) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 981901274113589332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859763) (lf 882780298453483528) (lf 1859763) (lf 1859763)) (lf 100064618446902))) (node (node (node (lf 13221666949) (lf 1117019160485757030) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 963870382929657910) (lf 16040452267) (lf 16040452267)) (node (lf 5839052823) (lf 1130493675819008012) (lf 5839052823) (lf 5839052823)) (node (lf 3227913) (lf 84669375234074) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 963886874261880860) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1116994970223198266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195735) (lf 1130500274499485732) (lf 123710025195735) (lf 123710025195735)) (lf 3408193)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9150566955237920948296) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621361843598295112) (lf 5682227753418909384712) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3506559)) (node (node (lf 8486322024707295297670) (lf 1144013269854945332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9371927891819419615318) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 666609715362562060) (lf 7986798647) (lf 7986798647)) (lf 102261695397899))) (node (node (node (lf 352267) (lf 98961147199516) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 1116992771199942710) (lf 106114751766673) (lf 106114751766673)) (node (lf 794711) (lf 1103489670777962516) (lf 794711) (lf 794711)) (node (lf 3195163) (lf 104465953521726) (lf 3195163) (lf 3195163))) (node (node (lf 98966046916740) (lf 1035951066443415580) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 1116998268757835840) (lf 1531963) (lf 1531963)) (node (lf 193520556818464) (lf 1130525563401519142) (lf 193520556818464) (lf 193520556818464)) (lf 3490133)) (node (node (lf 87046201075363972919820304) (lf 9371972904725949218860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602263833815416992) (lf 1026938369496236108) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438291535) (lf 666607518621007880) (lf 69826438291535) (lf 69826438291535)) (lf 819749693805658123)) (node (node (lf 1400875) (lf 1008905279691817012) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 1035947768177016922) (lf 5167996941) (lf 5167996941)) (node (lf 140754200477940) (lf 765688909446594572) (lf 140754200477940) (lf 140754200477940)) (lf 963880280480464968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009264881107028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288703013) (lf 864791189114060854) (lf 3288703013) (lf 3288703013)) (node (lf 1843345) (lf 1144050653250650218) (lf 1843345) (lf 1843345)) (node (lf 1720444884563640382) (lf 81370840350740) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 81605370723245044590002182) (lf 981886979388424220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 9371846811632964010042) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 1130493676758532122) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715)) (node (node (lf 188425) (lf 8043618180232095678508) (lf 188425) (lf 188425)) (node (lf 12953559213) (lf 1026926275271098432) (lf 12953559213) (lf 12953559213)) (node (lf 13134550210374361710628) (lf 1130534360165761072) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391851)) (node (node (lf 55528894341157) (lf 8264979113515059462196) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 1117019159478976588) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056437) (lf 8191102041038283653128) (lf 2056437) (lf 2056437)) (lf 963869285364187188))) (node (node (node (lf 4630585349) (lf 1026943869403299936) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 1026920777310109750) (lf 3154468903) (lf 3154468903)) (node (lf 5704818709) (lf 1103489669972656136) (lf 5704818709) (lf 5704818709)) (node (lf 2105569) (lf 855766397270605846) (lf 2105569) (lf 2105569))) (node (node (lf 10805715085) (lf 963880277192015900) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 981886980462428218) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160135155924) (lf 138001058627616) (lf 123160135155924) (lf 123160135155924)) (lf 3473719)) (node (node (lf 14631256219) (lf 954857684640301100) (lf 14631256219) (lf 14631256219)) (node (lf 140200686117047) (lf 8412670170690432434248) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805726941351) (lf 138002265882694) (lf 135805726941351) (lf 135805726941351)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 8265042163909842763828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 8486511196778003169364) (lf 4899528773) (lf 4899528773)) (node (lf 2007269) (lf 74773770584072) (lf 2007269) (lf 2007269)) (lf 1026920779659116598))) (node (node (node (lf 319495) (lf 139646433312779) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 8486484158687564480566) (lf 1450033) (lf 1450033)) (node (lf 135254830145746) (lf 1130507969470382092) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 1035944469373550620) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7822320312737077985344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 1130514568150859812) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 2080595991) (lf 8486466138791496826924) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 9371954905720602493000) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181262891) (lf 6493884492663606050824) (lf 7181262891) (lf 7181262891)) (lf 98959536390155)) (node (node (lf 12416589991) (lf 8412670159695316156468) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 9371954913417183887446) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775)) (lf 105562176585792))) (node (node (node (lf 80999653353768227677749252) (lf 1026919677798285340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581233) (lf 864793388137316410) (lf 1581233) (lf 1581233)) (node (lf 6510256201) (lf 1130525562193559572) (lf 6510256201) (lf 6510256201)) (node (lf 3391773) (lf 909831583300108350) (lf 3391773) (lf 3391773))) (node (node (lf 954862087049461892) (lf 125351439925276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 8265096213702441074752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821409) (lf 138001058709546) (lf 17248821409) (lf 17248821409)) (lf 3473755)) (node (node (lf 15033958561) (lf 9372062976718496792620) (lf 15033958561) (lf 15033958561)) (node (lf 5033746499) (lf 1144031961552699468) (lf 5033746499) (lf 5033746499)) (node (lf 17114718439) (lf 675614715594063880) (lf 17114718439) (lf 17114718439)) (lf 900814492534374444)) (node (node (lf 90067113590792198824411146) (lf 1026919678201331764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 9372063002007264231514) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 5903633724897170210836) (lf 2089211) (lf 2089211)) (lf 109960223342664))))) (node (node (node (node (node (lf 90117) (lf 123151745384459) (lf 90117) (lf 90117)) (node (lf 102815948431523) (lf 837769591349788726) (lf 102815948431523) (lf 102815948431523)) (node (lf 1827023) (lf 9371981940512506298464) (lf 1827023) (lf 1827023)) (node (lf 2056381) (lf 7010483405318030360596) (lf 2056381) (lf 2056381))) (node (node (lf 94567664820356) (lf 837769590141796380) (lf 94567664820356) (lf 94567664820356)) (node (lf 3959857203) (lf 8412580091001303466042) (lf 3959857203) (lf 3959857203)) (node (lf 991317) (lf 1130491477466808342) (lf 991317) (lf 991317)) (node (lf 3195173) (lf 999906876395864132) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145171) (lf 7822230229749414133804) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276715) (lf 963875880487796800) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 138000118644778) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 2885984291) (lf 7822239241346715402292) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1144034160575987788) (lf 15235375299) (lf 15235375299)) (node (lf 140203773452495) (lf 693629116385280008) (lf 140203773452495) (lf 140203773452495)) (lf 1026915279751708679))) (node (node (node (lf 1204359) (lf 1026938371845161046) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 8486367065097252634678) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1130488177992351752) (lf 14430150867) (lf 14430150867)) (node (lf 9445881521099734106334) (lf 720658410730946582) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1695879) (lf 105558217064476) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 1026922976333365306) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 1130507970409906202) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 1269787) (lf 8265006130714777223212) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1144019866924957760) (lf 69823350956091) (lf 69823350956091)) (node (lf 134155788124324) (lf 16443179112) (lf 134155788124324) (lf 134155788124324)) (lf 3285391)) (node (node (lf 125905692565667) (lf 864790089602433076) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 8265105231896812109908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023651) (lf 101164197134344) (lf 2023651) (lf 2023651)) (lf 1116991672695062580))) (node (node (node (lf 10000343173) (lf 1144037459715145824) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 8412670160794827784246) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364884) (lf 134699302060040) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 720660609754202138) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 116553870311452) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503480342) (lf 9150593969139103825978) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701911) (lf 1130514567882424352) (lf 69825498701911) (lf 69825498701911)) (lf 3473723)) (node (node (lf 15944730714125) (lf 1035922479140929580) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833775) (lf 8412679177889687191624) (lf 140200551833775) (lf 140200551833775)) (node (lf 135255904018598) (lf 1130525565817438282) (lf 135255904018598) (lf 135255904018598)) (lf 3219847)) (node (node (lf 10847144912193109417990) (lf 9371846808334429126708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 1026937270387376212) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495)) (lf 102259682131979))) (node (node (node (lf 1122313) (lf 954857684640038940) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430800) (lf 1008906379203444790) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1108007568553951382) (lf 1130534357749841932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 855785095410728998) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 1008923970718318620) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 9371846814931498893376) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708973774) (lf 1130500274633703462) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260743)) (node (node (lf 6375858207) (lf 981879283881033772) (lf 6375858207) (lf 6375858207)) (node (lf 106115557105825) (lf 963886874261880908) (lf 106115557105825) (lf 106115557105825)) (node (lf 876589) (lf 5903624711100845686792) (lf 876589) (lf 876589)) (lf 117656804573212)) (node (node (lf 12416491657) (lf 8412679166894570913844) (lf 12416491657) (lf 12416491657)) (node (lf 119860593516738) (lf 1035945569153761366) (lf 119860593516738) (lf 119860593516738)) (node (lf 16577781975) (lf 6272586616372495335436) (lf 16577781975) (lf 16577781975)) (lf 1008911878707740736)))) (node (node (node (node (lf 286727) (lf 126450682920971) (lf 286727) (lf 286727)) (node (lf 102266125508770) (lf 8264979114614571089974) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040845519) (lf 1035953265735155812) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 6493992585651732906004) (lf 2007261) (lf 2007261))) (node (node (lf 253969) (lf 954863182198259740) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 9371810782835944980538) (lf 12148170899) (lf 12148170899)) (node (lf 991305) (lf 1103489670912180246) (lf 991305) (lf 991305)) (lf 3227943)) (node (node (lf 117659959222406) (lf 7084369473998944649260) (lf 117659959222406) (lf 117659959222406)) (node (lf 9224227824150619963546) (lf 9371927879724791709760) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007331) (lf 1130511270421233712) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 12013838499) (lf 9150404814656219037748) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1117015860944044108) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958065) (lf 7010483398720960593928) (lf 1958065) (lf 1958065)) (lf 837768490630152203))) (node (node (node (lf 1597587) (lf 1144031962157006934) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 7822320307239519846454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 17249067257) (lf 747680006213517334) (lf 17249067257) (lf 17249067257))) (node (node (lf 1140957193) (lf 1008911876090232860) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 9150539925943575281722) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 1130525562596212762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391797)) (node (node (lf 50031738724379) (lf 9371810775139363586092) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705591) (lf 1026930672914759752) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 138001460543550) (lf 61029942616103) (lf 61029942616103)) (lf 3359091)) (node (node (lf 15369347237) (lf 864790091615698996) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 9371909876321398472788) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 855758700689211400) (lf 2056403) (lf 2056403)) (lf 837769590141796363))) (node (node (node (lf 11074117765) (lf 1117018060974129252) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 8043744286519220420662) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1130484879725854732) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 765696606027989018) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 7114162204) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9371972912422530613306) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451359) (lf 1130534359092019232) (lf 69825364451359) (lf 69825364451359)) (lf 3244351)) (node (node (lf 1279039888305635340) (lf 7896161321232462676012) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1144019871287656622) (lf 8265123239698251857992) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 66527500755017) (lf 1130534363252768862) (lf 66527500755017) (lf 66527500755017)) (lf 3408255)) (node (node (lf 15503581351) (lf 1026919677798481972) (lf 15503581351) (lf 15503581351)) (node (lf 7047028745) (lf 1117009263874359380) (lf 7047028745) (lf 7047028745)) (node (lf 8523800663) (lf 828743704692031500) (lf 8523800663) (lf 8523800663)) (lf 1026922976333217803))) (node (node (node (lf 900799099506311300) (lf 819754091852234780) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460911) (lf 9371972910223507357750) (lf 12953460911) (lf 12953460911)) (node (lf 712789) (lf 1103478675661520916) (lf 712789) (lf 712789)) (node (lf 3277079) (lf 909820590197129258) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 1035947767908483100) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1026926274868248640) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915530088654) (lf 137999849930790) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3244363)) (node (node (lf 6509830173) (lf 9371954890327439704108) (lf 6509830173) (lf 6509830173)) (node (lf 9445602264933595545760) (lf 1117009263874179148) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 666607516339306504) (lf 1957999) (lf 1957999)) (lf 136348502523932)) (node (node (lf 101166211170440) (lf 9150566944242804670516) (lf 101166211170440) (lf 101166211170440)) (node (lf 119860593516738) (lf 1008926170412744794) (lf 119860593516738) (lf 119860593516738)) (node (lf 2039929) (lf 720652910891106316) (lf 2039929) (lf 2039929)) (lf 1144019866924613643)))) (node (node (node (node (lf 286739) (lf 963886877550231636) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 9150422830154240180278) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843401) (lf 1117019159479009382) (lf 1843401) (lf 1843401)) (node (lf 2089087) (lf 855785094202769428) (lf 2089087) (lf 2089087))) (node (node (lf 385055) (lf 1144014369366392860) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 8043681238323460374586) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 134700241584150) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162411)) (node (node (lf 188437) (lf 819749697295401004) (lf 188437) (lf 188437)) (node (lf 12685107381) (lf 9150593972437638709312) (lf 12685107381) (lf 12685107381)) (node (lf 7047258149) (lf 1130525564072607792) (lf 7047258149) (lf 7047258149)) (lf 3228009)) (node (node (lf 15235113123) (lf 837768491838160948) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 1117018059967332428) (lf 125907571876035) (lf 125907571876035)) (node (lf 679987) (lf 720650714149552136) (lf 679987) (lf 679987)) (lf 900818886352863243))) (node (node (node (lf 872488965) (lf 119853881704459) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 954863182198439990) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 101165136658454) (lf 2105593) (lf 2105593))) (node (node (lf 3288473609) (lf 1116998268757737500) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 8265123232001670463546) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305051) (lf 1130494776672829472) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 120409073868947) (lf 8265042159511796252716) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 1144024264971223112) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118798918) (lf 1130534361105285182) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375481)) (node (node (lf 99517413499013) (lf 7822320306140008218676) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 9150566961834990714964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1728691) (lf 8191237149027105013768) (lf 1728691) (lf 1728691)) (lf 963870384875814966))) (node (node (node (lf 13221798021) (lf 1144040758250029158) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 9371909859828724056118) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 1130494775330652172) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 855785095008075808) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 981901273039798300) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1144016568390074426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 138001058660388) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 2214846487) (lf 8043744281021662281772) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 8412724213885960978504) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960523) (lf 5903588682303826657288) (lf 7449960523) (lf 7449960523)) (lf 3539327)) (node (node (lf 11879637157) (lf 7896161325630509187124) (lf 11879637157) (lf 11879637157)) (node (lf 50033081294923) (lf 8412724221582542372950) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575)) (lf 1144016568994218042))) (node (node (node (lf 614411) (lf 954862082686615580) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 1144014369366818870) (lf 12953460909) (lf 12953460909)) (node (lf 8120885321) (lf 134700107087892) (lf 8120885321) (lf 8120885321)) (node (lf 3244315) (lf 122058139484230) (lf 3244315) (lf 3244315))) (node (node (lf 116558232961156) (lf 123152416636956) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 1144019866924712000) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321437) (lf 137999850209318) (lf 15101321437) (lf 15101321437)) (lf 3359067)) (node (node (lf 123708011454609) (lf 1035922479409578028) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 1035945568885194828) (lf 1597507) (lf 1597507)) (node (lf 69826438291503) (lf 5903633718300100444168) (lf 69826438291503) (lf 69826438291503)) (lf 837764092583575559)) (node (node (lf 32438747504683) (lf 9150593965840568942644) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 9371981937213971415130) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284664) (lf 855760901994168332) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008916276754251848)))) (node (node (node (node (lf 1106053) (lf 1144030862645379156) (lf 1106053) (lf 1106053)) (node (lf 3020201997) (lf 7896071254737473241142) (lf 3020201997) (lf 3020201997)) (node (lf 123159128375440) (lf 1103458883646619656) (lf 123159128375440) (lf 123159128375440)) (node (lf 1720444884563509310) (lf 6272586621870053474326) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187975) (lf 1008908577555300380) (lf 1187975) (lf 1187975)) (node (lf 29140480991253) (lf 954865381221695546) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287405265141786) (lf 1130494776270176282) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309867)) (node (node (lf 2214764553) (lf 8412553061706957799468) (lf 2214764553) (lf 2214764553)) (node (lf 12685058221) (lf 9150611986836148224064) (lf 12685058221) (lf 12685058221)) (node (lf 125909316706469) (lf 138001461477438) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 10773348923200854310916) (lf 8486340042399976734772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571875973) (lf 136347495776332) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007267) (lf 6494019600652427411464) (lf 2007267) (lf 2007267)) (lf 963869282075574283))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 100062672289846) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 134699301781512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105537) (lf 855766399552307222) (lf 2105537) (lf 2105537))) (node (node (lf 1187981) (lf 1008916274136809500) (lf 1187981) (lf 1187981)) (node (lf 11437260579116744491030) (lf 9150566947541339553850) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 1130507970812559392) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 119859250946194) (lf 963864884029259820) (lf 119859250946194) (lf 119859250946194)) (node (lf 140200686117039) (lf 954873079279550536) (lf 140200686117039) (lf 140200686117039)) (node (lf 135255904018658) (lf 134705073340486) (lf 135255904018658) (lf 135255904018658)) (lf 3473785)) (node (node (lf 1368103) (lf 8412616116499787612212) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1008922871877861460) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007253) (lf 999873891047030792) (lf 2007253) (lf 2007253)) (lf 1026920777309929483))) (node (node (node (lf 581639) (lf 1144050653854679160) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 981884781439172662) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060220809366) (lf 137998105100300) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162383) (lf 87967910117408) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 116555346771996) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7896107289032050409536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862863) (lf 1130525563267301412) (lf 140202833862863) (lf 140202833862863)) (lf 3227973)) (node (node (lf 4228112411) (lf 963864885371519020) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 8486529204579442917448) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 630578719320277000) (lf 61030076604459) (lf 61030076604459)) (lf 102258473926667)) (node (node (lf 11879637129) (lf 8486457135990288580660) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 8486529212276024311894) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130743) (lf 5903633720499123699724) (lf 16712130743) (lf 16712130743)) (lf 105558217064459))) (node (node (node (lf 81000833945388945089052676) (lf 1035926877187244060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450129) (lf 7822284280641524072506) (lf 1450129) (lf 1450129)) (node (lf 8120967253) (lf 134700107366420) (lf 8120967253) (lf 8120967253)) (node (lf 3440925) (lf 104460584534078) (lf 3440925) (lf 3440925))) (node (node (lf 116560313360516) (lf 1117018059967332380) (lf 116560313360516) (lf 116560313360516)) (node (lf 1414164371814563866) (lf 8412670166292385923136) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564941984) (lf 1130507971483648042) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490139)) (node (node (lf 123158188531856) (lf 6863008549512073887796) (lf 123158188531856) (lf 123158188531856)) (node (lf 13624713411) (lf 1008926169741606988) (lf 13624713411) (lf 13624713411)) (node (lf 16040911055) (lf 8191029983444245594120) (lf 16040911055) (lf 16040911055)) (lf 94567060308012)) (node (node (lf 90068884478223274941366282) (lf 1116991671688314932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8486529217773582450784) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 828744804740546580) (lf 2056411) (lf 2056411)) (lf 1117002667811340360))))) (node (node (node (node (node (lf 155653) (lf 125353386082380) (lf 155653) (lf 155653)) (node (lf 837765199746654370) (lf 7822257256844736544822) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1958095) (lf 1117015860944126048) (lf 1958095) (lf 1958095)) (node (lf 2105589) (lf 7453205263087864905748) (lf 2105589) (lf 2105589))) (node (node (lf 11543904397) (lf 864791188308672540) (lf 11543904397) (lf 11543904397)) (node (lf 3959873587) (lf 8486367067296275890234) (lf 3959873587) (lf 3959873587)) (node (lf 8120967241) (lf 1130496975025029142) (lf 8120967241) (lf 8120967241)) (node (lf 3227941) (lf 122052770775110) (lf 3227941) (lf 3227941))) (node (node (lf 100065692762246) (lf 8043591158634331406380) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911211163) (lf 9371909865326282195008) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 1130534359763107882) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 2886000675) (lf 8043600170231632674868) (lf 2886000675) (lf 2886000675)) (node (lf 1017928978064244931) (lf 1026943867054456908) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 140203773452463) (lf 6272613635771236352008) (lf 140203773452463) (lf 140203773452463)) (lf 1026915282100977708))) (node (node (node (lf 1335431) (lf 1035945571099918422) (lf 1335431) (lf 1335431)) (node (lf 846773498580123812) (lf 864791191127326774) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698586323) (lf 1130491476527284232) (lf 14698586323) (lf 14698586323)) (node (lf 9445881521099734106302) (lf 6272631657866327261206) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1695919) (lf 954868679756480540) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 102261695545402) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1130511268944838682) (lf 122610245001371) (lf 122610245001371)) (lf 3260721)) (node (node (lf 32437673631771) (lf 8412580083304722071596) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956087) (lf 9372062987713613070400) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 16845832296) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 125906229436579) (lf 7822284277342989189172) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 8412679184486756958292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023635) (lf 999900281473581064) (lf 2023635) (lf 2023635)) (lf 1144013270459334708))) (node (node (node (lf 11074084997) (lf 1144037459110920203) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 954863183674900534) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 137997836943368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3285391) (lf 7453223280784909303834) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 117653516156956) (lf 1319057) (lf 1319057)) (node (lf 101717107957911) (lf 9371954898024021098554) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701903) (lf 1130525562998865952) (lf 69825498701903) (lf 69825498701903)) (lf 3506491)) (node (node (lf 18143888187405) (lf 94565114150956) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327662) (lf 963880278534307912) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1108016365720846502) (lf 138002266128458) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 954862082686812212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028805) (lf 9150611997831264501844) (lf 7047028805) (lf 7047028805)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479)) (lf 954865381221548043))) (node (node (node (lf 9740205138888510980100) (lf 963864884028997660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 9150593966940080570422) (lf 11879702701) (lf 11879702701)) (node (lf 6510272597) (lf 1130488178797658132) (lf 6510272597) (lf 6510272597)) (node (lf 3326223) (lf 999900283486847014) (lf 3326223) (lf 3326223))) (node (node (lf 3557007381) (lf 1026938369496236060) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184567) (lf 954868679756578880) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465621479638) (lf 1130507971215212582) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293511)) (node (node (lf 1318945) (lf 9150566939844758159404) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 1008922871206674508) (lf 141300197695665) (lf 141300197695665)) (node (lf 827469) (lf 828743704423596040) (lf 827469) (lf 827469)) (lf 119852807454731)) (node (node (lf 12416589961) (lf 963869283418030132) (lf 12416589961) (lf 12416589961)) (node (lf 13826089154) (lf 9371981935014948159574) (lf 13826089154) (lf 13826089154)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943)) (lf 105560230330379)))) (node (node (node (node (lf 155659) (lf 7114162187) (lf 155659) (lf 155659)) (node (lf 102266259726498) (lf 8412553067204515938358) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101190345) (lf 9371981942711529554020) (lf 15101190345) (lf 15101190345)) (node (lf 2007229) (lf 8781397857995132813332) (lf 2007229) (lf 2007229))) (node (node (lf 253963) (lf 981884780365135900) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 900822185156345914) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 137998776188950) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 963870385950048390) (lf 819749695282135084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224218816401005428890) (lf 8412724209487914467392) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1035953273856082082) (lf 134701986136112) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391845)) (node (node (lf 15235063971) (lf 9371765743541136310324) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1144037459110920268) (lf 55531042054213) (lf 55531042054213)) (node (lf 17181819056) (lf 7231844327605877866504) (lf 17181819056) (lf 17181819056)) (lf 864790093561856052))) (node (node (node (lf 1597603) (lf 1144031961552699403) (lf 1597603) (lf 1597603)) (node (lf 846773498580074636) (lf 7896107283534492270646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 2105599) (lf 8191102048734865047574) (lf 2105599) (lf 2105599))) (node (node (lf 2214731789) (lf 1026926274868150300) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 9371900854828492554298) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029609626) (lf 137999044902938) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424565)) (node (node (lf 50031738740763) (lf 900814488574951468) (lf 50031738740763) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 1035937872303718472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 1130514569895690302) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 12148056197) (lf 9150449850652492824628) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 8265123246295321624660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056371) (lf 8191210127429340741640) (lf 2056371) (lf 2056371)) (lf 864791188308672523))) (node (node (node (lf 13221601413) (lf 1144039658134208523) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 8265105215404137693238) (lf 11745452199) (lf 11745452199)) (node (lf 6376054855) (lf 1130488178260787212) (lf 6376054855) (lf 6376054855)) (node (lf 3383707) (lf 855785094605422618) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 136347495530524) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1035930175990972474) (lf 105015642841239) (lf 105015642841239)) (node (lf 105784551419033653416149022) (lf 1130494776941264932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 8265096202707324796972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019321196298414) (lf 8486484168583169130568) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66527500738633) (lf 138004682096744) (lf 66527500738633) (lf 66527500738633)) (lf 3441023)) (node (node (lf 15503646887) (lf 98963160662068) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 1144030862041235540) (lf 13490495625) (lf 13490495625)) (node (lf 8523800631) (lf 7010429357724455305228) (lf 8523800631) (lf 8523800631)) (lf 102261695397895))) (node (node (node (lf 106507) (lf 864790088797028380) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1035927976967716918) (lf 12953460909) (lf 12953460909)) (node (lf 6510272585) (lf 1130500273425743892) (lf 6510272585) (lf 6510272585)) (node (lf 3293463) (lf 855780693203468336) (lf 3293463) (lf 3293463))) (node (node (lf 117110136283283) (lf 1144034160575987740) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711688377) (lf 1035933474257207360) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1103492970520854566) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 53330676293661) (lf 1026915280154820652) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 1144030862041055308) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438324327) (lf 7453151213295266594824) (lf 69826438324327) (lf 69826438324327)) (lf 139646432673803)) (node (node (lf 101166882275464) (lf 9371927873127721943092) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167996997) (lf 9150593986731289870426) (lf 5167996997) (lf 5167996997)) (node (lf 8121147497) (lf 7453205258689818394636) (lf 8121147497) (lf 8121147497)) (lf 109960223096904)))) (node (node (node (node (lf 548883) (lf 1008922873824018516) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 9371783759039157452854) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101141137) (lf 1144040757645885542) (lf 15101141137) (lf 15101141137)) (node (lf 69826438225983) (lf 101165002719252) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647199) (lf 864793387331960860) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 900822187169611834) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 1130534358420930582) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195179)) (node (node (lf 2214780937) (lf 9371765739143089799212) (lf 2214780937) (lf 2214780937)) (node (lf 12685107373) (lf 9371954901322555981888) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 134701986414640) (lf 57731139018789) (lf 57731139018789)) (lf 3309929)) (node (node (lf 8338730055520019054755) (lf 7822257255745224917044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 1144039658134208588) (lf 125908377182403) (lf 125908377182403)) (node (lf 1666396739890462770) (lf 6272631650169745866760) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965106819124))) (node (node (node (lf 1409359877) (lf 1144034161180262490) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 963870381587398710) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 138001058430984) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 999900282413105174) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288604689) (lf 1144019866924613660) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 8412697184591615311930) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853205) (lf 1130496975696117792) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 12483518610) (lf 900814490588217388) (lf 12483518610) (lf 12483518610)) (node (lf 140200686117051) (lf 7896161336625625464904) (lf 140200686117051) (lf 140200686117051)) (node (lf 108203214755541699262988326) (lf 134703328313412) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408249)) (node (node (lf 125906229502117) (lf 7896107282434980642868) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 9371927890719907987540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224480056518695862450) (lf 882780300735184904) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1008906381149601846))) (node (node (node (lf 73735) (lf 136347495776267) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 8265123229802647207990) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 855771897110446112) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 1008922871206674460) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9372062984415078187066) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 1130507971080994852) (lf 140202833862875) (lf 140202833862875)) (lf 3506497)) (node (node (lf 4228128799) (lf 8265105209906579554348) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 1008916274808094792) (lf 175926223028256) (lf 175926223028256)) (node (lf 7449960491) (lf 6051162634893771505672) (lf 7449960491) (lf 7449960491)) (lf 94560953008139)) (node (node (lf 12416508069) (lf 8043735278220454035508) (lf 12416508069) (lf 12416508069)) (node (lf 58829174317131) (lf 1008923971389489238) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114800375) (lf 8191020978444014092300) (lf 17114800375) (lf 17114800375)) (lf 1144016568389681163))) (node (node (node (lf 1155085) (lf 981883680853491740) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 9372062982216054931510) (lf 11879686289) (lf 11879686289)) (node (lf 712777) (lf 137998641971220) (lf 712777) (lf 712777)) (node (lf 3277083) (lf 122058139566174) (lf 3277083) (lf 3277083))) (node (node (lf 116560313360530) (lf 1117015860944044060) (lf 116560313360530) (lf 116560313360530)) (node (lf 32439015923739) (lf 7896161332227578953792) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321377) (lf 1130534359494672422) (lf 15101321377) (lf 15101321377)) (lf 3391835)) (node (node (lf 12886220944) (lf 1116987273641803820) (lf 12886220944) (lf 12886220944)) (node (lf 4765294659) (lf 117654858416204) (lf 4765294659) (lf 4765294659)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 837764092583575563)) (node (node (lf 58827831877675) (lf 9371954894725486215220) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1117012562409242714) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 76972793839628) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1026930675263766600)))) (node (node (node (node (lf 1204357) (lf 1144030862041055243) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 8043645207327418089526) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 828750302432985110) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433745) (lf 102261695397916) (lf 1433745) (lf 1433745)) (node (lf 169328347856932) (lf 963872580610654266) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610379350171) (lf 1130496975293464602) (lf 122610379350171) (lf 122610379350171)) (lf 3326251)) (node (node (lf 270357) (lf 837764095804915756) (lf 270357) (lf 270357)) (node (lf 864795044787683500) (lf 9371972915721065496640) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 134155788370116) (lf 134703329247300) (lf 134155788370116) (lf 134155788370116)) (lf 3457387)) (node (node (lf 11611185315) (lf 837768493851426868) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 139646433312844) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007251) (lf 792708305905909768) (lf 2007251) (lf 2007251)) (lf 1008905281637974068))) (node (node (node (lf 4630618117) (lf 123154362876000) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 1144014369366573110) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 137997836664840) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 82470351978518) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805715081) (lf 109958276907036) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 9371927876426256826426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 1103489671583268896) (lf 53332690034775) (lf 53332690034775)) (lf 3359035)) (node (node (lf 119859250946194) (lf 981879282807177260) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015911309487) (lf 9150539933640156676168) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108016365720846502) (lf 138003608223814) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 56628540203047) (lf 8486403092794760036404) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221)) (lf 100064618692662))) (node (node (node (lf 1122439) (lf 810742494416699420) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 9150566945342316298294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951382) (lf 1130514566540247052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 909815092638990368) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 1117009263874179100) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 8265042170506912530496) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245099727) (lf 1130534359360454692) (lf 122610245099727) (lf 122610245099727)) (lf 3162439)) (node (node (lf 6375596059) (lf 9150548925446248644652) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1026930673317609544) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355938164155175485482) (lf 630578721601978376) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 105557411463179)) (node (node (lf 12416508041) (lf 9150539922645040398388) (lf 12416508041) (lf 12416508041)) (node (lf 58829979607107) (lf 1026938369899003990) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114783975) (lf 6051207673089068548108) (lf 17114783975) (lf 17114783975)) (lf 954868679756480523))) (node (node (node (lf 81000834017446539126980612) (lf 98963160465436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460881) (lf 7896071256936496496698) (lf 12953460881) (lf 12953460881)) (node (lf 794709) (lf 137998642249748) (lf 794709) (lf 794709)) (node (lf 3490077) (lf 999903577860980798) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 136347495776284) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 954868681233039424) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 138000118366250) (lf 1859683) (lf 1859683)) (lf 3539291)) (node (node (lf 123158188531856) (lf 7084369478396991160372) (lf 123158188531856) (lf 123158188531856)) (node (lf 14161584323) (lf 1026940568519524428) (lf 14161584323) (lf 14161584323)) (node (lf 16040911023) (lf 675614717875765256) (lf 16040911023) (lf 16040911023)) (lf 981879282806915079)) (node (node (lf 90068884532267570048622602) (lf 1144013269855191092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1026943867457142880) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 5903651739295679725588) (lf 2056379) (lf 2056379)) (lf 1144024265575612488))))) (node (node (node (node (node (lf 286725) (lf 125351037075467) (lf 286725) (lf 286725)) (node (lf 95669055742114) (lf 7896044233139708969014) (lf 95669055742114) (lf 95669055742114)) (node (lf 14966972619) (lf 1144037459111002208) (lf 14966972619) (lf 14966972619)) (node (lf 2105565) (lf 8191075026037589147668) (lf 2105565) (lf 2105565))) (node (node (lf 139275) (lf 900819985864507420) (lf 139275) (lf 139275)) (node (lf 12282405043) (lf 864793390150582330) (lf 12282405043) (lf 12282405043)) (node (lf 794697) (lf 1130500273559961622) (lf 794697) (lf 794697)) (lf 3162407)) (node (node (lf 117657878806662) (lf 810742498040643628) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150620029098) (lf 8265123235300205346880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 138001058758704) (lf 15369789603) (lf 15369789603)) (lf 3408225)) (node (node (lf 11208532131) (lf 8264961099116549947444) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1035951066443415628) (lf 1613893) (lf 1613893)) (node (lf 1144045712428351662) (lf 6493974564656153624584) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1144008871808172039))) (node (node (node (lf 1597575) (lf 117654858416139) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 9150449851752004452406) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1103472077786349576) (lf 14295916739) (lf 14295916739)) (node (lf 9445881521099733975230) (lf 6493992586751244533782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 113261375783046) (lf 963875879145439260) (lf 113261375783046) (lf 113261375783046)) (node (lf 103916265447573) (lf 1116994970222952506) (lf 103916265447573) (lf 103916265447573)) (node (lf 120410684874907) (lf 137999044624410) (lf 120410684874907) (lf 120410684874907)) (lf 3309873)) (node (node (lf 50029859676187) (lf 864785693569187884) (lf 50029859676187) (lf 50029859676187)) (node (lf 69823350956079) (lf 963880277192048712) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029942616163) (lf 138004682702958) (lf 61029942616163) (lf 61029942616163)) (lf 3342703)) (node (node (lf 12148121765) (lf 8043645206227906461748) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 963886875604074580) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023603) (lf 101164197412872) (lf 2023603) (lf 2023603)) (lf 1144013269854748683))) (node (node (node (lf 13221568645) (lf 1035953267681312868) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163))) (node (node (lf 1450129) (lf 123151745384476) (lf 1450129) (lf 1450129)) (node (lf 105015777091751) (lf 1026922976736215098) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 134700912672800) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 10477894764999764770828) (lf 1116987273641558060) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019871287689398) (lf 9150548940839411433544) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 66527500755045) (lf 1130534361910591562) (lf 66527500755045) (lf 66527500755045)) (lf 3359103)) (node (node (lf 15503515811) (lf 963869282075770932) (lf 15503515811) (lf 15503515811)) (node (lf 4899512329) (lf 9371972926716181774420) (lf 4899512329) (lf 4899512329)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447)) (lf 981886982408585274))) (node (node (node (lf 13490004101) (lf 981879282806915100) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 9371954895824997842998) (lf 12953460911) (lf 12953460911)) (node (lf 5839167561) (lf 1103472078591655956) (lf 5839167561) (lf 5839167561)) (node (lf 3211543) (lf 855777392386883626) (lf 3211543) (lf 3211543))) (node (node (lf 5704491029) (lf 117654858416156) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 963875879145537600) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479630) (lf 1103489671985922086) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3342663)) (node (node (lf 2214830097) (lf 1008900881645305900) (lf 2214830097) (lf 2214830097)) (node (lf 7121298999747529801888) (lf 1026937269984591948) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 827437) (lf 7010429355525432049672) (lf 827437) (lf 827437)) (lf 125351036682251)) (node (node (lf 101166882275492) (lf 8265123228703135580212) (lf 101166882275492) (lf 101166882275492)) (node (lf 14631420107) (lf 1144031961552863318) (lf 14631420107) (lf 14631420107)) (node (lf 16577650871) (lf 7453178237092054122508) (lf 16577650871) (lf 16577650871)) (lf 1116998269764829248)))) (node (node (node (node (lf 286731) (lf 136348502523980) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 8486340043499488362550) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 1117018059967381604) (lf 1695945) (lf 1695945)) (node (lf 1810621) (lf 6494019607249497178132) (lf 1810621) (lf 1810621))) (node (node (lf 385035) (lf 1008906378532012060) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 7822320309438543102010) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 1130514567211335702) (lf 52232909905947) (lf 52232909905947)) (lf 3309863)) (node (node (lf 2214780949) (lf 8043600165833586163756) (lf 2214780949) (lf 2214780949)) (node (lf 9224227823600260169882) (lf 8486511185782886891584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 138000521019440) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 11476983971) (lf 7084387492795500675124) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1035953265466703948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 974931) (lf 720650711867850760) (lf 974931) (lf 974931)) (lf 864790088797028363))) (node (node (node (lf 873787397950718084) (lf 1026940568519524363) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1433647) (lf 900819988146356278) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 17249067233) (lf 6494019608349008805910) (lf 17249067233) (lf 17249067233))) (node (node (lf 3288473613) (lf 1035933474257109020) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 963872581952913466) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224362949183415074970) (lf 1130534358689366042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506485)) (node (node (lf 85232590831888008332066826) (lf 7822320301741961707564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 109958276939848) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808365607) (lf 1130525565012131902) (lf 61029808365607) (lf 61029808365607)) (lf 3424627)) (node (node (lf 15369412773) (lf 9371810779537410097204) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 8412697198885266473044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 855758702970912776) (lf 1859795) (lf 1859795)) (lf 900819990092513334))) (node (node (node (lf 11074183301) (lf 126450951569419) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 8412679167994082541622) (lf 12819226795) (lf 12819226795)) (node (lf 6376054807) (lf 1130491476795719692) (lf 6376054807) (lf 6376054807)) (node (lf 3178761) (lf 909811792090808346) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 139646433067036) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9371981919621785370682) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658223678075989245982) (lf 1130496975964553252) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375425)) (node (node (lf 1279039888305586188) (lf 954857686116761644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 981894677043822664) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 5460866824533992112136) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473791)) (node (node (lf 127005875364007) (lf 1116991671688069172) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490487432) (lf 981902373625217110) (lf 13490487432) (lf 13490487432)) (node (lf 7986798679) (lf 7231790286609372577804) (lf 7986798679) (lf 7986798679)) (lf 102263641948218))) (node (node (node (lf 221195) (lf 900818886352863260) (lf 221195) (lf 221195)) (node (lf 1450157) (lf 9371981917422762115126) (lf 1450157) (lf 1450157)) (node (lf 8120967255) (lf 134702523645972) (lf 8120967255) (lf 8120967255)) (node (lf 3326231) (lf 104465953243198) (lf 3326231) (lf 3326231))) (node (node (lf 117110136283269) (lf 1026943867054456860) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116998273120780468) (lf 105560230428736) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510338081) (lf 1130514568285077542) (lf 6510338081) (lf 6510338081)) (lf 3424597)) (node (node (lf 6510092321) (lf 9150611975841031946284) (lf 6510092321) (lf 6510092321)) (node (lf 9445602264933327044768) (lf 1008923970718318668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438324271) (lf 8191020976244990836744) (lf 69826438324271) (lf 69826438324271)) (lf 810742494416699403)) (node (node (lf 101166882259080) (lf 8412724202890844700724) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161192) (lf 8191075021639542636556) (lf 206716307161192) (lf 206716307161192)) (lf 954873081225707592)))) (node (node (node (node (lf 548899) (lf 116555346771979) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646737) (lf 9372063008604333998182) (lf 1646737) (lf 1646737)) (node (lf 1720444884563640414) (lf 882786895523250196) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 647215) (lf 102259682131996) (lf 647215) (lf 647215)) (node (lf 6863008549520194945170) (lf 9150485882748046737466) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224209946) (lf 1130491477735243802) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244331)) (node (node (lf 270359) (lf 7084387488397454164012) (lf 270359) (lf 270359)) (node (lf 12953559221) (lf 8486529200181396406336) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 138000521297968) (lf 6778560549) (lf 6778560549)) (lf 3342697)) (node (node (lf 1351717) (lf 8043618184630142189620) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 126450951569484) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023669) (lf 6493992579054663139336) (lf 2023669) (lf 2023669)) (lf 954862086109429812))) (node (node (node (lf 2483101701) (lf 1144034160575987723) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 1008906378532192310) (lf 7449485359) (lf 7449485359)) (node (lf 5704933397) (lf 1130507969201946632) (lf 5704933397) (lf 5704933397)) (node (lf 17249018049) (lf 101165136936982) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731940489) (lf 954873077803057180) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 8486484160886587736122) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1130500274231050272) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 14631002258) (lf 9371846803936382615596) (lf 14631002258) (lf 14631002258)) (node (lf 106115691372719) (lf 8265096218100487585864) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526567) (lf 138001863475268) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 125906229436549) (lf 8043681235024925491252) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 8412724220483030745172) (lf 1646665) (lf 1646665)) (node (lf 2040053) (lf 999873890375745544) (lf 2040053) (lf 2040053)) (lf 1008906378532012043))) (node (node (node (lf 188423) (lf 139647037456490) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 8412697182392592056374) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631447) (lf 1130500272888872972) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178765) (lf 882793492593016864) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 1026937269984591900) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 900825483691229248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162959) (lf 137999715713060) (lf 123710025162959) (lf 123710025162959)) (lf 3522881)) (node (node (lf 6375612447) (lf 8412679162496524402732) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 9150593976835685220424) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459499) (lf 6272523563778688778248) (lf 7181459499) (lf 7181459499)) (lf 98965106622492)) (node (node (lf 11208532105) (lf 8265096207105371308084) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 9150593984532266614870) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130791) (lf 666609717644263436) (lf 16712130791) (lf 16712130791)) (lf 900825487650652224))) (node (node (node (lf 42334217805837) (lf 1008905279020367900) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460881) (lf 7379562422871689527354) (lf 12953460881) (lf 12953460881)) (node (lf 991319) (lf 1130514567077117972) (lf 991319) (lf 991319)) (node (lf 3375389) (lf 882809985267433534) (lf 3375389) (lf 3375389))) (node (node (lf 954862087049461892) (lf 1144037459110920220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 8043735284817523802176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304993) (lf 1130500274902138922) (lf 15101304993) (lf 15101304993)) (lf 3440987)) (node (node (lf 15033704592) (lf 1144008871808679980) (lf 15033704592) (lf 15033704592)) (node (lf 5033730115) (lf 1117010363385823308) (lf 5033730115) (lf 5033730115)) (node (lf 13503584176538181550126) (lf 7010438362724686807048) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 864785695515344940)) (node (node (lf 58827831894059) (lf 8486529193584326639668) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1144034160576118874) (lf 6375989323) (lf 6375989323)) (node (lf 140754200461496) (lf 909804097522712588) (lf 140754200461496) (lf 140754200461496)) (lf 1035937874518523976)))) (node (node (node (node (lf 1335429) (lf 981902375571374166) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 8265006136212335362102) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1103463281693196296) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388927) (lf 7010483406417541988374) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695889) (lf 1116994970222805020) (lf 1695889) (lf 1695889)) (node (lf 169328347856916) (lf 981886979388571706) (lf 169328347856916) (lf 169328347856916)) (node (lf 121510733439179) (lf 1130500273828397082) (lf 121510733439179) (lf 121510733439179)) (lf 3178801)) (node (node (lf 172041) (lf 9371783753541599313964) (lf 172041) (lf 172041)) (node (lf 1564735) (lf 9371981922920320254016) (lf 1564735) (lf 1564735)) (node (lf 134155788370084) (lf 138002266783818) (lf 134155788370084) (lf 134155788370084)) (lf 3506539)) (node (node (lf 12148056227) (lf 9150422829054728552500) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276696404162) (lf 1144050653250650188) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007219) (lf 7453277314084833198088) (lf 2007219) (lf 2007219)) (lf 1026919680147488820))) (node (node (node (lf 4630814725) (lf 123152416636939) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 7896161326730020814902) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 1130514566271811592) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 6272613645666841002010) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 1117002666804314140) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 8412724206189379584058) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 1130511269347491872) (lf 53332690034767) (lf 53332690034767)) (lf 3391803)) (node (node (lf 18143888236565) (lf 1008900880974053420) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866551) (lf 9371900862525073948744) (lf 140200551866551) (lf 140200551866551)) (node (lf 130857387704486) (lf 16845176902) (lf 130857387704486) (lf 130857387704486)) (lf 3539321)) (node (node (lf 10846928735012479320070) (lf 900818888634728500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 9371954912317672259668) (lf 7047028807) (lf 7047028807)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543)) (lf 1116992772206690358))) (node (node (node (lf 1237127) (lf 837764092583575580) (lf 1237127) (lf 1237127)) (node (lf 1369121227842879504) (lf 9371927874227233570870) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135254360342678) (lf 1130525561656688652) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244303) (lf 999887085186564128) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 1144030862041055260) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 8412616123096857378880) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612375) (lf 1130496976098770982) (lf 140202699612375) (lf 140202699612375)) (lf 3211591)) (node (node (lf 4228112407) (lf 8412697176895033917484) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 9150611991234194735176) (lf 106115557171377) (lf 106115557171377)) (node (lf 876645) (lf 5534689829625983565832) (lf 876645) (lf 876645)) (lf 116557292929052)) (node (node (lf 12416589989) (lf 9371900851529957670964) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 9150611998930776129622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114783959) (lf 6272568601973985820684) (lf 17114783959) (lf 17114783959)) (lf 963875882433953856))) (node (node (node (lf 94567664820356) (lf 1116991671687872540) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466419) (lf 8043645209526441345082) (lf 1466419) (lf 1466419)) (node (lf 8120868937) (lf 1130534358286712852) (lf 8120868937) (lf 8120868937)) (node (lf 3522845) (lf 999906875724578884) (lf 3522845) (lf 3522845))) (node (node (lf 5838921751) (lf 1144050653250650140) (lf 5838921751) (lf 5838921751)) (node (lf 105016045559979) (lf 9150539929242110165056) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 1130514568553513002) (lf 6913040483) (lf 6913040483)) (lf 3211615)) (node (node (lf 1335331) (lf 7379517383576880857140) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 119853881704524) (lf 15235326147) (lf 15235326147)) (node (lf 17114718415) (lf 5903651732698609958920) (lf 17114718415) (lf 17114718415)) (lf 981879285827190828)) (node (node (lf 90068884532267569981440010) (lf 9372062981116543303732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 7010456383720266088468) (lf 2105595) (lf 2105595)) (lf 117656804573260))))))
set_option maxRecDepth 524288 in
private def p26415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a9432f834f0c860d1c34582b7037d3c3e787804b04e2020275bc25d1d6e06fa791c7410d0d3c5612485fd0bf23c9c1a44f138e8619c2787c1251e1e09242fe85f9069204947938f0f8c0617f4114822d1e1b093c63f4271824a180c2fe85f9013a0d2413880bb045208b463fc189041925663a086dc8f0f1d0c32e477f8bfa17e4124835d069104960928d268d1b16b42d0805f00c20b5c78a41258bfa17e4346877d1996049468c8359068e0b2464a81e5022a311a3bec5fd0bf20d6c1a441259e3e3414092821119ba084c631804b1996078c623807f1e260b2408a8c948d1b049478f8d05013a092468c821104263374631866b809601fa322c0cf020907de33587230d1904962fe85f9024a25641a34125869e3c7c68285fb0bfa049448c896303ee1dfc3be8c7f00e217e42d585a10f0e3c9404e80a504920cdc68c864519963a3c4a9c45902151e1e30185ff0bfa17e43c3834d05c6254c4bcc27906e1254e64a85fb024a17e42d585a11d1e352c6a0846308aa254a3c3c34f1e3e34142fd85fd024a24644b181f70efa31fc0388f0c824b31fc78f8d0500e217f42fc81250f0e247c4bb81f712f20d3c7918f0d813a02941248d190c8a332c1ad8d2692f317f42fc83471e1a17f478f8d05024a17e41a48253068e31fc2d685a1192a0b5c78782e708ee25e2791cf1f1a0a04947918f2786b2349a791c34f1e3e34142fe85f9123e25dc0fb878700e231fc68c86030bfe17ec1a682e306e23a3c6a58f171e561a9278fc5fd1e35049678f834f024a31fc2fd85f900e23c8c6a58f2f013a02941178253049233d468c80591e4d3cbe1a7805f0bfa17e41a682b7059e33d402c8185047206fc343863f0d3e3cbc68c8f2b04b93cbe13b8f2d8806029a791c071024a017c63f85fd0bf23c5c791834d056e0b3c67a8059030a08e40df868b0c86197c04c80a91e3a029c65784010922351a795c0a91a3202bc0598c63188e3ca602080829e4717ec0528f1d195e12441f38d469e3f3c7c092cc7f0bfa17ec2fc8c95024a352c7948349014a093c2758d0508963c3e79180c9019a3c3a794c1251a96325402b8c7f0bf617e41a78f25013a02941178249049e346468280711e4f19147478cca9e4b17f42fc834d05c6349a791c0570bfa17e41a38349056e08bc129810119ea19b40c281bf0c93191c3474125898e12ec09286490b561684231855f12b51c663a287189e431a3c04c86470cc53c7e2fe85f91e1a0d1a78ec5fd0bf63c4278dc24f041131fe48d8ccb1e3232bc0ac8c951a4e17f42fc82c906b60d1a48dc5fd0bf605440a98caf1e223252433c185037d04962fe85fb0bf225641a3834f1e26246c052822f04a609241278cf51a32341402c818500e231fc045825d0d3e18fc34981f91e3232bc096812510cd3c662fe85fb02713c4606b813c98ff0d3c2fd85f90c8a332c7478d4b1e2e1a9405780b318c6311c788807e8d4b097404c869f0e82196a322c5fd0bf617e405a825d0d3e1a9431f86450cb61a0404c8f171a96139c276817118fe04e4657491b92b2246a63fc13f028231fc631804900fd3c5e1fd8d409e2b17f42fc80a106993c4e2fe85f9013a0d32788c5a90b32011402385209e1f25c465749599e1a25624b8c5fd0bf604f24accf0f19ea16ac2d485a1192a353429e845f12b211446a0495992b214b46a046498c9225c2787c2c71a4d19263248f0d8592349a4b8cc950b56168422f8d4108a2255a324c5f90bfa19241a3491b8bfa17e41a64649922217e44b8831f0b9a18642fe891b050a1d3432486b71a4e0d6c15f811719953c2e2fe85f904ae0d22784c5ff0bf20cdc13c858d080a161a35dc62d0af21892325c64b0d753b7e76f86bc9e0f16ec2fa4f0585f2164c24a4f0382560522780c5c10c353bfe14f8efd8e6a1aae3a286aa9df716f414382ae9df318cc77bc5db1da93bd62ed85b70c6e0b942fa4ef38b6e18cc2f94ef18b6e18cc2f84eef8b260a7a776c18d005d193632686ce9dd7107c24a4ee98b9a186a773c16f06a93b961aa82bf1dc71b3c359c7490d651ab635683550c921b4a770c7471dbf1d243544edd85020a7a76dc0ff057d3b6631b85b705da17d2397c72f0b291bbe39c86ee8de71bcc3a486769daf1d243794ed58b6e17c2769c6490d6e0afa768c5fd06120c2c14982069d9f19ec766c7390d5909ae13e826b014d3b2e014802b0a193b260c98251040d081612782049d8f0934103451d8b721472762c5cd064a0af2761c01d00560e82110c18904420812760c33506110a9615280d301e13afe2de82e9062e0ab275ec0cf01e117de31a85f69d77001c000823303823ae612f8eb78d0e3ad63a0869e861b17f418a830c9d6717f41864eb186321842757c09f02ed3ab602e80bd00d53aae37187230cd53aa61898289055906360c5818d0b693a9e20580a69d4b168c751c5af08b93a8631b85f69d3f13042784e9d891a17e47478e9482f7026c0bd492992520c545444e9b8b6e17da74cc5b70baa17d274bc5f90bfa2b4a230c4610b4a116a27cc4f909ee184274acc3f09223102749c5bd035e148a748c37b036d3a3e27a840309cd0f8e02e80c1079a01aa0dbc40107c506960db81a5005d3a3612882088e1b1d143864e8b8e921d1a214c0df026d109e2138429005d3a26142832105ed3a1e0c7824d03a1) (q (ReplayFast.packedGroup 6 0x19ae7ce85f90bfa0d22326c26f0c9a328c33585f912ee0c8c13c89268c9b19ac2d685a10bf23c7435081d905b619344ce826d144b25dc1958912933b17e44ce832106562c8a4cec5f914e60c8c512464d8b52166435081df0a3e3c742d685a103b20b6c66a8d31133a19342898a688c9b19ac12c82850c9a0be24cec27904de249a326c3530c9a1af2350cf1d0cd616b42d085f905aa1a841368977133a244a350c5ad0b420b5433585f90d422894591899d8656346a350c5ad0b420b5433585f91a360c8c1908a728cd717f4137891c827717e42fe86a102763e74335413b8d4204ec74b85990b5a16a42fe8f19194632840ef8c990a3e2b1c0cc899d1d7e0b7c5438fa5864a2842350cf190d411f3677e829c8d43328464f8fa7194617f41078fa5013a1a8464c8211042e3274626820b003e020a350c13b1f4e327c2fe820f03aa078c61180b31f3e326c6518c9f046a17f43e887cd1d2e1a8464e4fa5846a17f409d87d10f9a3a5c1078209193a08447d28c99184607540598c9b0d4306140ff86970d2a1cc43a1868b0d423ebe433832504c53e9e1078f1f1f3a3c6464e8ca10efa3e147d28c9719020454611413b9e3204ea7d0c5f90cd709e41a4413b82763282133c5cb0986186a09dc13b1f3a3dea09dc66b02763e9c35e87490d9e099c6848fa103be33541a98fb29f4304ec68d42678cd604ec651820f04ce33ec7d386bd0e921aa41088fa11f570a0c14e466b9e3219aa7d4cd2d07f234ca133c5fd04cd3e7e0c4820a83e717e42fe81f28cd70adc09d85f90bfa328c0f9cf9d069904ee10785f90bfa07cc09d82b70656215c78c8c9d041600a40c78c9b057204146404267841600a44b8413b83e60c7c7d386bd0e921aa410786030b5a16842ff85fd02763ea41918f9f0cd63c7416a8a2506d2099c1048cf89f5307cc18f8fa91e3a19aa7cfc5990b523e7c17182df13560a740cb851f1f5d3e7e2cc85a9144a3e7c14e81971f5504ee0f9831f0b5a168409d4fa78b5a16847d3831f03e60bf4142813b850619ac78e8fa906463ec409d81d51f3e0b6c512413b9e3a180c2cc85fb0b5a16842fe82d5131204ec1574fb18b5a16847d88f9f1d7e0b544c44fb18c0616642d689ab144a0b7c156466b841e17f464e820b0412007c0c4809d048a326464f8217010631320f9c1f31e323ec433583231f6a32847d281d503be308c64d8c9f00aa02cc31fc8670c7e1a1a7dacc9919423ece2cc85a90a3e3ebc5128a6903323e7a7d7c2e305be26ac0cc8b188cd716642d485f914e619ac64c8fb305be3eba7d9c6030b3216b42d485f9055a3eba335cca10bf2083c0ef82e3193e2c8c1098351189a19ac64b4fb19e320c7c10786030bf217fc195832116463ec465081df193e0db41098c4d0cd702e43354fb18b3216b42d485f919323afc7d7c9fd0332147c6084fad84f20da27d5c1990a3e29a27d4c5990b5a16a42d085f914e60b5416d81d50a3e159c6084fa785f20a141418fa09f4b07940f18c9f042232627d0cfa11f473c64651413b81a204ea7d0c5f90bfa3e7478c834919423e7e17182e913113e7612b82491d6d3e6e7bd83709f330a1419582f88e8f1d243a38f009f2f32742ad8ca89d2b3a546114f958bf617e47474f899f12096475b8f9384ae10147c8c5a90b4217e47c7c5410b0d3e3620280a69e973d2c66f8cfd038614b46814f8b8816139a7c4c2591e133adc12b85f90bfa3c2c1a681cd1e113e1e1fd8cea9f0b17e42fe82c906993dfe05b8f289eeb017c7ba4f7b8bf217f47bd4f75859204127b7c2831efd320e7ba8c8102a2320a3c3c0990f0e1a52667cccf1ede3152792c24f0bfa0824106820f02fe3c927c1c7310d15333e10b8213199d194639886509e67015c04c8f3302013e0632d863f8c7e1a7c1314f7f853a3b7c17c4f7d8e921af269fc52b0a6234fa7bdc34905c60d327bcc0b5016630927bbc29d1ee33bf42f746599ee219627bac15302b2325a7b9c6951ee33cdc12f4f6f84223142756c0431d593db677f85ee9ed717f42fc85ad0b421df416b834c9ed333bc2988d389ecf0adc4334f65993614c46534f63817619aa7b0c07100b206147a28f5f83f61a247aec7430d293cc6798868a9eb701647a2407f817601fa7acc65b0e82195a7abc4011e853c9e1fc83fd1a71191e343868f0c7e191c32786e51e4d3d5632f80988c87026432d865f0c7e190c32786e11e4f3c9c0324f538e621b827a8c22304113d3e34787030dc93d36797825e9e97016402d8cea9e9307047a3c17f04193d160c281c09e8717ec1f34f4186b605d279fc37908aa0ed279ec02904193cee2958d169e73026432d863f0d3e097a79bc7430d413cd620080a68cd31cc43344f338cd23cc6398865e9e5f191c3534f2b82b205746484f2780120eba78ac06f00e23272787c7230ce93ade2ff858c84e317f475b41258c0617f40928f0f04e2094c78a82251d6f063c106491b8bfa17e41ac82c7068d09c67878cdd19ea060402c8125041e180c2fe85f904e2022c049891b19961dfc68c8225049e0d341a48d27856e0d3c75b4271824a09c468c82490bfa17e4136834884e33c3c66e8cf50302049410786030bfa0964112824f041a00a44b88caf00de09c479280b519961df469342718bfa093c106802504e20fcc0534f25846601642fe85f90132) (ReplayFast.packedGroup 6 0x17e42fe8eb51a8a14a45674f8580c612446a38fc919fe08f42fc85fd0cbe1cc434590131a5a0d3415b8f8519de403e8078eb6a027198c38187251a8e08f478b86151a72351c2bb85291a8940466a385a90b4217e42fe90109f93018c2488d471e2e05740378fc9016602ac688821f18b93e767ce8d2ca02315147b48acea01f0b3c3bf8fe3022a330a803c23d0bf217f467790071a5a0d3415b8f84a00f33bc0c2823d00de0bcc80381f89f9301542fe8c19041a33bc0bf82411ed23c827c2c05510cd3cae7e48d4680c7018c353c4091e85018e353806f00aa350c031822f0496095412b82511a2633c46978d01016606140ad8d3d07ea3c842968d4880c710143538d4300de018c2fc85fd0b16344c7fa8d491a02403c0ad8f2b1a5e3e141a682cf03d9403e11885f90b0e149469e900d81660fd47ec500b86b23482353c6a7014a12440ae806f0bf60f9c8054d3787860ef469b500b84aa092c1178d1119de351469c80b307f614b47ec50078ac607fa353c49102ba01bc02a85f90bfa401c202858b1fea3d0c6968cff1a220d240598231069e098c35387030cc602641fd8d38a0131dfc6885007892210147a19005880a162c7fa9003014e01847c84ff58bfa08340128ff4a007344467f831f0c0617fc2fe80c50176330c1b6900198ba08a47eac2131fa93fd630185fd0412083405381891fe93ffe1d68ffd8896041a7fdc027014d3fe61f38d2c9fef10142d485a10bf217f412b834d0b0e0b3c2a04ff5817608b27f9c5fd04a2083401685fb08120faa7f8c5870a4a3c827f3c2351fcd3fbe20285a90b4217e460c82511f1d3fb62c58d0e9fd7352c22a8c949fd334042488f5719fd3f9e2c58cf68ccb199404c4fe585e607f62ad83dd03f93f8e6488491191d3ef67de8cfb047a34ca197c615065d3f8604c865b0e82193c0324fdf878607646924fdd82763e5c6574fdb8ab60f82476c5fb0bf2185424888ec9f7b08ec7de491b923634820fec1fd0ad20f7a1eec23b05e6005400b813107ba07fa7ecc3c30c8701543214f279e4e35041fa8d469faf196c04c4fd586a20bcc48b4fd39f8208d467d4fd181323ce432d87410d3e3ee467d821119a93f3e1fd8ca69f0302641a88f809f9b3f34120824319c93f3667a823f1a653f2e2fd85f919f633fc30a849117e53f262fc85fd0c2a0bcc2aa8ad29e433c840e04fc78ad63ada396c7450e5a16527dbc26f04112c2e2fd85f90bfa3edc1908325157928762fd85f90bfa2874585832b14fd0cb6179832c9f8b14942c34fc39a0a3d8466e4fc1847608c46844fbf8ab6350a7dec2431a093eee60c8cfd1a1e3304695823b01663ee61a882629e2f0ffc78b4f319e62070a7dbc5fb0bf217f452f832314113ed61fd8c8c9f67342415c8c869f63198c0fc869b8e061a6a7b0c1891ec11b6e39886da9f4f091466f46e78d9a1b9a10fc5fd043e08227accf5901313e9632e80989ef733dc1798d089ec317f410e820a9ebf0bcc0fc4f0984920d2275fc07103f1215e42b80989d6b15ec74bc5a90b4214ea632c245041930662fe892696471d2c35fc7450d7d28963918698933b1dfc64f49778e6e1b4a493c18f049a083242bc7230cc11f3e2e085ee8f7b1d2c37ac7450de91cde39c87368ddb198c04c46bd9e3a3282349c7450dd91936087829e84e30a0c14f413b9e3204ea0f9c2510b1904ee0f985fd19461af409d834f133a3e9474b413b827607cc65186bd0f9e193464f82350c0617fc3de836904e2327478a8c19044a326c0f18185184607ec05986931d6a0972138c5ff0c0619340f98ca30d7a1ef41b6836905d209c405086010b3217e42d5824d04a2326c657885713fa29cc15c8c81020a033c4938c6490af17ec2fc89768f7b17f442b46bd84e2193464f81f3194608d409d85ad0b420adc0e48c9b05a6016417182df0f7a07c41288caf0d7a325c0aa8351016a1f9435283fd194d1af665785fb0bf2289435e89771645289665785fb0bf23a5c4bbc6151d1e32aa35ec6010b3217e42d5832313fa0a0c17e86bd0e921aa414f80e3124f03a42218bcc8f7b016464e8f15030a3d7c433427183e6193409d82710f7a326a138cca30c0617e42ff85fd04e23064512891d12ee0c8c49382e306d128963018a249833328c30187cf144b08940ea8ca090af267454347cf8bf217f4512891c8f7b19340f986030bfe06ec75f834f06d20db417182ed0c9a327c0f98ca3046a04ec2fd85f90f9e1ef45398f090d0e1d0434f825d0152029c2028e8f195e185465547cf8f9e193464f81f3194608d409d86030bf217f419582b912ee215c60c8c81020a00a41068c9d044a3d840d58cad0a8e30423e7c64d193e07cc65182350276180c2fe891d0f9e284456882b919020414014820d193a08947b081ab195a151c5634ebf9936193464f81f3194608d409d86030bfa3afc64b8f7b1d2e24743e88a87064a3c2434587310d2e07f464e820d031208b405c81749ef73afc64b81f31936193464f8ca302763dec05481749ef7267415b82351d723c2602c85fd10ce06fc7a38c9c9d7f07cc64d80590c9a327c6518235027617e42fe815506a202d454387e516460974352832b0d460fcc398868b03863e442b88cae83e719340f98f89193d07ce7ce85ad0b423c740f98f7b1e120b5a350c3591941193613c813b0c9a))) (q (ReplayFast.packedGroup 6 0xf740938d2c8caf048c2fc85fd02a2320c65d82cf06990f761bc844b00aa197c39886e11fbe0eb2096cc190bf617e427585a10bfa16ac67d8127869a0b3c22f407b99ba04a4031806f00aa0f743e983fd1f92082c37087310cbe02640a8807b1f2a330c65d82491d6901ee0948cdd07ba1f4c1fe806f1f920154031820b0dc21cc432f8099024e04b40a886dd0e82195c2fe83d119963514019807b07b22272105c3fd0bf617e4275844b00aa082c1b983791fca3da41e083b29fcb17ec1f54fc98bf217f41178fcd1f870d241ac80c70d1b1a34053420b87fa082a094c0630bf617e409480b11f863a3c6604fc380c604a405880ab01663d246a282f3015233747dd8f5719953eee0308247014d332e2fd85a90b4217e42fe83dd0a8a3a3c6618ccb1966156c78b4f498bf617e47478cb69a8b17ec2fc8e8f196a087c6274c639a0a087c63143dd8b5216842fc83dc83fb158c0fc412980c6336403181fd07ae34e409481fd05e60f4e2fe83d307b62a921ebc5fb0bf20fd47478121198507f6094823b02b601bc02a80990cba1d0c33886950dd20f5c6a281fd1a7135161eb8129047601bc0ad80550132196c3a0869f063e018c6a08f491a8a34e27a4cf491f2a3eea7a4c2591fd935162fd80630bf204a411d806f02b6015404c865f0e621a2c32e87430d2a0bcc18f86030bfe17f4675818503fe0f646a08d451d1e0db45548a79064a219a6a2c24b1a8a350402a85f91fe135162058d4087af04a411d806f02b6015404c865f0e621b8432e874305e6018c2fd85f907ae3374275844b07820eb434a806f002e15540ff4cdd8806018a66bc00900c907f6179823b02b601bc0fe43d799ae0f5c6a382552009335e094823b00de056c02a80990cbe1cc434583d719de3d142968d4487bb092c7c743d7825208ec037815b00aa026432f87310dc219743a186950ce2018c1ee83d68253018c2fd8cd7025133662fd8cd7880e0f9a094c0631e923c9c66e824302b6018c03780550132197c39886e10252306467f8cfd06f20f5e201820b80aa17ec2fc8cd882533374121815b00c63f0c09483d702b601bc675824300aa026466b80a10cbe1cc4345865b0e821a7c12180550bfa343c7e4820f041600a40bf81bf056e0ae40828c8c9f93090c12f4cd78bfa0824107865b0e821a7c121825f1a1d0f5e121806f02b6015404c865f0e621a2c37085fd07ae33bc7b481c1038605fc00b82b7057208341da8c8f0142112c08543d780de015404c865f0e621b842fd85f906f20f5c66b80a519b313ac2258fc899af196c3a0864f00aa17f41068189199a00dc1e0806487af0de402a80990cbe1cc437085fb0bf217f429883b5089613ac052820d02fe3c82094c06f00aa02642fe82451ec2087c104820d041e05fc09483d71a71314606380a687af19743a186410cb61d0432b806f00aa335c62d803707ad04a60378055013219743a186410cb61d0432b8c51006e2b346778c5306f204a2566c0551599314632e87430c82196c3a0865700de015466c8c5106f200cc094c12900f13f0e121806f02b6015404c865f0e621b8467f8cdf19fa01542fd85f906f214c41da844b1ea3100c2754cdd80c63d246a38f271a0a306418f8fcd02b601bc02a80990cb6197c3a087310c9e1b846a08379078201542fd85f90bfa0eb4032844b006600dc2758c6319ba02947a84c958cbe1cc43458d05183233d418f8fcd00aa17f47e18245030208340df802500520adc15c810519293d260ad806f00aa3d2460c8cfd200e3f9437087310cbe3f9c04c4f498b163fec7a490079f3a3fbc67e4f9d87ea3e727fdc235047e338a7a4c40b02b601bc02a85f90132197c39886e10d163f9467e8f491f8b09447e24ff584a23fd27a4c0550bfa33ac67e82511e913f962fd85f9081613ac22580551f3a0de47e4c3c107593e767f78cfe9f0b0ae479940639eae018a48dcd4b123608f41fe806f00aa0614566c5311e41198e20083e68aef091c75a406380c615dc6a585a90b4217f46a18663016202cc0558cc51a26317c3bf8d2f043e34042ad82f31a7a14ec6a4852915993cae6788d4b0b5216842fe8d3d0a8a3c5e2988acc843f091410f46638aee350c3318f171a5d246e678891b1d6d3c5e03185771d6e17e42fe824920160d22331c0630aee352c1fc806f00aa056c12180990cba1d0c33886950dd2198c60c8fe51a01198e03185771a960fe4037815b00aa090c04c865d0e861a5467886631a02156c179818503fd198e2bb80631a960fe4037815b00aa090c04c86631a26090c2fe8f39041e082c0c4821919b5198e32e87430c82196c3a086570aee01bc02a85fd048a087c104820d18be083c0bf803307af198c03c83d7025304a400c45779eae15da75ac5fb0802031c7fd83ea9a6714b46a647d3824a34ca331c03300f915de24887d31f3a12442bb8cff00c63caa2bbc0631e2e01bc0ae87d3045e015424882451a2202cc60c8d47049e34b430a8f690132198c38187250aed1f4e03184911a8e3c5c0ae806f00aa17e42fe8fc919fe08f475a87d31a5a0d347c280990cba197c3a187310d2a1a2c80790069f0b02c4059900919851f4e67f85f90bfa0bcc30a87d3014e031c8014eb580c612446a38fc919fe08f478b815d00de01547c28099016202cc6618d110efe34b417986151a72) (q (ReplayFast.packedGroup 6 0x16b42d085ff05a60b8c629c17509f50f5e00283fb07ea314c66c83d698a73d5c6a14bd184262462585c12517a2343a50ecb0b14392f46002812507ea0fec6888cd91a25246e002891b04152f3e1a88a1c92370014092865b19fa0fec7ce8cd91a01196e1f98ff4802b3fd467b4005824a3adc00285f90bfa095c1a684050b0e073400a463f84ae0d3415b8349069e15de02a863e802b3e4c002c577123601bc02a8015024a001460c8fd3013219743a186950ce217e412a865b179e10142c385251a563f646984bcf84aa0184031806f0bf20bcc098801303f2084c20286a70b0e029c8028525017631848068c5a8cb7095460c85f9080a161c2928cfd1fb2340a002c0050aef049475b4005923604942bb80051f8234ac0378055013219743a186950ce2005403185fb0bf217f41798abd0262004c0fc820f042608445e780550132197c398868b0cb61d0434f8fae800b101409280051fea33ea002c91b080a005409282351fea00141e58d029237056c0a881271f4d15de2bb81251f820054031806f00aa026432e87430ce21a5448d8ce505e604c400981f9041e084c1088bcf98a63d8c666491b8cbe1cc4345865b0e821a7c02a88671e8a0adc2968263161634c22bbc015080a3fbc2bb8cfb02b60f040024015824a3adc00a812504ae10142fc85870bfa0d342d485a10a820b1c6834015824a3adc0928d0f024a34240ad8fef19ee0f0400a46e985e60ae450446578c2a14c45f9401580de01540928fc10132197c39886e10cba1d0c33881f100c617ec2fe8f7b0f8e04c40648015019a0eb47fe8c86800b01bc02a80990cbe1cc4345865d0e8619c432d87410d3e193c0318cdf19f601940028007026206fc1908262825334240fe8d18824b04a40308247024a0fcc62841258252091c092815b0cae1dfc7ca8fa6824b04a412385f90bfa0494374877f069a0b3c7e146e9824a04a41238c1900c2018c628856f880633f40968d2b1a7a07f62fd85f90bfa0bcc30a8abc825b10146a041258252091c60c806300de17ec2fc85fd03fa0c7c1a682b7059e2f3c2c581250dd203342b7891b09d604b4225823d1e652f3e0fe81290bf2091c2fe834d059e0adc60c8063080a0494374856f0806246a2b7c5a10b5612ec231856e8dd307f409485f9048e17f41a682cf1832018c0378055190a3ad411e8c8f01323edc7c8865c8adf01bc2fd85f9019a11545e78bd10ade3cca0fec129048e07f40308c5083fb04a460c806f00aa07f42028fbd013219743a186e9080a04a460c84031f8d07f609482471832018c0378055080a3ef404c865d0e861ba40fe8cfb0fa63ad47db8d2c83fb01bc02a80990cba1d0c34a867100c617ec2fe8c9505e62ae4098801303f9325609482471832018c2fd85f9192a185475a8bf70aa633fa7e3c06300de352c6808f571f6e350a7e1cc8d022a33027dbc3791fb5246e48d8d009f4f056c0ae8d2e825304a47d0c5fd04923e827a3c5f9049217f41a483590efe32e2798cf310131258611c88668253018c09480c71e8e0fcc4b04f478252031c0318f471a5e100c4b04f478252031c031815d1e8e25862c58d2b0fa633942fd85a90b4217f4298854510622fc455b80a7048a33ec13281f512c13d1e0948ce500de015420084051a5a34ac7e687d306f214c404c865f0e621b841d783c31a6104a6094858b041717ec1f983e71e4d04a67a3840302b601bc02a858b1f9a026432f87310dc204a410585fb0bf23a3c0908cc0825317ec2fc84eb089601546a083c102513d1e03185fb0bf217f47a3858b1f6e33c467a8615018e2af441a80a705e63e9a7dbc15b00de01547a3858b1f9a3edc04c4f8f818e3e3a476c14111d93ede7e680630bf616a42d085f90bfa151466b8fb70a6220c455b8bf305e6320e30a8c831a013ede32e87430d2a018c03785fb0bfa3254179818503fa2ae27a3c4051f9a22740ad806f00aa026433087230e02018c2d485a10a8a3d1c6788cf5089a31627a3c15b00de015404c865f0e621a2c05280630bf617e42fe8fb70a622adc5f982f3065618546808f4703893ede0ad806f00aa026403185fb0bfa352c64a840120260bcc2ac8ab89f371b7c7c8c7430dd13e3e12280a699bb030c0534cd78bf617e42fe8d3d1a82185455e883505e633f4641c2451905332e02a80990cb61d043278065000e3c82641c5fd041209d613a80a698b31854267489d814a018c2fd85f90bfa34f46a08615157a0bcc7db8cfc8dbb337c10f8c5282530eb41d9837306f23f947b48d4680f7316410f8cfa80c717e42fe8063025201ec05480b10166049c7a4824906920d64201868c80f71b747e3807b0bf233742fe82491f851b7603181290fa6162c03d83dd8fa617e412b85fd069217ec30185ff1d1e3e6a03dc1291a56337403d83dd1d6e17ec03185f909d604a403785a10b5609542c3812d0a4a3e54353865708be3fdc6848fc11a62403469643dd80f60f7475b41278bf617e409343dd99ba15dc1ee83f50bf604a47c882571ff115de2d485a10bf208bc7c743dd8782018c2fd85f919ba13ac225806f00aa0f7404c865b0cbe1d04398864f0dc2335c1d643dd8252018c2fd85f902a23e4412b81279d1e32ea03dc5fb00c617e466e84eb025201bc02a85a10bfa16ac03d8577048e3e542c587d31e4e04b411e86570132) (ReplayFast.packedGroup 6 0x614179855903fd04b60028c2f03ca33e2092cc2303ca3282049c1f9002606140988cef092233c2002cf19024a06dc78c82c71e3204b409d808b0126049400280550bf217f464d8c9f07ba3c7c127820d041e0d241a6817f1a4d0f76002813b0116024c09285f90bfa1a3431f8c9c82773c6409281b71e3204ec163c12d000a326c64f82330be63ada09dcf19024a04ec0dbc5f90bfa094c1a682c7000a328209dc13b1e3202cc0588125000a267464b413b82763c642fe81250bf208bc1a48005193608cc3508c9e82773c640968125063e001464f8ca9193604ec1fb83f907ba32aa09dc005195201cc09280550bf217f404c8f250cbe1a3464e873104ae1a2c7b3834c825b049400285ad0b4217e42fe824906920d341ac86bd05ad04960028fa3024a00142fd85f9027615dc0308c19025a1a9c0db8155002a101c27388531e3a13d464b41b78bf600142fe8687036e329a343c6871e32001402a85fb0bf2327c6408f15195e02cc1fe80990cbe1cc437084011fca0dcc1bd8ca5077a0eb4225845509d632aa343c00500aa3c7464f8f15195e02cc1fe80990cbe1cc437084011fca00ac1b9837b194a0ef47ff45778bf604ec00280550bf21a1c0458095002a101c2758fe510a6112c1b9837b1e3a32946538d37007215dc03246878bf600142fe8687194e3c7409e80d112351a1e092813b0bf617f434381b7827a00ac0db46879ff617cc0028055195e327c64d8f6507fa02cc2008fe506f632941de8ccb0c8e003c0e045f3800a01542048ff31fca00ac1bd8971194a327c6538c9b193a00e41de80b300ca193c3a086870be63d1209dc68f0276265c60c8f190d19265e09d81251f9a3c6479380050bf617e46578ca91936265c0aa80151d1e325a4cbc53100e6001464f80b31fb232b209dc405024a3c6409d491b991a044463a413b800a32a40028ff5193a156409d4853800a17ec2d085f90b560054418c45f09d504b67e08fd319ed0496002813b0bf617f42c5812d19461f4c09e802b024a156c0db8d2c824b04b4092824519f504b62c5812d1832091c78c8830825b04b4347cf19000a329a096c58b1f9a04b400280550bf617e42fe885309d6112c48d83eb005a00ac1b98971195e326c7b283fd076a1b94381868f18ca001402a8f451939246e09685fb0bf2214c275844b0b163f342d085ab12363c7422f491b9e4e001402a8caf193632a4346853106f23d841da8c990dca0604381868f0381214e7ab858b025a3c642d085a90a8a00142fc8caf193632ac34680c70c2a14c41228853014d1a360028fdc825b04b405280a30b1630644188f1d0bf617f409e80291d2e1a3244ec0711e6520c6002813b195e3ad47cb412d800a100c052813b0bf617f4418812d194e04f4014820d19fa156c75a8d389063029475a8005002a162c7e68f1907e60294002813b0bfa32bc64d8ca91f2e01cc10f820d189a05fc0558acc8f8f34142988cde8efb185415c8a6e8d1b16b42d081d103b20b522f9c52d195915de1d6812992b2193a092c0050bf617f46518cfb00c73cf409e401582be058c6488f1d1955001600280a9016202cc00a8063196e3adc12b84050efa1a32031c015000a02c47a34015800a02cc0588063002a04942bb8f490252344a2bbc12500c600542fd85a90b4215dc1238eb50be61f4c6968d2b0ab634c429d852917e117ce03180050aee091c75a8125015217ec2fe82f315723eec20185f303fa3efa2f9c063002a15dc2fe85fb0b3216a42d085ff03a6076428f8d4d0a7617cc55a8ab70a8e2aea2bbc12500c600542bb87d31eae34b42ad86dd99ca1f4c2fd85a90b421514695853117e115de2fe85fb00c6049417980150bf22af455c85a90b42151455b856d19ea34cc6a043d79a6633d2092c063000a02cc00a80b10bf617e40928f491a12346467b8d131832185467183d71e762fca1ebc0050166049400a8cf7183216a42d0853c824b018c00280ab002a02c42d485a118c6351403d812500c230641238d011d6a31442b78d030a7614a47e54125800a02ac36e80b11a8a00546318063024a0f5c66b44c584d2029a1ebc5fb0b5216842fc85310a8a20c46418bf2824b018c00a85fb0b5216842fc8545113a14c45f981250c2a0f0c6a441258bf6103c5a64015800a02cc05480630bf617f4202858b002a342417987c7014e0954671812514123ecc08280cf023e31b2105cf130dbd0496202858b000a02cc00a8d0905e617f403185fb01521f1c0538255016232dc2d685a105a60b8c0ba4005824a3adc105800507e604942fc85fd0ad6095c1a4834d0b0e0d3c15b83d70d4e073418f809707ba13142bb8f8719e1131668883f71a250f5e2b5831f0cb61a9c67f83f707ba34021eac35114fd082e002820b123600141eb82550d4e0f5469583f51a590f5635380630bf617f4179900515720f5454f43d787ae34ac1eb8b0b1236049403186030bf617e42ff85fd05e61314747836d14fe0d4466044c5898a17f42fd806312360bcc3e38b0b19e2265c50482b919220414067811f18f1265e17985fd00c617ec2d685a105a60b8c53f8351198a03140ba44c5800a0fcc7a1891b05e617f403185fb0bf22af400284c515660fdc7c384bb0f8e07c409286030bfe400c62d8a09143a0ae41b482e91f6a22644cb810501ca033c63b4c5b8c02)))) (q (q (ReplayFast.packedGroup 6 0x180c12885fd041208340c4822d004a083c32d8ffb02b601bc04c8093000a30b46128f7900b20d443524099800a30cc049c0b71f1901ee00c8ffb02b601bc002860300f630fc6778cff00b2061417980930132087c11281e31a3d02fe05e805d00d6104c0be409999fe344430185fb0bf217f41148c5d042602bc48c81f9123e1a543a1865d013213247478d42812733fc1798005187e017468886030bf617e42ff836d19860d4404180b70082024c20584e7082601aa049c5fb0bfa29fc2fc8a8b0c0217fc6a184c109f62a02041ccff1a22180c2fe900080f7006430185fb0bf201ec74780c502e207f40ca80830082024c1eb8124812707f417980c50bf617e47478ffb02b601bc30185fd092233c402c80930e86197434486c907a6026405f812d04b6348432f8866825b0bcc1c240bf80ba17ec2fc8e8f1ff6056c2d085ab069e0cb415b8953036d024e03786710d2a02fc0494083818a17ec2fc8e8f00323fec0378005185a04b474a8059030a04ec3a186890d92020c7b38a1c8107017c179815b00de0d3c19682b7020a007406481310cea1c8c34c81f9041e020a0cac2f300323fec0ad806f0c0617ec2fe8229058e065410980af12321dcc48e849107b633c404c81851f610b1e00285fb0bfa3a545e88c1c83fb0bcc06285fb0bf23a3c00286030bfa30cc6898491024a078c1128cd1123208547948c5682e303142fd85f91d1e3fec0ad80050c0630bc67b8cdf1a0201641fb8491024a05c402083d682e317ec2fc8e8f1a0203140378c55015e026433087230e0205dc27684cd089a33f203dc0190c0617ec2ff85fd06da01ec66f8ce31966043617985f280f717fc301801906da10147fd806f0bf617e42fe8059058e139c27584ed03fa02ec0b882f3030a0f7431f807b0c82195c086838504b632e40fc86970e621a2c0df865f864a247c0f182248caf0fd4660463f800a17ec2fe8c250be70d4454385f314fd0f7600c82c71ff617fc301836d080a17ec2fc84e709da07f405d80051866010468383d783c6089404143858bfa18fa086c18505e601640ad806f021905c62fd84050bf2139c27684eb0bfe180c1b68ffb000a17f46178cf7196a0d4405a807b02e218fa03dc04100ba16b42d485a10b56049450e82db02060f8c1c281e300f505c60ad806f025605c434087230cc2401c04c41fd80b2056c03786030bfa08a41eb82f3030a07f41ee8657189e084c057891d03f20f6c3c3465785e60f74320c5fd06a218fe54385f387b229e20fec2f3000a17f46198cb718ae050442f821503fa33421ebc15b00de17ec67b8c55196a0504057835102e222c4454868107b6215a1eac66101310b1e02c85ff0c0600641b68ffb02b601bc2fe82c707aa0f5c179863f0be612446628351016a2a1c1ed80990cba1d0c33886950126084466d81e31a4117ce02085ff0c060db42cc85fb0b5217f40928a7f06a20f8c0f18521197e32c42f98cc88c7f01042cc85fb0b5217f46898491024a0f8c0f18d0b0a42334468b85f38a2a2ad21ebc5ff0c060db47fd815b00de33dc65a8d011fd202d45e783f701320adc32f87310d163d2a1eac6030bfa08a41ea82f307ae0f742488cc51faa317a1eec5fb0bfa29fc48c83510426313a1ebc5fb0bfa32dc62b8d130282124444c43d58bf633dc62a8cb51a0205041a8849111510b1e00285fb0bfa30bc6198c251d2a0bcc1ea421f817a3ca20fec1e31a0d04360868098832b180c11485fb0bfa315c62f84911232333c0f181258c0616b42d085ff05a60da450e410d8cba1d0c34a81f9017f083c794407b832a00ba01dc005188e3a546208c2503fa30bc10f88ed1839006600c80050249006605f81f1058e01ec7b08cd50076339402c858b1f521f4c696806f1f9a17f4122820d02fe34ac1bc8531021a32240668159003219043a1865d0dbe026479f80ad024e34ba086c005186e02fc2fe8245041a00942bb810c858f17f405f8245041a00942bb85ad0b420f7416d858b0b5215142fc82c719de323c6a38f690efa350a163c5fd017e0914104858b0b420f742d682db07ae06dc16343d78b4216a42a285fb07ae33d46758cf119e612442948a5887af16ac2d084630bf60f5c52c8a4b1a7e3fac6a043d78922352c69f83d687bb17f405f8245041a00941ee8577818e3cb21eec58b0bfa02fc122820d021a16842d48545000a17ec2fc8c2d188e30f474a865718810b1e1368a1c821b00a401285ad0b4216ac0f282d308b2043203ecf5900f906de2488fe3057233c205fc005017e06dc61b40bf8b42162c2d4854507ba3f742d680bf05b617f417982c719de323c6a38f690572283a163c3dd0b163f7405f82c7080617ec2d085f90b5620c22b7c883064a22521eec58b0b5a168405f82db19f633fc66f8c85057234142d485a119fa15143e383d78aa629b20dbc1e51a3504b62d685a105b600142fd85fd185a308461b8e950dd102fe096858b1fba0f5c0db80bf00be1312163c2f30bf217f4163855b15a6185479542c78b4216a42a28d411a96124416343d7825a162c20183d71a5a350c6a382f30c2a40421ebc3d71a5e352c179855b1e550f5e2d085a90a8a12442b782c70dba156c3e942c78bf617f417981fd07ae2ada0dbc0050b5216842fe8c2d186e30fc62382f30ab6151478b8c3c82771a540028c2d186e) (q (ReplayFast.packedGroup 6 0x2f3e260849692f318ec4bc4b0b849e0d22569c63b0c212b362838505005d2ade21284a8956b16e4308427584ca09d2559c3150c212a2e2c080a6950f25dc1aa484f81d60532405c84f0ac2202a53fcf7d0ced29b614182fc94b30944512c189040d28761368368933b01bc036899782da052a4b0c40312a71064053491d883e126248dc24f060a0d3248cc0590dca3d4c3248f55001e024a476c0b9014d22c6026808091530ebc094c12900c922660628f2c87df015c22a86a11d56040203ec03901660f24032403d87de00f403e489580820202433c0d7026910a6251842890bf10ac25984d10951215e068813490a704d409c80df095120c61ae817c8fa714342da47c7818605d200cc07104760bcc00c47878db20e823bec42308811dce26d862f0e9315fc29147458b460f723a1c28705591d0627a817c86bf0d7c30847398bbe18bc26c85208e63013c06782a901e11cbe1ac83448e57017c0534729814a106a393c6310b151c9612485768e47033c084471d80be07e20e1c2b703851c5e12b8ea68e2b02ec0404713846614ac75c80928e1f1154080470b805206e237dc6fb06891c2615b8f328e0b0bc41a247038c4213aa380c18d03711bee12b85228de3177c29142af8052036415781b88dd3095c05346539e9a194a370c0c502ed1b7634383548db30dfc1be85b48daf18ac74c46cd8d661aa2365c2310422060c7b981fa8cb318cc74d42d9818a106a03cc0af0cb201e2168c2d10b4e0b62364c1c31e9e0eba03ec06d00f91b1e02c8f208d7b016479846bb80e64032323c05b0c8d1ade0388f5e8d6308d47dc46a780e63eda352c3ff18b11a861fb8f3e8d33001474a46978bfa3b02032c05500c906fe02c81be83f701c40fd412f80de04ba098c06f02610ec602d83b0875f016c1d7407980da01e21efc07307bd0eb602d83ac876b016c1da43b380b60eca0e2c0590389070e02c81c28203015c08041ff80e207fa1f0c07307c106de2db81b68d2b1ce4397468f8e721ada33cc7450cf11a3639887128d0b1cc4342468b8e823f5a343c6d90dad1a0e36c86c68d031b64358467f8db219fa33ec70b0e1119d638586fa8ce31c2c37846618e1619f232fc7290e391976394870e8b2b1d242ca465b8d9a1c9a32bc6cd0e2d191636687048c831c0c392463f8e061c52314c7230e01189e3a186828b2b1cac2ca462580b22582311c5d71da917de2ec8f068beb17e435d45f38b6e17da152c04f054917c62db8ea08a3f16e428f42b18b7a0ac2159c5bd0565074603081d08b3317e4314458b8bf21892184c5fd0611148e2fc86228a4317e431344438b76110a255c5fb095512b62fd84ac895f17ec25744a98bf612a2085c05f021501ae02e806a8213017c084410780be041a258c5b90a4511262dc8520888f16ec22444458b761112220c5bb08810f8e2dd8446855f16f415742b58b7a0ad2156c5bd05590f762db85f4861f17f4187430b8bfa0c2a183c5fd060d0f6e2fd84b080f70f4403d43d78bae3bc21e9c5bd1d510e160308e8686df00146204367800a30fa196c00518790b1e0028c3284c30014616425b800a308210fc005184507f60028c4483f3095c7c641db8426097a0e0c05f0c89041602f8104836f17642f84171846a02d40b841959e6e1a520b8c35104c1049e33486ca824b289433a4099847e01640ad832d0132219a086c6070c1e0da204cc68b0e621b2a041c36f0c120d9a03dcfa1002b3c6400a403b800a30d200ac005002a00ec61181dd194100ee00a800500f600ec00a8c190c0617ec2fc8083021a02640ee81d7044a347c74782f30bf617f46838d21092224641088cd28133043417980830076005460c8005024a02640ea8c348133001461986030bf617f46148225013104960028e9c821b005460c8005185e077467c4083802a076c04140bf805a0e9a041c00503b230d201dc03b002a001403dcc3703ba346a01dc5ff0c0600ec1b680151832001403d8c3f1986020c60c86031efe075c112407b80763adc00a803b0bfe180c1b6807b04aa10140608061014d01ee60c80050bf617f46178c33021a309201dc03b002a091c030857680770054002803b03b630da01dc015000a00ec0ed8c3e807700542c581db007500663c381fe802b17ec2fc81251d1e049403d8ca900e6006475b8ca302e2328464d8c9f080a32ac7e78015000a308c7fd81e31932049c0578c4d008202fa093c18100b217e47908f390a4a0844093858682e3326c65580051846180c2cc85a90b4217fc2d5836903c604b464c8ca50a4232b428a8ca708b21504296844d17b5049e1288c9c824b01ec654801919463fec64f8c971946326c09283f5194d049603980b502aa01647c0407b803201ec69681251d6e05940938d2f0922346c0028c370b3216a40f1812d1a5214847f78cd51a12180c2fd8cfb044a08444af85151a6104b602383e2824b01ec00c8d2d1d6e346c6848cbb19ca04b409283f51a5504960028c3703c633540c0840b016a0544119805900de17e47908fc5024904ee1288586824b054403780b5046601640028125186d04b665d815100de34bc1fb84051fea001461b8d09016a0164119812583c63f4204cc211123101ee00c807b1d6d024e02c81c080f7006430185fd00f60944104820d004a0624116809301723e32049c01900f6) (ReplayFast.packedGroup 6 0x17c02e83bf1af90bfe252813684430bfc1104bf180be11840518c3d028a139a002c11300091a6604d8174874b0e9408f8004874b001402e805f022635e21b2c52d046602d448c83b50022005c67f435f8976028c02f805d004e008c2d585a10bf6096c7f2897108c6115434c881e854f0d941af4005800a0edc013801b1a8a12dc1d08023003603cc02e82a71ad60f1c70b42a787820ee46b44005800a0f04002805f054e0f2c71e42a78232001602e8d71000a12ec3de83b71a5a34f415383b700ba35341d28bf1077e07f427c8d5297e30edc6a683a500ba0cb45f84d4d80ba35346bac3bf078a36c269ec05d1a7a35aa6b8cda3077e369a6a9c05f00ba0efc6a94d35878e0f2c740444f87820f1c69a42e5889e2082002c2e50782001269dc02300360c6c0784d29830a1b1a2a1c2391eb5001617283cb1a8a150c00284f51cb6017c08a8e3c800b18e400283b71ce634ec1e38e7f1a5235c23a3c7470f9d35c630882a78046006c15380f085cb35142a182e509ea017c02e8d71077e35e408b8d8e9a6701846994d7189ea017c02e8d539afa045c6c94d51842e3ce26a6c05d1a9736e41dc8db4987330ec1dc8c389a9301746a482c6874b009c00d85bb0b720e92172c3b700ba36946db83b91b6634a431c82e49a53009c00d843f07410b9602e8d290f7a01846cc809b09f6122c41482e502e93526051805d004e3f9403dc07b06cd351e3558edc9a8b0edc69fc0a30136106a2a1cd3f00ba150c6b54d3f878234fa6a1c5d91a8318d476a4d3f80ba34f61df8d70907b20e42af883c9a73140c28f4d378b5e168c22f4d3380ba07a2698c76b02da1f9a697c829103234862f18d2a99af18ec66b45438796386229fc5430b4614fa68fc0110769185e2e086168303060467f4d078bba341a68bc3231e0105162ef8d2a828705146a981431afd05160a2813f1aa122a6356827085a30b9c36b82d0800f005c00388a8904b017c02e8d168c6f18dc4128d1f0146017c2748d2109cd34b66968821090e1fc2696c47108ea1fca695c05f1a37108c22f48258146176468d46378c6e34ac4128d2900be026c0be81211c41209617688249a5718dc08c8d2980be01746bd84511b6d18de02f8461104a20846948d2b05ca1f7c04d805d02de05f46c842e580be01746bd82e50f66045c31b835b1b2134ae41282ed00be118441087df0232026c02f816f02fa3882694c05f00c201746cc81191c59349e2ea8d1f8c563b52412cd1f00be11840308e731c6a39942288ef30bae20942968e749a3f028c02f8d1f0c5613a427385d91a4310ac22f4d1f81460f746518d1b8baa13a268cc1171ae9345e68b8d191aca017c02e810f1ae9346602f8d1700ba362268bcd17022a046c6fd4d179c02044470e4d13838a07dc080463780be01746bd82b91b590b46050806100be0b442ed82d70c6e0a341a44d11864a3ba4687c3531a171a1c3a94d098d560a7a683c0610af2150a682c31106d9340e0308d018a06150267fc2330d8d191e323809299fb05640ad8ee499f70834103828d19f30c541844cf783021bae12080928083010405b806a8db71b6c37547498c5a1d2267ac09f013a18842c34cf38bc2162a251c4a302790cbe24881308487058c121832e99e30564066810099df015c0b086ec99d70e0c2da4ce584720712671c5b519bf10241c183e499b7136466cc42308b11e5e66c86c48ebf1d7c07280e911ad1d7e43c80e713b11d5e3cb875701d21d7a3cbc0e701ca1e5a66cc67509291bce379814a99af17f4188861099ab15e4669c5dd0a4533462118ccf8bce16d2666c63d1d6132862f083391941332e21584629993140c28e4c478a3e14740298c46998b179c22c428b851603b4159439387260e6c0174cc3864a0d52660c397079d32fe25d84f08beb17742fa4cbb835e147a65cc28101ca0a7a65bc5e308bd32d639a86ab1f5532ce2e98eda994318c42904c9f9942327c70181431bd132c6769874c994332847204c1d8b7a3072656c4c1092932ae21584ae994b171c142829f0d9a0afa651c5d907b9317618c8c5c8c6f18dc1ee4ca19bfe05146f24c9f827e05046e6421b8bbe14820c9c6ab04360a8a0c8c191032616d21f0c3f506f20ed47cd83e087f30fe41bc85310769326629883b28d1701cc1fb868a992f02bc05a8d52992b09241ae834485eb0bd43964c91808a01aa3a3c7470e651ef602f84608b2304646de42c38f7a125215dc2bb0b220b0a647c233046e3832646c4d902f11a7632d869c9913013c07b4c878c6a1842642c09d02e9320e12780a699031b441aa4c7980a600ba63bc62f0a4531d6284825d8bca16d20cac23104ba065475f4c6d87fa14a41d74c6581ae0422631c305049e0d12630c3050409317e76686d298bb09b41b845f185da17c262dc6370c21316625b861098af12dc22040fb885612aa07ac0fb003a03d262ac441189f16bc28e4c4d849e0d2a1d4c5b718990e7e1cf8021075131363198610988f0dec1d04c459daa31062d1851e987f14742d18ed4987b12d421284428937131c24d4c3786460bea61ac5e705a930ce31d82790b1930be13c8082985b0e5c614c423088930961408325057d0df62d7851f0a3a014c1be83a0984712dc610c4230885307618b861097e70a1c15846c18d823b341384bf18c7218425e8c3970a39))) (q (q (ReplayFast.packedGroup 6 0x18b47728de51b723d1464c8a7101d63d3c47e4a719e9e29c46024f4f88d211ec6b58bd49e8b17f418a81f11e9a0f447a28db9896636e41f2802712a53d160f883151dfa3cfc23d8f4887a307c47a78f4507a1368e2b28b1887a30c542538f4d061a368c1e8859f0b720c1c1a58f591e8d368e602846917aa33166628da29e8b0c540f884a71e9a0c347a283d10b3e16e4183834b1e7e3d66234847f198a100420984190fe2029a7a2c31503e23d126d1c4590696368a7a7c31503e213b47a2cefd1e893d3604e80a504ca0f9411480210101129e1398f3a861b16cc253830c9dfb09bc77e4e41864a39027a2cf451e973d245fe856517113d262b0855f17093d167a2847b1e8f30646074f4588f63cfe2b0855f17253cee112822903521c526a4cd6b1a913cc62428b3a9e4f15845b54f1f8ac2271278ec47b11e53c560cb829c9c7b168c28e4c9993f611ec4f84c5b83de1fe644a822c83e31c840f8474f824603ea390c401093f3a541f243d18c7212cc55941f187a23ca40f843d1862a1fe46f282730c760f446cc8c9887a307c42af8565173611fc79f8413165d07c618a87f90bfa07c45e183d1181e316c259849f17fa11947168bdc87a311fc23d8b5d08262ff20f8cf3b062a1fe46f28f1504e618ec10182010bfa0f443908c5b094238f46cc856111922e5451c8b8f01d617340f847218ac22e4c23f8f3108262caa0f8c1f10ada36d438d87210cbe3b3433f874f0c320c7c1b6816502923b740918e3d1471379631d85fd066a379429084a1043f169c10f4e3588020f92671c5470bdd32662c6840102751fe618a87f91932338c2af8f270abe15945cd8d6b1e39338e6718bc3181e3c7c21585df1c69338e6718f3b8ac22d9a671c561172611a46b58b70993318b42fe85b70baa32641d485230606127c6714f2b867e178429049f9939615844fc47f99e561fe421582011e76157c22c8cc50b4e165c2ec834b19f2128455986390aca3cfa7a1ceef08753cfe5cd8f3d88f62e2279dc7f90856080422c8cc50b4e165c2ec834b19f2128455986391e6215846078f3788f62ff2798cb9308f62e123fcc7f91e573c84794c55f1e4f15945b44f2588e611bc59d841317753c865b3856117851fe618a85fd0ff20ea42598f210abe15945ba846517113c86790856117ba11945fe4f21970a11945b847f98ff2157c60c8f1d9e3a11a423f8413168930662b28b9a8ff33c8431c84b309f6031420084130ff23062790cf1d17fe11945ef4f1f981e11a45ee4f159e2a27e42b289cc9e3b11ec2348f1797aa157c5e94f158ac2157c4e54f078dba1d4a77ec1ab04493b966d18520932f01d44cb47c58eb6213c3e24edb909e29fc6d64ab38bfa2aca769c5f90bbe16d22a2c5e30a8935e618c8d7894e323f4590816d14e13b260b588ac9d8f12242458b528b1f163c30d4ec188de2f7275fc37b08813ae63158c988ff700143fd47d7800a1f5a75bc31f0c353ad60b28354990f16dc6434eb1885a00ba755c55f17dd3aa6137822c9d4f173419286189d43171c2f74e9d87060faa74cc5e308b13a5e1388efd0f9d3a3e20482511d1d3a561c1837b0a393a3e106802d07d534d669a874c9d0f11ec23f8b549d0316bc2d184589cff3b7473acee10c3139ce16a8e6581ae04da538c31f067e29c4720c6ad1db938f61988cfa9c6b11a422c8bdc9c5b176422c4e2183ca08b270cc46f090a2cd270bc02f052a383621785b49c0317543a44db98e9218b46dc4dff86ae25dc2f74afb8abe2bea6fdc55f161937a601581369bcb18b42908db98b2e184262dc5b718b536de5368edf1f5514ce1d585329b6b14042b6855c9b4b11ec5e94d7984da08b2569c31915a535265dd8bcb08de2e9a69ac7370f9d33762a58bfa99b706ac2244cd186463dba3c8c0050f2132be0d584b0995311e423d8b5e994f06ac28f4c9d835608b23f7c0050fdd326e0b68148993317542904c9788f211ec2328b469833080405347f9800a1fe42af87f48033056c00c42af819e0aba5f8c40907c90fbe0b083ee92e316c46bc4831818620c2384c3c11a690cbe0ae832e8d6f16ec66846b187fa3262353c24919b9126e210849a8d4b08ec35b46a1816a1ac234bc3f50d4d0dbe0b186a486cf016c350435f98462fc2196c5df19b509860598c9684b70c94774421f86221a5a066c06f00e632a46538071193a306464d8ff3195e16a42d08da4804b17f401280a1041a008c4b88f1500be017412d821f019a0cb401385fb01460fac1b383f51a92018413082330bf20d7c1b784eb0896056400a8f6b1ef21c241a64d7b8c6235ea110c24f044133563168cd49b67012438a47cb9b5a1f2a6d8c531000d36b6037807114d9369e2058251014d369629885451015368e2d383069b33175c76c4d918b4a3b526bdc33919e51c9e2ef87269af30c2418783151d91191e1ba83b0810b02ec0424171842205c2003c0070c8d35c6205862109cd33960c28ce49ad7177c21584df08b135a626f80fa9aa718bc2904c17896e110a2e7c5cf0b8a172c60b44a381be128a44ac0b71129353602180cf01e5351621284aa9a7b142c017418f831e3b1a696c0cf058a04120c3c18703a1189e313868899ff11ac2388477177933360bb8ccd02e91bae375881508de204a375c47b08d220821d2c5310dd500161d280050782) (ReplayFast.packedGroup 6 0x18ec139858ca0c70204116506180c214fa7f1c3171fc53e262598f8899fb054467e505f87e2053282ec04300d5416e2ee85850b15416628e81a10725415e0758270a0ab0c6c308505380a20e82828c0c51f193b3e76782709f03162c1288f810616037409b504f84ae0314053504d82e63a1a543ca870bdd412e31785f90c212a2e2bf8a8aa09316042cc4e878676029a62fcc5f201d32ee2818cba9b733a1c6dc5047820634da822c10308bd410e16a81d505b5383603f8e0ca083075c16b503f8b4a169c070503d8a0a0e5428e503b8962147c28283a09337152c4cd5039873a3e8a3bfc77f002940de16b82d503920d2281ac5631ff140ce29c85b4a06312ec27d502f8392161a816c50320570734814c5e50a81409e493853d204b15f41064eb3852204f253aca7516491ca6106809d0e510f9e1f3801497cb179c75945cf8b9e2f92115c22b045a09941064c75850e31d273ac3231cea3eaa7f7c48916c92b6e7f7846908fe2b6a7c4c4d101f525764ae8968858f3e24163502389a213ea810c6090b19242619283231211407e20184e8999f10ac667501d9f6a3e8280dc0530a39406606b8104a02f093c1064fe59fca005280ac10705ad1ab6356829c891f1afc396848f05f1404e12b8586a02317346124a7595aa0c8453a500f86460d52806c287199d402e7d884ae8d9b0f443668c249f433e842c650038bca01fc2da4a27a006289a804c32314010a5624482949e1702741a44e0d8bce383203fc28f1e150136026807e9f6b027404f85869f43101420d4f0b852200ba59bcf0b00292a262418489166d289e544832b144d20d67d08fb5177912f64218835097a20aa40dc81b08ca20aa803c393200b179c21782910b69281e1918325140d400e192832314254006347874c81a7034c06a85b49fff0a0c1408a0a996b32d43e74ffd81b2117a5f2c5c317c934d669a861695eb0ccc0534ad995b212047fe4ad995ea11d456c4ffd88d62b6a7fdc01b004e01741d383ce9fe7120c7f94b3d967a12042358b469ff3120c245892e9fef120c2458b3a9feb11dc24589309fe711dc5d34ff19fe211fc2348b449fe32cec2398ba69fdf2b642398af485370a6c21d4b3d975211d459e4fed820a117a3bcc0050ef13fae31a8ef69fd302741a54fe783da32440f34fe385d225e27efc4bb04b53f7619283529fb7342c30c4f07864a3c1c75344eb813e13aa7c0c3411f020c1a7ebc47717a53f562378ba49fa7178c2da8d3d8a1234f27e8cf67005d3f3e1718fad8c763eb27e6c19f035a00ba7e5c5e5039a3f2628485409f8f25bc2b18c0e9f8b18b42bc8cd50e4a16327e1c5670abe25d24b1c5670abe258a271c57f09c536962b38da48ba717342e98bd89f831b3414f42c38b96108426382c30c353efe12d8ee107a13b9e7738c5f98be0a7a7dec40709c53ee617586d69f6f012407b4fb5890e2cf24dcc48113711c9e318872709c616627d9c0db02113ace21685b4989b0e4c28e43099d6631341844ed1866a3b427d8c40707c93ebe24a84bb0a413ea60b7835692db177c7bf494f92da15a42b0894e92db2da42b18938861b25b41864fa7803e00b41d04f7b808e07a212ec5b90a060972656c41f1959259e7bd89669f4706c42584fa188fa12045ab4f9b89122efa77ecefd17e9386614085c7057907060e0845a992f2fb420f8bbc96832d0464b8e191f353e76149830696833e845a08f9c9f432e8c5de8473166d2d06234847f16813e765ab846717ad3e6e5d4846d16793e5e243847113690dae1b581df06d93e56149830892bb11c44ae4f9388463b4a14ac47709162d02149c293052a00ba768c3090b4e3b4210fc21f1efd3e1e12282069da318c419a8ed106163e06128858a9eff18c419a85209ddf0dec1f24b919dde1252250cb9109412dfe4b1856916fd343e68786189ef7158c2b0893e9ef3065c7bb4f73851a0cfc1844f6b84320f42716c4231c592f2e3158bca9d7f159451d4967971215a44b346638cc607c425a84251d7e38d27b4c0e502d239027b3c5e50a1616d27b2ceb30612093c1034dff82da37fa7b0c47317a53d7e1bd8f5b80a20e8a283c0e31db9068628381a10a3d3d6621284b508813d3e28381a30a3d3d362f185b49e8b038c61e4f318ac228e2793c46f16e13c9625a842500a6013c1f14f15851a0c3a47dc55f11f53bf62b189649dcb05b47204e018052081a0f8c1f10cc518fe31f86e49bcb0a042e885948a6714042b685329b733cc45dd4da58abe253a6a4c56311e533ae1e8821906a5338e2f282d6998b065c28f4c998bb23bc2262c27b09892f2e2ea8522894f170c67143d185020a720f8c72103e20f442534381870233aa1e8c72107a12e462b08563128d0f460f883d0939b11a46d2496d8ac6158448048d78abe235a4a2c3d1094d241e188828d06620c22253c4a70ace15944a244a792da15a45c844a192ea15a45cd43d18ac2157c2b18940861b241c2b489cc8097012c04041f1862a17f40f88f4d061a0ea4250830b1d660a341e88e0107ca009c13a80a7017608a21e8cf4d094e0d2a186c3d1062a07c47a685fd061a36e46a48f270ac22f2a602c2811e292f2e5b2846f1ad62d8a186c3d1062a07c47a6830d094e30145e58f25198a2e9a602c3d103e20c5477e8a718ac2157c5b343d1862a07c47a685fd07a2)) (q (ReplayFast.packedGroup 6 0x2a4e028844085ef0cac14282f6950b1a8c12f474385be1d0a364ce6f0a5a398a11fc52d047e1b22511c07100de392a4b4cb1f150a0cac51143d987fa36c20fac1f5151a0f6454940ab815601924a6c2510419252617181cd03cd24866858cc2921b031427d48af85c6020a453c1211a31226e01480f090d30b8c6174861896e13ea42dc48d026d212e2008eee908300744204847850a0be2410c053005e0e54410484380e201bc6f14195830608440ca484180560e8a41ec02d00560a5c36c483b821e372a41cc8f102de22ba07bc0d7020d010e02180f6905714ac67b86910cae153a414c919075e208e008881f802e1b1a40dc16f02d6229a160c05700b20b02136c31904da0892255c4b309aa12aa40ac4b51ad1194e059865300c902fe02980bf0371204e409893b1036251c237893f08e6104c49648139036251c40a85a30bc6250c2a3854b128224b4409851c902b206c4a38815091624b240ac81b128e207c4a1854712822054411893908460e5c81c845f1d7a1112411c81b0906251a40fc81f1289208602981b8903f206c4a388131991206e40d893b1a8624fc32c881512020b9c176890d12420a046938949064a3b9c07288609037206c23589389037196440a8901103624fc31a8ed51a4e16942df85db1292305c48680e305020bb449080ff1f82309240dc659102a240469389491df2243414082ed124203fc1928266902b20544a38633102a251c1758e9a8e8b0bac0d7881b055a18243a2851e903716c428f4815901e250c2a3854b128224b47498813872e120c49c42e18bb60b82407ccbb12890b861708ef2870716bc25584af07063ec2400c95108fa25a23f1c4890906253237fc5bd18e91336266812f1e261bfa3dec60f08851ed618b87b486d322ac2f888ab0f7a1ccc74587350d56184c47a85c10fc623bc400889b0622203c30c831f0c7609e44028369035e0b8c43b8c05111d203e2b58c3290031f8c47788ab0f7a1cd43558613100a065c0d788009013065c402c2790c7634e42c684b1080a161c7da825503d2011c1e6806a90033eac43b47ff885e117a3dec7bd1a9221a23f9c31120a20db23dec7bd11de1f8e2af88f28f7b09b418c8613035608943de88f50f9e147c28188f10a9622ec61987bf881e04ea3decd9905da3bd41c281e685bb0b7477d47b585ba1d0a3d9c31904e618ec1b647b180be3e5406b802e8d9b173436647a38b9a32c4774479f9e7e3d1a3cec0c51e691e6602a8fe08f03030402e8f2c8ed70934053475187ea0de41d642ff81ae0bfa387c1610e1d1bae3d886d0874f12d46a240a3804e0e9c3b58d270145172e0598064897b18b429042678b9632c413340a38146009c002805d08de1bac3ce87f08147009c23880a281f31d4433e8e9e8147009c05188290c6e12f461e847d1025028e05183a71055028e011801b01f2009c05184bd0c6e0e9c3b5c48910511b5e6a3874a874f11c401340a3814613a436b83a71eb2009c23786370ff61d8e1cb87578f02203a1d3c637004e05ec41487630b8210943cc84b50956048c071806100be008c09a87570fbe05b464d8e41074e19dc3d9827f1d163adc16d47578b76335a36bc02709863d64002879f0dad0e9e14f87630d5e198464d417b8ed6175405083a70bb60d2c2ec8637097a009c277817b0f4630f440d875708e21ed470147a38046006c078476b804e12241d380271a621daa3c2cee104e11dae3d183a70f7a009c3b5878508e220a23c2c5e70bbe1efc42d8e410f0a03ac40c47bd804e1f9c31b85d50bb21fa426187de8f730c843d247b58fbe0c943d947b18d7e1e923cec7ff079e00143f883970f391e9614182f88f3f0e5c3ff879d8aca208a2c4c13509550e9e0138489074e009c2c487a30f3218dc2ea84c30f491e560918f98897b009c25e84c30982207a2c4c5f10b111b5e3f884c30ff916261d388290b120b8c3df80ff004e026c02f802300361dac078817702d603946fc43a7874e1b5c3c2c5d90bbe028c3fd87bd101e139c7ac83970f03159442546d7874e177c2f180a3000a1b5c3fb87bd1012139c7ac83970aca211a36bc3a70bbe1b5c69f85df0bce028c3de835f09ce038c7ac83970f020a043c288051dfe129a3c2c4b50b2e00942b2856915a61e123c0c7b10aca1ee236bc0a30f7a139c7ac8791072e1e542b2879e874f009c24485d9028b009c23e8818823710ac6844027804e1ed436b88210bce046c4208d2b09062052013c6d71042018402e80050fe6340c1e78cc103d220e43f180270f3a06bc154835f1ff5009e0cb88010dae20843de84bb004e006c7df8843028a0e9c0d585690f0120e60cb80050fe6046c420883d1076170c174879d0502120c40a83971072151c7bb4d0989be118a681c06100ba07b4660c26f0f0215a4400483d8dae20842f18d0310791b5e41e844b0236210402e80050fe63304375458980c2017413c81ec85cb12d4308411b80c2017c31b84bb02361ef441082e5089a38aa08dc11b05cb18dc25d87bd05c9046e08d879d05d6018402e81ed00be38dc719852d1076175c830858907b9046e16887b50dae0bb469387e3013605f43da82810142017c02e8843069617341928c251aee387c35a811b1a111b5e030805f00ba07ac71b86d71c66065c421852d0b9a20ec3668d990fc533ce3168cf2a0cb) (ReplayFast.packedGroup 6 0xf54787869b1bb23d547a98dd31ba214c41bc8e1d075d1a6e0648029081610246ea87031ba5190e09883f5089b12341b7c3eb1ba50066015836f078a035c6df806f031e056c04c8dc500b2036422686ed0d360c7c01486431b8e06143528563003111362268dd507ee2fc46e9444d9ba23ec41fa8dd2878b008c0548f8c86df035c6df80991b8a008c6ec86df0152029c20184011ba237546e98491089a0fe41e2836e8dbf1b7c6ec4781903e0ed236fc0991b8a1e0406b8dbf02b60c7c04c8dc500b203640c780290c86371c0c282f30dbe07fc2ad8dd3040a00ac1f983e48dbf01bc0c78f5d1a523e92321c20d19f2081a04cc2cb013108f62948dd6813337446248c4b01b6036401481d1061e376429280d71b7e190c04c8d4f07fa032401484010806374c6ea8dd706f212441e183af047a1b7c6e38f130e070cbc178820c8c87008c0538c790046029c0548c491896036c06c802903a20c3c6ec83fd0a4a035c6df806f031e1c0c1e086428e07008c053853782a2318211cc0c5046b0304118cdc1022a353a0c7c239031e376411b8374831f101411780230052029c0c7820d0462371a0c7c22f0046029c11c802b003a00a46258c490526063c18781d10b0e09ec19f82351b910c3e29b9032831f00ac011801d05260bc411c822f019200a406d843301be10bc6de83eb1b7e374c67d85251ba2063c10587031ba9063e67c818f061d33ee0e88587067e33ec78a42399b8a008c1208dd9080a08e2641c163191a0b246e6482b84963e323a0c56b0a7d1cae3248ce48dc7004c08b8dc08c8f16446a74629816a02cc6e080131a9d098e11b8262878b18a437143b388aa0eca1bacdc9060707646e542318462031c6e4423f9b9e0dd41814013802602660ee8dca8027004c6e28dd7017a01740968dcf078a10146e883750132371c64182511b9a22643958dd51b7a0fec15c823e813337146eb8dd10a5a004c0968dcf078a02f402e905104ae373441585431b7a1a4437386470896113408580f71baa0adc6df8741069e0262415c2b90c4a1a4437384510c8d004e0968dd71b8a37646e783c51dea370c701882a801b057c02b82b9001a3d547998f8300260712006c00d001e344a678c22f048e09246e28dcd030a0ae40e281f719e134a61fe8dd098f303046a7421184620842630c0c51b810c1618289268e5f1cbc6e547818a56375a389cef51b8508ee038823b1ea908e611982391b923e3c6e346c78db231e234ec52d1bad18fe1fd87811ba908d611a8dcc84bf37240f28dca8423084412f42cb8596372a181c5291b9e380c1dd8c6d0c7e153a11ec5290ab611341f04221847a07ec34e8574840b01c469441818a620ff47a98f83075e005c1d2417f8a5605fc038806f001e371c6df8713060a093c107820882ff08cc02c86c703023ce40bf81851b86083c6e3822118c208141818f649deb078c6e54ef3894a0faa75ec6212025389e0ea8dca9c3b0efc6eb4df98782353a6eec3fd19be3762646cddd1b82041406b810b1b7e05740ad8dd51b9a0d6c7a08c8d1fd137760a890191b7d36661318dc89b130e946e84b1d8a620dd41fe83b48e93029c201874895ff09ec06081ee906b20d4544c48b151129be211845c94d7120c2448bb6925709bc6cc4909921224ac2b38a2092d325a4567832114dd28865358b1d06422b2a495c567122f2454510832b1505245619283231419242e4b483250646283a484c9091216245c195892a9213242448a8321123d2a060c381ee94eb362408c8e1c9207289c53a4863943e0cac540485d8232047c0908df8842b217410a82111bc121766ee82131c4d200657f88b301d626b23f1c7e3100116262c4886301d221722c4c0e501ce240a0f8cfb107d207c42c442d989ee0b6243dc8d901d221ea75bc49d02713a7e07480e71101282e1918325141539be06e8134960b030482e48d1960a234424088b8960b11d423588b68287047c0a14ab1864a4022529cab114a60c845824e63988e0e7a726c16d1e0536e62b18db89c97108c7a64e37839a07b2719c397189e315a715c3970ef9307631d8c1c9243248412d4e0b842a084c705465784de1632055c5a70b6214ea019c0330aa202ac32b86549b2f0cac7264c5f8506317a6abc12d096135566ab8d971aaa08446ac4d97842608546cb4e0d83d234e40e84e039b8614546e74d9b896612ba6cac607036d287618c8a1c84170d9c105832e9aaf355c6ca82171b35378e21583da9b6300b4015829684070c546d882031f3936c601781331f29366618d81a704491bc626f86f09a930c8c7ed900e8dd70c8c375900e9a8f02f46484d458b8e3dc41e84d3f84ae414246ec5bb1a7e237424584891a8a039445b841311a935162dd85bd1366104c4eb4d3f8b6e16f424180e901ce21fa1b4c36911ed34c61e788fd817622c247dc8fb11f92a1e2e38a8689c313843a44ca9978a32a45ff4d1988fe34625a9cb5319522ce268cc485176d2ee62448bb891bb16dc2dd85bd13ba039446e4d0b91ba03a443f4d038b02163267bc3250f45330613481c903d932c62be905098eb18c418c8339143930be0da8d38984b038c61046db9c1a00ba0f3c2ef03cd0b962dd85fb05c90f7e2598136871f183c114437786ee0f7c36d838e980b3f941bd8014963f108c610844100a23af2569cc23096e))))) (q (q (q (ReplayFast.packedGroup 6 0x20b20a8c1271ba2032400c8dbd0e1e19bc37380b11b8a058422a818f03b2030c6e483ad0c52004479941278162371400c8dbd02c2374422a818f056e0c0c6e48dcb0c5207740ea80c31a9e370c01b80650caa05443cc86e70a4a347a061c1dd1bf102c6058815d1b8102c60ac8dc91ba206046ec8531016200646de80c3030a059c15b82b90e5e3732058cdd1003236f406482450492371c6e682b901621c3a061c1811bb205646e48dd1003236f406482f1018609246e682b90486049c38740c382b237240618dd10302376429880191b7a06140b382b91b9a372c1ac8174830b37440c08dd90a6200646de816108aa063c055418182b2372400c8dbd02c2374422a818f0192092c1e281311e66057415c8dc11b9a0d743e3413180aa36fc015802900e201cc6e381311ba505760ac8dc9003236f408a883b03ca353a0acc0191b7a05846e8845501c2353c0098dc106ca375a098c409041a04cc1f540e180321642055c91910460ed202acdd1003236f402b818f00de05640558dc5037e37240c286290a4a01546ea845507f61994373878080ab06fc0c280ab0032048c81f8dd100aa0fd46e98ddd0a8101560ae8dd90302373431081bf1b9201540118629032a029c00c8dbd02b201bc0918057031e0324015801d1f4a3c4c0fb82b7069a0bc4149813101c2123421784ea83ef01bc0558dc5003236f40ac81bf1b9218a40c28525031e1af20c0c1bf1b9202ac6e280191b7a0ae40c041bf82ba3764011824b18a206560ae84051bb106160ae8dd9080a374400c8dbd02ba37646e48055030a02ac6e282b91b9a06fc6ea84550046029c3148159031e01bc02b81950cca19140158fb50c26133c246849106dd06fe0118cf5014d065600c8dbd015637140c282b91b9a372402a815d1bb2374401183f307f6029c67a8dd4830b372402a8dd1003236f4011818507e618fc0ca80a6830b37243148184830301543148185003236f40118180832b031411840558c5205746ec80ab1b8a00646de81591ba2063c064802b014a095c1288dcd1b8e0ae417980550c8606120aec0ab1b8a00646de81591ba2063c29883fd032a07dc6e48629037e0ae40ae8dcc83ef06546e880ab1b8a14c400c8dbd048a371c2288cf0832b37440558dc50a6200646de80c9004606540fb80a90c52059c0538dc90572100c2008dcd1b9637546e983590e0a082a0fbcdd107fa02ac6e28531003236f40ac806f00ae063c37686650c921b9c0df83a5002e03fc1da41bf9ba20ff400c8dbd02b2063c03780ab1b8a14c435e41959ba20ff40558dc50a6200646de815900de063c15b86bd02cf374400c8dbd0192008c05480a7080610046ea83ef1ba502ae6e880191b7a032401180290156059c05486291b92091c7dd882b0aee07442008dd91baa0adc6e98dd70a520fba0b3c195003236f40ac806f1ba2063c0b38dd91b9607746eb8d4f0a523f620b3c06f003236f40ac818f015606546e880c9005209540e882b702cd06566e880191b7a008c1f983fd1bb209548288235014d02ae0558dd6830b374400c8dbd00de0564064818f02cf114479940ab824600646de8023015609540b3818187e605fe11c80a682cf006409180ab04aa0f1429280191b7a05640378dd1031e372c0ee8fd91a9d02ae81f80ab0a7616bc070415d8492093c6e48dc70c5208120adc0191b7a008c39280c71b9a3eec15c8dc482a3063c1c28dc700e21e6206dcdbd0dc6191a058c1f719c902661818dc480ab19cc7c18185057206fa00ccdd1003201546ec82551b8a09446e38185031e026434e80928133006402a8dd904aa371402c80d71b7e095c6e682511b8e0bcc1258dc90c520264052806f031e032401586891f063c4c3218f5480ab02c4344801900aa37241238dc5048a371c0c28d888163035c6df801900aa37241248dcd048a371c17982471b8a061404c80a5031e03240158f5d1e2607fc098855b089901566e880b11b8a036c6a7805501ae36fc00c82531b9a18a404c809d00de063c1fe86ed1e5e05441a7835102ea37020a8c62904c5036e06b8dbf003202c46e282531b9a09346e382f31b9a004c6e083510c5206540eb8dc2816334a402c86290132035c6df806f031e1bb479780b11b9a036c6a780130d42370206dc09900b2035c6df806f031e3d546e883c1030102c6314817f1bad026600c809d01ae36fc0c78023011605740a8815b1baa37046e687170026094c6ec8d4f1b8a37441e083d88033374400c8dd9004602c405380a90132371406b8dbf031e14c41fe81668033036c05880191b9a00ac80985251ba20cbc1f28dd2865f008c05880a7015202646e280d71b7e063c1fa81678a6e387441440db804602c405380a90032373404c8dc500b2035c6df806f031e032401580290c4237540ae83e51ba60fdc34583d50dda1a7c7878649065e0bc41068dc70c4a0adc1a2834f04d63662058c0b1075e371c1f9809f0032373404c8dc501ae36fc0c7871d080637446ec8dd50a62057410240b18032373404c8dc501ae36fc06d83c51bb2100c2008dd11baa0f6c6e985310922059c6a780b3016237246e083c10e822d34206883082cf36fc2008dd3080637542488dd90a7e004c6e08dc51ba214c40b388ea875f00646e683af1b960b2464643af8802035c6df806f031e0fcc04c8dc500b2) (q (ReplayFast.packedGroup 6 0x333a1a6c5c10b9d085610a8b3c865f0c447684305851e3d9a181ca8103d90b762528fbc85ab013c77640af815e354202ac0d100a90a5e72181211b05098e131829713f50b2e10585f684c718cc13142b98b4a3bc2150c68f0579098e43e81b713ca3bc413189ab049627c42ea85db13fa262414dc4c304bd098e1318297849612244f842398472419213bc5791af5098e2f889fa84bf05b449042538bc63362126c90d18a5092e20989bf049627ec6a1847513c9092e209848b137d04c62dd81308493215c257424381d60522120cbf9025623fa11fc50b041908f606c8296847708b41138315129908e620283191f5a413c4bc4215891611dc2418b3480eb01d410a8dde846b117c0678fec84630a0c1504211825605a41908f0314fe211a105c4231842110402883a300560dfc1bd845f1eea041469680150d6d081677182bc83ff1a4c14d872c83f71e8c3a587530d561a1c138810f201d07de13b837083b316c4148828f1899070e06e850d1d96007c07841bf8c66195a0d9c5dd09b6160c29141a59e021d2c35f86f51e0901d603a82151c4a085c717419590f6039c07289da831f1bec290418586420cac5714129877a04a43a840d581aa3ac20c0c2870dfe3f420bfc5650ac230420b8c31905c9059e42b8caa81732b340da8448809302e4024808082bf10cc21881a482bb177c316858a82b7281c50d41598ad215944af415187be412a098c63918b104be0d48ea8824f18b41348d02824b41640d08acd07263e8a083c3d11dc23a9a080c1cd0a7d0386284853a81bf0c6c0d3874281bb00ac01080f081b7039c07488768193032446980e513a9032607380e910e9030e67f80c3090612245d140c789062ee2061ccff17ae33fc23e8ba881630a3475940a9862204d204cc77312a502564538a74812716f482a408b989e111203ec5a317a101967708ee8806f0bdc7cc81fb024a04ba00cc565146d005e2b3896a802706cc07782b2802306ac69c400d81a204da004c31705b9001e06d8007018e37446e480191b8a08cc008844b0012193c4ac8f231c3a1a7404980170761002600681050026353c6e480191b8a004422580070152026c0068c4b1892179c03e8dd508ae0f0401b80651b8600e4004818d0d8e373a03ec233000e0fec03e815718c101f600380a90161006600682cb0209004600681068013003408282c51b95001e6e8800d000e025406d80090896041a003c0191b8a1a7400882330026353c31483c1000d002606d805f00fa0fd40048dd280fb004400c8dc5046618a405840098026353c79a83c1002200646e282330026353c31483d91bb2375c128852d1b8e150c3488f230dce193c1d880090b95015624e8136803300641268dc704aa376400886290026353c6eb8e271b861b2c108855b0d46374c328884b00fa373a00cc0611e6a374c6e8806100323cb46ea401980c2375c00880131a9e029c2028dd90a5208dc35d8dcb190605846de40119b92375c04c80110a5a3742008c0110026353c02f8590802302640088dd90026353c1208019014e01546e883fd0115006612080131a9e02941f980191ba2022e1e180068033004c6a7800d0b220064372864903860412009c25f0182004c6e0805d1ba2022c0618dd9080a029c12a825104ae37146e38dcd0a863e0c35181710e25030e6e88dd71dea04b411f408b8182375c02e852d0a5237146ec82551f1900de01b80a900c901566a786291b9200341258247048a37646e28dc70a56150c34886e71ba20f0c358844b020e164200cc0a90c5237244158dd9014e3744200801906f2374a00cc3c318d90046063882a801b00ac6e880551b7e00341f983fb07ea37547798dd2801b00646de802300223754006808b1bb2102c0bf40b18d3a02aa045cdd101ba371429880111baa003405880c3003236f40c780230156054c44c8dc0801b030c06e8dc51ba200646de818f01be022c0708dd90a6200346e6824f1b8e150c34886e707f22c746e98e911b9d022e05280c301ba37140088dd51ba200646de80c9011618a46e4815b049609140808dd91b8e19b4298872a81c3030c06e8dc5003236f40c780c904ae09446e68dc702be0ae444e40df818603746e280111baa01546df80191b7a063c06484a51ba601cc06f80e11bb2095c6e6815f1f09038606f80551b7e00446ea84a51ba6123406180dd1b8a374400c8dbd031e14c400683e11b9a156c1278dc681bf029406180111baa00646de80c9011618a46e4815b049609140808dd91b8e199c7c880de81bb00646de80dd1b82045441d81dd1a9d037e02a8dbf1ba2123425286971ba5037600980e11a9d030e6e8801908a236f2058c02301523cb2008c0b11b8a00443148374802301546df84bb0022049c15b80290162371412981d11892312c06f80dd061e04c46e380710a4a00646de81611ba2015c0c780230cca1b9c1d983670186374c41d879d1b8104c6631891b0c62334a093c0b11b8a004412980191b7a05846e8845500aa36fc0c780c9024e3ccc03883051b8d049e6e883c5026100460588dc51ba2008c0938011015218a46e4882b048e04c66ec823d02cd00466e681511ba2032400c8dbd024e1c3c33786e70cd202c46e2816108aa01546df80dd00ae063c0148f33047600446e383b5049a149409881d11bb20b5461a85e10c2a) (ReplayFast.packedGroup 6 0x39a018c61509c20c8c306860f0c06333430484130632093426b84d909760c6c081863f062a219c02f8065041e001c22b806b008a09bc018840d044e38440538c9f07260944647807888af040c31f8d43059b0c8c1668d6705923592166c1210c8d050e306860f0c063334657860f0c12104c18d81030c7e308c18c824d08ae135c18a886700be18542f384e100ca04b447e8c990caa0b1416681430646384c08f8da0828713640a185368cab3e9c1cf860d0c0616d428d81668b67045c6af434988c2136418c83150bce117c2d9865505b60d2405084d704ae0f6232ac461039201844b041439d3e050c46f42f385e638c2328c35512ee1f3a327cbb501d627b2324c8df08fe2302206c31506323c2420646478646317c1aa86d10d9e19e47458f010c8b27ac781887e8a6f12ec26c853711be120c47f453782d214dc2418bf9081227fa29bc9df0a6e2ed2321c31b0a46136474f88df01ca277a064c12b0191185630484eb0c2918fe07a836701e118a64ca847f1321185630785e70636185458f8d1a8c4b2b242af8ad08c2b0c5430a8aab0902104c54b4615862a120c2458413151d17de067903689c30c6418a84e10c522a0c2b28a7889c30c6418a806509c20cb461180e30c06183418d8d430c2a17dc1b382710d523df4312863f16122c9409587a5144e4014078463f863218a4209848b15be157c57046298bee329a312c3190c4a329c45646258aca228a2fbc4e10b4634ac2fb461586360c644368065134e0c544c7812b0c0618342708d430f1a0cb44d78c2306ce17dc07880d1200a0bbc1a38d9712f917de2ad8c2306ce0dfc69b80cf08262b341d1452995ca158457e44e189c2148a204c12b01d61022270c06506360c5418c8609041e12ec2708af7090606dc58444e189c229ec4d288a502560a0c072829f0d521abc76b866115ca417c24b44e18c1213840db852889c318242708483036e24a2270c41f0256125437b8ecd1a86120c27045cf8256107c3cb8846834b04ac0d24537825614da2e5c0eb155516b64bd888301d628122c8c9a1114203ac5564583931a224c0758a488adf0f7c2b74577833a06a401743df87be22d419588848ab7108c62b4543959615945544537829219ec33b8ecd1dae2e42298c1652061086e25d821a8a53229424188b28a47183c30686030c12243466684fa81cf342c07380e513b9143668b8b2307b51386400827113591036585822687df0c8442343df86460c8444943d98c1213820f8c16d201d059e304840c80cb019477c83ef09a20c541ef83d902ce0c6c18c81f10a17120c7f745099c7e386c08a8d8089d70b9c65144e184ea1632252c55f173907c64668b6b139e03ac0f8449d971a11ec5b643df8c1e0f7a204cecf04850ff62b581be873737ec588425f870e32ba07dcaad08f62b52032c3d902ce0c6c18a83190c1e18241ef83fd00ca29e427089931536225c0758ee51c821274550406587fa0e6c18a83190c1e0f640b3831b04be10241958ae51346228c07d80eb0976019413844098c1e0f7c579425f87fa0e6c18a860f07be0f640b3831b0642097c07d84bb09c207ee190828503f6096a07dc0fb0246219c7b78ea51989097e0b3831b04be272426883ee84bf3264307831507be0f6418d825f13fe11ec4ef425f87fa059c18d887107de12ec12f43fd86320c5418d816707b2183c1ef8409147a2864519898111120ff450144098c1e0f7c3048a3d143228cc4c08889140628dc07584d109f6059462f43fd81d60ff21efc42b09be0f7c6b4439b8c1218343078319062a0c6c0b383d908561294204855f15de0e6c270cb6d119e27445548a3d01d60a04190829f0d521aac7be86d10f720d54091816d1f122e32252c3190636059c1ec83150c1e129450c8ae51346228c53c828101d60cac14f86a91d163df47748f9909761d3a252c6090636059c307831507b212942708a331302222450180eb18be05940b69023146d13862af831b09c2098a12fc25b04be1d2c4e486bf0f2a3e22270c4e107de12ec12d874d0ea61a3c343846289c30c942e686090d521aac74586d10c320d4c26ec56b099f09642c644a5947223244e58b6701d63b947208b85093b0594811440988562e541cdc4df0de20e6c204446385020c94808864d06a9103613a840c87f3157c55243eb8abe098a0f8c9cf119a2a9c5788b8b07fa2e7a0b3c3f903e230f481e860f062a059c7d883ea88b71e1468b41f187f207c4657439b99be12a20f8c39b08560c6c18a860f1d860ed41bd81f0889b04fc807439b87f218247a781ab09620e6c1378715081b08ec2c64409885635a47378ed287fb05b462f43fb922e28821fcc3ef09a20f642b2856107e62ff4607847b17850fce30481b6878b03ac1e243d987de13741ec43ef8c1e0c541f5c42b01f6219c22d43e18856137c40a83df8bbe219c23143db86461e921ecc42b0c1e0c542208c3d1dde059a1eac5b10b4e16b42d98191204d0f161958e7e876b04d425743b39d562fd21d7c5bb1c950d761ae85f482e318ec0b840e18bc60382009c31b00250eb61718c74874b178c7e4439380c21daa1a6c5eb069906ce31781b286f312d455b43758bbe13821b7c06d10850d9e2118ad283f3031401281f886830d047c0436583121ca21aecd071f890abe00e82ae86b316f480643518bf6))) (q (q (ReplayFast.packedGroup 6 0x2d9424e841f0bbe3eba0cac09b03060a0c01b803100ca0c643048195161a23bc5f4812b04e21aa43578ed71efa198417c83ef07b6053418f8a611802179c29084bb092e0fc45c2419580620c642b28ae90aca026c0c18037006209c4340873f094e2e1c04d8037030609c43548f7d0abe00c403288f3032a04ac5f5419585060f6c17c831f0bea301a0c1c315006212240a4caa10ac22b0208fcab11531036e5518561158d026e18d8031062a026c24489988137026c018806506360c6401b8609091226a44f38169042204ac78189870cee19842f38ed71efa1b541aa900f063e27d429084bb092a125c2c982fd01931564131409b80620c6c3078877090a11ec43788731c56032201bc31b0062026c01b848901b6275a065c5611395032643c856510e1026e072809a815f0c8c328409b891200c4071860f184203a446a40978c1a180c7a78cc90a06401a03cc5e70a4100de3078c2480630194225831b062a0c64304820f09da13840188d430292026c0578285064201e40718c23032a171c120811f034a1aac35f83d11d12211c0c180cb19fa03240dd81fb099a234c04b8437087207fc2ab803683770c840d286bf0d560f4474481830b8e0a1408e8921091e155c2e383211a922a1c49083ff0a4e088208fc6090292038c6118195023e104c324411f8c1205240718c2304820c8408f864f0d6a1b440958e1906a63dbc0dd8259032e079a120c3210c1e1824120888113da277c09585cf108e12ec35f84fb0da23ad2120c5c70642069435f8e89108e03244398875083e0bd42ab8262832b038c61180e680f3026c27080af06420a14304860f06320c5401881491a86019418d8079032a0a7c35486b31efa211c1208c5f022e40420cac9ff13d621fc0958f990d8a1a0c33087530c8a14c412d4079813613840578065062a182430783190062052418d8167032a104c03c41a58c1e1824368874b06aa14c468b41958b8e0c8454385ef02ca1cd439984fb0d7e3a2c25d88471a2e220409589ec80f3122c270809b015e059c0ca83210c12183c18c83150062052403c80650636270c43789b7137a0694137858d097632c427d4195863618242a3854b1376063e0d5826f096216347a788fd0475059e1908285194a0a7c35586d10287045c1aa40af81360c54304860f063200c40a48d4300f2138418d80af02ce171c0a184231846070426b818f13420a047b681951532152c56783d90afa25820cace2b0a85063e611842303820c9425d8f010ea61a1c3a6868f0e961aac68882590e8e118c209858d12c226442be899a82cf2b544cf8e411dba059435484fb1d163f7a0a1c14300f2148c26b818e8287350c18d8315015e138430483190062052404d814315aa267c36b8ea682870c6c18a8065015e138430483190062052404d85c702862af44d08aad05023b7420f8f6d0d52165427e8511194e2b2a0a1c1671d4d02be18a84e10c120c6401881491a86026c03c831b01c6308c2c883250b9a050c057861902cf1d2c3a687530d561a3c343841308c618a20a1c99f0b96227a057c56b08220f6204dcd4300621384032831b062a0c6404d80af01c6308c2d640af89c20c6c0188315063201946a1809b12f6284c304860f029228542e0814309f605940b380af0c3215ac32b40af80ca0c540188319063613846a1809b141218243078149142a25ec5098143032a132c26484fb02ca02bc1ab86d10da61aac39b82a30f9e065c28989151d02147a057c31514262854057873f0f9e104c558854b0a9a283c0088914815f0c5450a831b12f6220c33f8681029e0a8c18a87a9064e1eac057419589f605940b381950c2d059e3a981670db9065627d81650ad6065436884cf06ad065635586f5053e164c24985531421050e270831b00620c5418c806500f2350c04d897b142618243078149142a12ec26b814302ce185c0c7c56b07b1059e3a5874d0d561a4c39b829f05461f3c2c981970a2624542588d39070e283c21d854b140a38ac500414386360c544bd87471e021d2c35582a3032e144c50684b11e9e23f40b3409b8c12183c0a481430646063c25d824b032a116c4488a5d0256026c1ed41958646092c0718c230329092e4c2886b034a262a0cac19501d6092c523813f0a19065644884831115063e304860f09f605940c780e3184606541258891111611fc2098886849703ac520812b0dd506560718c231316260c23f841312fd063e1918c5f130a21ac4c5812b1e06170433b8e8b1efa186461b8555049505262ef818e8287297c449898d028604ac13886a90d5e3b5c7be866114da05240b284fb0976125c2ac8a72831f13640c7414381c6308c2c1411f850a1aac35f829f108e038c0958c230c9d026e36286830cea1d4c2c7849480f318240db8d3b063200c404d831b0c1e18343018ccd05de2092018c03100f2017c0308d37205101e601884190822029c2be83d88063106418d8349020618fc61186090c1e0c6412684bb062a219c30a84e100ca18343018ccd082601e401880411a860b34073811f0192120c24588b6823f047408f8d7e80f3183c304831b020618fc6118319049a1854270806500f2350c29b40798636040c31f8c230c8500c61a481430636040c31f8c230c12183c18c824d097618542708323006206543af85c90c361d3439b84a71a86) (ReplayFast.packedGroup 6 0x13120ecc00503b1057e002815e8173001405c40d5800a035222bc0051a79111e0028fd2830300140c04099800a0262166c005059910ee0028f34887300143634437800a1ba221ac0050e91080e0028202886700148014431800a2b32213c0051c2d103600288208813001465843f7800a3e721f9c0051d0d0fc6002904c87df001482843ed800a2a2a092c00502490f7e00287f287b3001457a407f800a01fa1c9c0051f990a4e0028292870f00143534275800a09d21bbc00511d90d7e00289608697001444c4327800a1c5a135c00504d5029e00280a6805f0014017424f800a109a10fc48316610836271858a82f70cfc39c41518626412a04bc097165505160b480e51151028e42984ac814308344a6824f0b15026e04d8b2b0abe2cba04dc565012f15845ae4061800a13540ff805d89aa31da013c09b012d008e7bf85970622087c09981508037135431784fa800b00142f8800504f2008c02e801b079e009c3b18818804f104c23e802680470e1c00dc0610046006c3fd80a1014603c41af4061800a018402e82e903d9028e24584770fe1028624187ee812b35042d28c1680bf13446654025850217341928ea70e961d3478386ab0d1e193415f4005804a025402f8025000a028420987fb0fee120c23b87ef1a421fc2050c027004a0284013848908fa11c469740a18912214202fc00507ae1fdc209817a804b025400280251a4e18cc76a85d900be1ff420982eb0145017e05080251a4e18cc76a85db0696176404a800506ee018402f817b08261ebc3f8832501fe38a471c852d1c7500960a280250ead0b466b981131ac50516168805d079e0e5c0128095082605140bdcef105d605ea168c025012a00141bb87fb1a4e0bac16887fd0f221ebc3198c99188a1fc40cb8326804b00941c3c41307b100961c38483000a00943fa87ef0fda0f64098803d0ad21de21c3c387072600142b287ec872701741e743878a8e13fc25387350e1a0e1c28c85650ace065c3bd826f1a65024e31c8092812b017c02e869901290dde1bb806100ba07b413787770ad21f621bbc393004e0ddc3f483df09121f9a1efc5d50c5606dc1758d4101450dde1bb87df19321f9c1c983d98912009a1bbc3770727104c3eb4377804e130c31b846f0fcd0d261428283130d0ca61cb8ed50c0e3152193c0ff0d990be63198c4485eb177c22f42cd95163a1c0ae429f8c0a163212fc63b0b190946018822c849701b40398de6848712dc2234241884e0f8a118cbe50db5086e2fd821a844318bc82d421b8b6a08462198431005d07fe3178d531a7e13ea0ddc23301663aec32941958ade0f7c450416388fe11ec499412b88e611fc4a540fb9c16001a064c34705260c2204dc44b052a11c45ab4097852a2d1c2438bd680f3128c42b8eb7088501967e18fc6807f182432b403187e600dc01888fb007b18240c74031806200dc03283f3032a032418a803f1586183c03c809701c600f204bcbed04e21abc33081691e0501e65f6812b0c1210d4075905701361aa43578a651dae3df433085e7012d00fe01f803707e601943048bf50abe063c5f7403f807e04ac1f98037062a2a9c2b08ad0807f03240b180eb086a06540b6803700ca0fcc18a8609048619ec33b86611d9a1bbc76b8f7d0daa3b741aa831f03763bac65684bb007e284c03c80fa807f08c401f8a6c8377415c55d4163832a00dc03283f301920c540dd8bb302c62aaa0fdc5c90982186a0ddc195006e01941f980c9037607ec0ff42058aca2e020ffc28301ca058c773832114b907ee0dd8195006e01941f980c903f6058c2438b5083f7180c306860f0636179c610877d073203c482380d283770c541f980370c1e06ec2438a96837738ac31241a5840a0d520b1c0e502c50656304818f006e0fcc18c8b1b0abe2c820c1c1831372275a064c3f30191060e243847d136503260188065063600dc18a83190c1e21fc4f989ad13d6267c0b6812b0192060c33c86f50c8a3bac0718c2113b9060e01b831b00620c644d6887f13e605b4064870709e1032618d8319006212ec304803700ca27ac4f984c113fe177c290831f10fe26b40b68c8106360c544cf887f02561afc37a82f905f6164c064849882c73b3c726409b9dba3b7c1f7403f883e3bac48e843b08f212fc2ac83ed0a2e00fc1bb40978f4a0f6c64d831f18122fb464b8fae807b30845de40378916122404d8183050600dc01880650632183c1078195034a2b7458388ab0fc238ac0958af9083e025c50f827108121aa43578ed71efa1984338891d092a0be40a6843b07ee058c19480ad0079025e18c806500622c1c3078e2b15f2107c0c18027013600dc04b8b0f0b860a0c13886a90b2a13f465341a5832a00c40c180650c1e06940fd812b037507ee04d8037030609c43578671032a00c4032860f117623a471588d5083e097c21d41a5813600dc0c182710d523df476b8195050600c4307860905f20fbc1ed831f03f6069445d888f11ee38ac2f3852111aa12ec77541fb832a00c4032860f03772d2c71584831759069604d8037030609c43548f7d05060be418f83db14da1abc3308ed7032a00c43078609029a06ec71581a507e2247424b821b177d06ee5ac85df0a4212ec24b855916a9069604d8037030609c43548f7d05060be418f83db1dae00c430786091c56)) (q (ReplayFast.packedGroup 6 0x204095410585ae33240048ec306fa041465b416385ae32ec16b800902c611fc23481f51fe2158c49841f5834217f469c8cc900a6140c2dc85e3084e00ac2168fec82c70b5c69c8f9f00120d740c283471992014c28185b90a1e149423f811f0a9e1c444ac846902c60e847618e6306fa0dcc6d88015088e0b1c1d88e671fe224c40fa8e7883af158c13141d38b1a074c29f418585b2075c0c28b3b0ac624ba0ebc01105ad061631d85eb186609e42bd857d030a0f7c1ec84191069061616b85eb06ba09e4619856b1a7206bc16c80090bda11a40eb8185136a2a4451683c51691058e6dc816285b30b5c00882d71a72332402985eb0b7210cc1888cd7186615ec16c83a112f207541d2821488670b5c69c81af04f210cc7f88563025510ce16b800903ad0b1e25983b483af140c2f1853b1a72332402985b907420e9441e81d7058e30121bfc2cf04490d2e239847f17490b6e31c84fa85af0b5c04d847f1e410b5e2a6809a858b157c2ba42afa06a3fda004c009055e025c28c42af8012087c2e540b181620b6a13dc34b010509163fc81e8843f178404b809883b30dd404b84e281df10bc2c740978686160467940818ad22d8a03dc1af0e85011e0d081b1005d00260ec84130012011c0ec84b7012e01ec20c808104de00f464e4097803a0e7410f809680f700240ec8047082203bc81e82d720720684127827b005e305c31c8411048a38d420c8b0501a20abc80983050b1a0c7403d8130855f3f9478a831d02610916103813b048a1632134c269172e15a44b9427b8b72140c22b8432843f40f42dc851d0b5e16a42d182ae808f00240ec8639031e00240ec8047036218e410f858d04f6104420c82d70b72179c1bf810300d6029c218849f1982147459b82c50f0d087e208845a808f00240ec902d0c7212c481d8047043e16340f48411205d09ee7f882698ac2158c409421f84d209ec10f81d885af30cc16b82570aa90dfe2f385ac83b318a42e58009024a00740d0824f072e0764749837f0889076631485cb001207641cb86168c5300242e78625995e09bc01e81ab11fa08b22fbcc410bed185e25883cf03c6147425883cf0b46410230ac47b08d22dba29ecf1f04c5073e2f2857d039e14f22e7c96708f6253a2e5c009034217ac41a8295207a40e4127858f005d03be0d082df050e06bc749851f0562141407790528b5b0df422f458f8bce41122c1c1691071127680e8c3286ff033c078804f012d0d667d88662859f012c114424d84d60db204bc4b10a3e0e7421840098b06163c04b82cf001217ac209824d093a152c2d6424d896e18e421183671846156c42083a3049a03c41bf84d706b219ac60245ad96b611cc5ed459588ee120c5d240978b1e104c2ca85ad0a96025a2d6c0090b2a2d6c23f8bc08b2b153400485470aca2cb22c9c54d19b916462b08b8e8b1f160c2b7c4890add16262b58cf28b07151c00485650abe2e5a2bccecb200915de2b3855f12e515be5c2856117f915662b08b188aaf15a45b845238966184219bc31106623f3a167c2cf0a460cdc2aacc33080a1382291c2cf05af0b8c13c825f010610140628413014e09547f342cf9866155416784631fc50b3e2f58c330aaa0b3c2918294859f0b8c11c8279066e155c21185e7080a029c0608aff03da0b5c1678d7114dd155e29188348aab0b8c13c86e10105101e1d384070493109425a82488a7715ec29d4553833216222a1c8671bc514de04f84e68a4f02ec7d04523866e1462290c5bb0b6a18042214519881e138a1c9c17f17290cf67ea8bb6860b0cf405340ef81de0e4a16acb4308d22ce210fc411014d035654984428013073429f80d50afa0d7c00480290bd614647fb8a710ac211fc10f40d5839a14fc0048029151215e428c8f8b0af6108c2dd81cd074a17ec16a8c3d060a01fc06a9047088d146621185e508b113f6303858c89e315ec2be84e18832029a268c3670746156a249c12d03d10b567928f5908b63dea157c2d507c504060298f7a8053073408080290afa138a004c5eb09e2002427e8493055e138423984a2855f07342f282ae89270a6427e84d10bd6085425b84930a23305c286c44101ba3d6a27ec41309a101162af88da805315ec29f400985c609e411c89491c6e011417181cd0bca3f2c0048029037113c60e685790a7d138e20b80a6855f0a1c16f82ae89c326d42a689e289a311dc2448f1685070a0c0cb87cc899f12142a68f60805300a41479014855f0abc1698f0b1e123f9a266c4c71a2d132e650840b1af5132614683311ce6241a22bc66b1fc90e4e076802e80c312cc03042d78b7617ec7928700855f0f4c0d680df06260a342f281cd05ae0abc22b902880130a1c0048393019e0b5a1c9c3930f69035606a8f4c83ef05cc0fb44c585023de20e0c4230382308a260c63910c1099e07f8266848303fc26387a2830b090445b411f823e285c08f818514ed047e08f8321156228c225fc6f3093112b62118446841b083429044a3938211dc4da449d96be11dc5a1449588ee2c9a110c343044107fe2ea81ff1795124e2d7902a859b0dd41664241917e11a445c402389aa008a002c0050481123e0028da68437001410d4211800a08420ffc00503fd08c6002823085ab001416a4479800a15da064c0050191118e0028d3e8473001411c445b800a) (ReplayFast.packedGroup 6 0x2d942378b6282cf10846f2415186960b5205cc0b917a612145a140b988e6026a00ac42520160e9a009c015002611dc2458483091229445178a4514c612dc51d8e2b0aca29a2009c015000a120c24480b900262bf446d8bbb02d22a1c18f83250e722f32009c0b90912122c00a85c7000a05442f7873f0d0e004c1968167117a07b45b04167865a12dc2e380050bde1cfc3438e2b0402159447c81ed1821004e2e380050bde1cd435588f316aa32e41318b8912ce15940098bfc82a300545708b11096e2bbc7158da2817312242418477002a171c0028b0317aa2e9c14284b70b7617bc55787350e7e1aac34388e702d232e4661826302a22f9a00ac015090602e42b08a328173122424580150172059c0da84b71c5606120dac561146d059e244848b08ee28b47198a4c8173005401fc55f1e61005601f80150906158c2b08938807f00542458489007e259c25b80b91c56038205cc477091602e4065c561164d02e600a8489007e38cc4b3403f928a00563128005007e171c2f7873f0d0e005405c848311ae05a45438cc3063e157c2ca8739178d00fe00a848315f5005605c8015007d02e605c85610a1502e6244848b007e3d2400985611651004e0da8397002500fe2e38005090600fc2f787350d5615844618cb9138900fe165848b08ee171c00285eb096e17bc39a86ab017200fc6118e2b01c63b740b3403f807e128c65c88b88173171c00285ef0e6a1aac05c8c2301c6157c76e80ca8173171c2f787350d56157c05c42cb8912171c00285ef0e6a1aac2b089c91972231a15fc55f0b290a162e385ef0e661acc1428321057e045c54340938bf612cc04942b38a060eba145c275044908061008b9c84d318b45594247848e0742126c56115cd092e2b28b748173278c65c88e4802b0c6c2dd8639096e04c4559904b068e3d5c00a401386360a2c05c84490b62004a124c06f049509162ec82ca830316f40c04129807204a211dc627033508ce11981691d920e6a119c8ad02de23ba113c639156508064658a3b03db05a466141e79b6608b20e5c24907ca215c20341a9901e069c18d892b04de249c122419d8bc6108c7f641718bc6108c11a8c28810312dc105406789123f5a025c28505f900fe1cb8cae800b0024134803f025e001201bc397096100160408269082600fc20b840f000a0c641d2824c800b0204207841704d209bc01f80670b7600242f58625009605c40d4819d049e072c301860f006e00142218ecb01a60e942f441cb84d2020401f826f0096105c207837f074a04ea0e3c2330ca505c60f3838504aa089c0e8801f0e29012e1348081007e189420b826f00ce16ec00485eb0b1a13f481085ff0c5a072c1d8837f0352093c002838508863b2c17780d303da17a41e6877c800b03c40178391000900fe1348081082e0804025803f20ca0c6413782cf07624092025c31b056500fe004820104d2020420b85eb02e2012c0e3803f0afa14620e3c41704de0f141ec837e82e309bc0b881e7007e071c11d889505de07ba100c08104d2105c137831506fe080428c42b384de069c116892b0b7a0f546d982b28397079c1c2822480cf020420b82690c4a019a097c26f063604bc49540c7912a07a2033c0810826019c063412f870a069c1224067810209a4209826f0bd6030c01b85e307620dfc0e5859d0b5616bc2169027084e019c698812e83973a6424781ca87b3249c29f43c584de08b4114819d20490ec600f819d20c50b3e18c82cf04d90e96316827507da1632126c24d20c90e8e485896886070bbc1814373881e049c27143719d4614720aec3ed02b90cf64e6833c861f3cdc5e142d9881e116a063c0c70a8e29aa16bc84b079d09a6040841304d10a4e606855f182909a62448966849b404c126425f8aee30320c3c27903de07b40c3825504bd093631d81770499082e2f18423046a3082101caf306422aa20e5c53f039614620fac1f51222157c48941f58ac6159c534410d89fa0434231837083ab12ec49041d38bc63402040c1d30c4a020404d41d381c202060ea80810c72063c0e9408181021894242859283ab02042a5826883a7152c2a680810b22302a0b3c561136102060b38011010106162b08a288103020404d416781020382095c24918790386070892d0ac224d2070c5630ad22cba06ecc2301ba1342040c12b010218e413784f10b1902060958011025603840d3812b01c20c6c040828b02ce17f41448013099e16ec25641678256038418d826f125608b44938163808207a2070c4cf02ce04ac0b180810bc60614070812b0352067404084230bc609bc1ae80090bd60bbc0e9802b1fd9074e21185e3062a17f42dd8293061e3f9c7f482030f623e2c53740e18bc606140d48423062a09bc1ae800901c213f423c829307460f8c0688308830b0c54137822d112a07bc10586070a4d059e267854d02560d74004816307f609bc2f5803702e2065c2428b0d14c223bc60089ef157e3ffc0b38cd1027e1ab20b8c225124e079a0b1c12b20ca15ec040817106ba058c273819d0352093c74c84ce82c741942bd8d790176106a095c945025618e469c84f103a504ae2428966820f075429f410589ba3f72040c2d700220b5c69c81af030a17ac16b835d02c634e40cb8009020a2b6c5a0863903a615ac0408b3f1456041c4d9408188e6)))) (q (q (ReplayFast.packedGroup 6 0x7de0d784b70b76159406e8009018e00dc3e787350e7e1aac35f86870abe25141318aef1196089c1388aa4835f00ec2b281af0abe3cf45b441af81ba15940d780370abe2e745b480970bc211fc3b9809b082a029a0d7c56501ba00243e787350d261aac2af826316d206b6465819381d60a8c28b8f4282c71ad4355851307a1037600980c781ba0d7406380dd075a06ba063c037018e25120a7c67902d603940c9814e81bb037401b856f000a03740b184890569058e0b1823905c61f3c39a86ab007615942af81ac82c712242b283d501bb104c01b81630f6a07dc13682d908260372136c16305c600243da803701ea09b43af8e1484db058c3da81f705c6002413680f51cc2154c70a426d82c607dc3da836683ef09e4171863d04da0c6450e81f707620c321b3c5670aca24020b1c163035e13c4832416384f206bc1368d7908260e140b1434d8c7a408420c841107e6166427a836c8663143422143298a1e0f6a00ac4b500290bae2dd8f9285d301f419442d580761c02165c34f0b05031e136838504f2031c6bc41af806e2512034c48900d105de0608fa082b3258c0ac40379a720ba401b82cb02ee087c0d7417785d200dc0bb82cb8c4a0b2a0bbc2e9006e06bc01d831b02ee0b542b08b7908e62cca16acbe708e62d820bbc03b035e0ba401b831b069a18e425b8177000a1f3c39a873b0e661cfc35586bf0cba3a2c343837b06ce0e2416a82eb066211cc546438995de0bac552436785d200dc01d81af06360dec00287cf0e7619741a684b70b72089c070847306ce2dd21bdc03b035e05dc00287cf0e6a1ccc745873f0d0e1afc35582e9006e0c6c2dc84b70ad215841318389044e04ac1bd8473152a2b842668b4e86f70dec126438981c211cc4ad41f195de232c5c481f115490cc619888c504e2271a1bdc8e704e20cc216ac56105aa09321b3c563127614cc4a14331953a158455742eb9a2e14c4807424d849a2c0a145c18105150ba631281d38b9e104c15740b19e2202c20bbc1af05d6074c17481af082e05dc43442eb867220120e9c41305d107360e681d28397108c2c7807f873a0e5403f412b825630f47ac837b03950b667fa856905b10b2e165896685d309e40d782eb100a0ba4650833909ea020a18dcc2306ce108c2c780f0861b0cc480b42eb85c606ba174c63b15fe3e8216fc4df19410b662458494856300ec1864289891624da108c6ab0a0d04ee202813a8393137c4b641af802612c469c880504f2049c0d081d1092506b613188cb197228ea08fc15b023e0eac1d141a9885e177c7fe8ed2834f18e4174419f8916120c59f412f825e255a0c8c6d9032103b6076895c832306343e941818bf2064405040df81be2e2a097c5670aad03b6244847712a9037e2328b7680d311dc5ea403b807601a42fe8313051203b406f82df039a338c77d8743019e067c0d6818104220e22076c2b106ba00ea034c1a9007501962158ed2807701a407680651df200ea079cbdf178a11945ff40ed9f7200ee034803b0942069c18d83c480d301a416f812e80d30bac034407b978a11f45ff406980761282028ce8d1e36162a01dc0510076037c0094051928a3a4c4a281af07b20b7c5f9805100d20a1c1e9803b00f617dc079407b928a06bc1ec82df17e6014407684310a3d01a64a28e9307b20a1c4a2807b0c0616f42f086d9035e0b7c5f9805103920e341d082d900d210d216cc2d903dd0e362de805101da10f421885b485a703ec70441c98bc20d0c0e482d285630e3415843218642282c43143d58ace24fa17ec3d505fa05bc47a438d8c4a00ec009806505d60e341edcf3f18310e36009838b9e7e303a0acc15916f90e260068f6485fb0f5445942b180ca0bac01d838880ab015418442ab8556048408b8d768557362c08c8e1e8223045471d407580ea04446aa406580ca0aac0d7851f0b620ac2155c659071907ae20c8c9080cb0bf403282ab07160f6c0d0812d03d50f6e1c5812d00760194189831b07b6104c4848179068e36840908e5287b7196403282fd05560e2c028838d03422bfc03581ea871b00ec032831b07b50e2e03282ab09620c6c01d865907b50bf6032860905fa00ec18d8cbb07b50cae1c5832b064a29e21c5ca03064628621c4c01309410c865628b150642299a0adc15b14a50a862e6861905421d320adc15b0656281c53e42ad96a63464654424787160e245e2406580ca069c1e2406580ca1d144a241eb83de091c0f54065807601940d783da80ef22845548077123d019601d82ad002616c428f806487130e241c68b9287170e2c1c68b6a87b7004c03243d98076004a1eac16b02d22c4a109ce691cda084c6f943c584de316a18bc63507b90ba62fd8522807700ec209803b062e0ba44bc841702ed0ad62b28b8c821b251c2b18b9a80770ba47f1803b062e0ad201dc2e900760ba418b8c1d04f218ec086439b8e1235d41cd434b9ff212044a842b59a8e0ad2013c027052a0d2a15acead05690ebe0b983ec874b02740bb439b8e12352a0fbc63d03ed0d2e243847517ad0bf62eb82eb07b901862f0806080ff10c403f86b685ab2b5c2998aec802b109400a837b095d0b3e2f084bc84e30f6c226827085971214070401b8966006a142c42b0bbe3422100cb8908de2dd20f6cec117f904160828ea6836b104c23f809a830b) (q (ReplayFast.packedGroup 6 0xb672d8e59077a364a010c33701d50056209872100d612cc02f84a909aa01ac02f87211b3612cc25484d310be16e40d385fb03de18e400a8c65005e00b401580210a0a40f41da80a9207614741898301191210e422d858d06be15f42f485f303c60892017c06b0966017c39084a909a6366c42f85b9034e07bc31c803b034200f422d858d06be09b412a80d700ee00bc00e81331d8640ec18e839b03c6020a017c1a1008e040401740d7a072048c09540778b7201ac0d3803d01c1005603580150b72069c31c803d1dee1282023c4b10a3a1414023405f884a0df200ac077002a00dc2f5806b096614742d185050706011c06b841300be085203bc0370a3600540358113082601da089c0370a3600542f585b900d6069c1888013051a0d44084c413042901de761837d188e0b1a00ac06b084a315c0358037002a0e5403b812b00d501de099804680d7049c0cf8d4300ee104c0f7863900d602547618ed50bb60424089406b80d607bc31c803b03d506c66f78deb08aa376a0cfc1270c7230fa093c1b1033e07c401d841300d607bc07a80e703f2049c42e81211cca381c2488dfc83f3067c01d80e701ea07c403b841300d607bc6b78113024e39942488d6083e31c840cf803b00ee01ac0f7863903e2218407a80e71ad907c6390819f007601ac0f786390242218407a80e71c09067e01b81ab033d07ae43080f4836301ac0f784c0833f104c31c81ef00d607e427d4127976612045a84085a036147a03bc41303d6355a035c41300d6136c09384e080d73d440d0803b03de16e431c84d70c4a07cc157858d083213cc193828b00d603bc09b8305115e07c2035cd430c4a128431c82af0b1a1064193856b09b2189404284f3034207cc01d84bb03de16e401b8005002606c466b806b027234d40cf8b1f00ee0a24109829702320bca157c4d708b501de03b8381153107e625b82ae83df13d439081ef0b7218e427c838d03f21dfc2c641ef86c218e42098411083207bc648838906c616341ce8409030d0e766508cc11c6e161a1b0c41108320d8464280a687271724687435b863a2ad20f7c1ef0f8e09e40f7c38906b612c409681ee86b70d6c1b0838d8b72069c31c841109ee0a2a1c4c41902e90e061c08df5078235721c0c3bf0796356a182c3051e29081e0c481f383e6081a1bdc5e30ffe06721b3c4df1d7106e60168021037104466d781111ca906065dd856116c9014613983190672132c2f080970f6601440c0435784f6240c3648e70865b240c729431788163af2186c48d1d210b66002827a85a700ec07842d198fa31ec30842cb80762762161c1ab006d0a2e1f3861084f72e642b08c1280a318ec04b84cb014201440c487b306ee35e213ac403014d03ee01d83ea80eb01d407d82d2803f007c44d4271891a1392136c327083213a2134c5cd057a4004774425985020c9477340cb81962d1211ec02717a2030a06fc0df16d5062e0c5823c8473016c03983f51ea908c63078e2082d720e4165816b161d046608b81191b2507ce7c381f2844f089c1dd83c91b1d04762f18234822721741188113023a35ca118c85d0b66358a113ce5707863632112cad910ba23440b482d083ef0b8c0fb421f8bb60c5a100c56d04c507de04b8279067209ec65041ed82d2238a0dac51d0a3e014c11840fb800e03ec10b8e0e835f18ec24e418587020fa20c0c3770451053e30a8184827f013c0dc413189063e6a091c133005d03ae01d80ea820b171c26280ae81d700141f58565015e065c2af8d4514750376027870b01e102be01d8037035e07b40758b851e4e07b401b81af139602bc5ca80dd01d62e1423d8b67084617842dd894500620602057c0dd0012031c01b81af03da2bac46480eb170a05b43e780af0e6a2a8c1468123029e2502075c03b006e06bc0f689cb01ba07b401b81af01d6087c5ca40eb818e00dc0d781ed15d623240758a3900121f3c1008aa3020a2dc42348b670b7612dc1134105806e03ac51c80090f9e080455185fd0e7e1a1c39a86ab03ee0a8c0828941006204c40da8b66820b08640b4835681d7041419280e301d607dc5b38b71187a2df426382c3027e2482082cedd0d521aac74586d10c7204120fbc0e301d6308c5b341ed807600dc0d781f7044a15840f642258ac207dc11285fd035e00dc5ee894508d20c540988bc2844b00dc06e8225043e05fa112c5c10ac203741128009035e00dc2f789f911f208045634225835e031c01b8b1884031cd439f86ab0d7e1a1c13841f7807607dc12c80c70026179c10084230b7606bc01b8561128a23e4018826917fa09b41c9818186ea18b413a82e5044a060411c8f7284db05b400280af158e0a340914269800a16ec1968c23096e304407182271d2e2b1a12cc1af006e27e2100c201035e00dc5354201835e00dc2b081b5178507de0638037035e15620f8c031063906be01d80dd03e20a340fb81af0b76159400480c7006e157c4a28b8915de232c18a8123173a09a47b984b5040208e619f85f50bfa15e409b412382da0c542e087cf0ca237fc39a831f04b219e467c822d0246265a0f8c1f7035e16ec2b280dd006e157c0f88945173a18b42f0823916ea108c0188375051508e62378b8883e3157c0fb856501ba002406387cf0e7e1a1c0f84227844e25120fbc1f70aca03742af821f1739) (ReplayFast.packedGroup 6 0x1aac0378071007601d46d6804b0f1101d601d80230f161eac06b83d08063098c6d687d08047024c0118075006200ec3b7403180ea008c018808300de01b40b480e5028e19ec7668cb91df21dc203ac09d007600c40418169014200bc03a8ef90cc21e2436a8cc31a4e1e9a050c03102d20274041806f00da03940a3867b0cc23b3436a8cb90546028410c8fa881433be43db409d813a00c4041806f00da05a40728567028e19ec7668cb91df200543dd409d8076020c6a1879b082611d43c94031804602743aa40238176008c050806f00e601b408188370eda1fac018881d083e05a425f4031810602dc08188450c6a1db40118837019201bc039806d096e00c44168421093212fc37e81650cfe053407180d8820702dc08188030ac220fa081c02302061c7c33a810d002a157c08cc561100d043603780731066247424d8497102e209c25d80530381040e041807300e2005408c88490197159440640b7816e1db43b480230eca01bc0398bcf0df2197c0418071023102de0508023010601bc039806d016e20dc3f5899d02da19dc25f8ed7083e108424b881d105a12ec71640b78046020c03780730126267433b8ed7179e20cc2af803d105d024e05087e50142040a011c0830c66024c05d80b70faa0c540418023108a0b9440e8465036e20b2011c0b701261f5418a80830192008a05dcd27010502de05b803b0eb202ec06580e90ec1032e05b803b01961d6205bc2f1025602da065cf45017502de05b806f00da032c01d801b005e3b6c0c040cb812601bc036881d01961b14330884f0219032e0498dad021902de05b806f00e2267433b8f7d1b5a0bec18f80930106032c086c03b0f4d032e01d836708e21e6a05bc0a100de01b43ae803b0f1e36b43628661109e1f747a2814c8127028403780710196043405b87d10fca0c8c61b86c50cc2267441f8093028a098a05bc0cb0106028403780710236049c08e87c10f1e0bec17b82e1016d04760378071186e0472093c0cb023636b408ec5610f85046e041807300e21b0c32f81199b6a0f5c405410d80de01cc038875b0ed20434361865f0abe36d43b3880b1a7230bc0cb8db70eb10436050806f00e21d6c61b875c81970c5404180c9021a18cc1d484b3096a20fc40b84650195043604185610abe00f440341078fca040e2b087da81b312dc1218c1711fa3a4427d8429049103360748180819706dc41340b78f5a0c8c3d540a7814e01bc038836f1c920ddc05b82c90a11032678c80cc81771b046d640a18be2020a04ec5630ed1020e408856110a9020619983a51a0901d64ce8758806300c402a8ab50489017e1fb8de90615015603a835d00ea014c1058607036e06741bd80d900aa0e6480c8423023a30f41298081072200c42738eaf0106044c00982fd00bd020e02a805300ea094c0408423023a30f429b88b109ce3abc7c5820b0c0e35e40838c5c80eb020c03a82cd013a1462041c075006209cc20b8c330f7e0dfa03acc9900a601541cb807480bf0324184832c80ab00ec61484230106013c07880cf00be014c3be8607036e156c13782a502e232bc6d9838f070a044c0bc823508c2177c02a834706ae03ac11983fb1ca5017e3be826f1852020c303805302e236cc20b838f059a017a041c26f0062079c614407f80a601d6009879e80a7108c2f380a100fe01d40418053019616a405d8520819701d42dd80a100fe020c2f38423031a064465b81030871020e3be8c290c02013c35b80cb0846020c65b41019a4a078c0fe40cb8076070a03ac07f00ea0402041c10305a501fe04181ab0196040c03f84b0819702840418d370d6d01d603a8c210846035405dc03b01de03c2050c5b10176336c06580bb0141032e06582a5020302bc3cf40cb985202ee47e828706360a3c146803104560a4423c826f07220d9411440a18efa01d630384ea808f0464065400d8bc218b41ba835d08b61634006851d0962011c2d88103024e410a006c1010c5a0dd422d80bb018216340d08ef70bf216e405081f3021a0a3419f8f2b036a25c426f851b001a399403a410d8bf2072c08d4075806e043403a856112e9046e08d81d906fa0bd208dc5e106ea116c31687210236040405d80a103ee17e4081807f0265046e26f8543023502862f085f90b7200c41288ab503460e3c28d81b5051a0282099c62d007617e425c835a824f0c5c1b8412181d629aa076c7bd06d9032e6be81211c4502a609380f480d3104c054406780d204d409980cb00ce0a541cb85eb0ac632bc076406980d2032e2458413019504d623b855f049504ce7f982bf0bd6005406140cb88ee032a093c4230469048e02982d4822700ec177410186ea025c05340e1801217ba06bc197006d00b6113802c80ab183c02a407b94d601ea05ec3b7069502a600a809a8147365461040838bfe063a03bc09b0c4a0382035c0090f9d01861fe8ea680bf087409d858c80bb18ec0c7403d83560be2017c2630ac22722015c197015d006e26a8cd50035008e2598c868037006c03084d5096607fc017802b005e00ec011857f04ae0fb41c380bd060500ae01d802309aa12cc02e85a5095212ac3318345014a00aa017c03b09aa18bc2598d530b3216942bf84a9095600ae331813500560f92011c4d50c5e008c00d83f102e64124053402389aa008c25984010145))) (q (q (ReplayFast.packedGroup 6 0xf64048d448063014c033400f801e349c5e2400f807600fc00b87350d561a4c007803d006201140c98262808b157c0074031806200f4007855f1e3900f60078045001a00c401f80170e7e1a1c294818102da0d5418f873d0cfa32fc167400f8062003c1878a710062003c23d8f4a801f00340074031807e025c04c803d0bc200fc2ea8030807f0034009403d8bbe17541b98b40806f15940a780de801b00f4318818f007a005401e800d006e023428c8a88807b07dc0268121007e031c01d85f900ce177c01e403f807e0154033404d882600fe01f831904e641940358405009a01943d983f3083202bc1b28f3a80cb00fc0358084809b18c419a83de807f18c4026803f06220cd4057827906d60ebc1a6403f809a019426d803f0b020d7a032c1f7009a18c403283af069a32542cc406580ca013431884fa80cb01340fb806501d612dc0a8406588320b32026c1f701d617ac01d85f9055a02e42ef8086807f09ac1a6403d8846020a01bc03709be019a01bc03d194203ac01b8005015e065c6a2803f14d100f665080eb006e00ec4fc40378b7218c401d806705be0724378828509be150c01b8cdf03160192019c0f903f5008e6938023002a326480f4023804618cc62281df1d35008e77c86330b1a101401e8015188a0f5c64c85f11daa3a6c69381e30b461474026820720263ed42c3884b021605f41178fa10bd6143c1db82ab008e1544388868d12b21a8c01180330d42378408a8d58806706c46f587511bd9008e2a8868d0d4600cc0118d851b0e09840ed40238d46055435080ad1b3e08e46ce401d96e615845f1401b9cfa13bc72a400d8c5a008c1cb8395001a168c00e801b1c6a0de430e8c32803b147c00a81e102ed006e0068015011a008c2d1851f0bc217542ee85a50c5a30cc0c382790c3e006c1f780ec801b008c00a803b0b72023c006801d07c20234166827d01820684706840d0a3606a2047c023002a0e5c76c802680473d6466480151c7a023c00682cd012212c40608022812330a4047cc330afe38f4664808f06720fcc06084b10a3a16bc22280239db2008c0c3408f9c7a18b400a820c811b029419d85810e4d005e00b8029802a104c245809a802f019c04680e10b8600243e780170912300a00bc08d039a023c029800901c2170c3e78017090a026c014825e802f005c600408f80121f3c098408d812e00340468091030211fc0474091801a025c242808f8a32026a046c03b00a600342fc80e10b7e021e2118083015d02161f79064810716ec0c68123027e111200ec6310bbe0c44197833503920d0409b8e010039000e0018cee80eb000c332407380063ce2038c40b0c4213a2037c56314b501b63098d2700a101ae316858104ca1632031cbeb08f62ec202fc0050bde1cd43558fab1572158454f4051970615845fb404f91ba31ba025c53903a100c600a879e803b04e409b801d00bd008e0f18731002a006c28e83cf1a6e009a00dc0150552007c02780f5049e1cc428d801b0b42117c11e401b855203d421f851b002a013c07885bb054a034c00d8397004d006e1cb851b0b76178c07782eb02260a9c0d740038006032c2af8003804600c41a780130036000c42c806b0e6a19e44248015107e26743b4401b8006008c018834f0026006c38d873700d6038442685c30096202a00dc02300620d3c00980030036202c08c804b804600c41a780130bca0014039806d00e216e42818d39039e01442fe828d009606147358df704462892028c023000a01cc0388c7f0e4239aa025c5fb0a0602146648d390b72008c018834f00261794002807300e20a3412e86d90436057c1ac81891cd5006e011803100e601c42e18db501c2213439a80150cf221144ce876c8007000c0118031069e003e0098015001a019a001c35d1016000c39a87190d7e00ec0118031069e004c039807110920144280833f0b121572001c02300620d3c00980e10b86019c405801b1ad6000c14685f90046076454482b31d8d000e025802300620d3c00985e1124e000c03183430161000e4938083004600c41a7801301c2170c4058067056e01d4104823f00063a3c2a24003841e003c001808f00de01cc7228e470476071203ac02300620d3c00980e10b86202c03385c5010e0244046808f00de01cc052858500ea391c0558e4e8107008c018834f002603842e1880b00ce17840258189124e3e7c63f894d202e088c05280b1049201d674e85448097008c0028a23004600c41a7801300ce178478887ff0279006e0118031069e004c07085c31016019c00d873902f608840d98139015e3c340534031804600c40418005009601d475087ba8097008c018810701d6157c035885904ee012a03ac023006201ac0048083020e213413b80748107008c00281070c76063c0418c3300da01c47b18a591be1020e01b802280eb17bc2e1880a8097129c4054031820e012c39a803b004601d401880ea80eb046442440318d7e157c19b803080a31f2c3d0404b8076012c31d818f004618ec0288075040e00da03ac023000a01cc0388e6a80a33a541ac404b8e6a1bd433c806f00e601b402580830c7600540a4803b0f1601d418c80510faa2f3c3e482e50f89020e01d87350d7e36b433c806f00da01c43ac814b05f6059418f87b30ede158c01840758eea158c3e8404b8d7e) (ReplayFast.packedGroup 6 0x934192803b103600cc015844301e203440ea804e80db17c431981b700320054011803b00da00bc23889e280db010c036824d17c23da4472406d808601c42388c0080d718cc0db80230086006415b8015007604b4035806d00de01cc7cb802e80e71744021828100ba09345e98be1064a05bc0d2852b1e0d01c62388b0d1ed223ba037c01d181a2fec4fb8b1709860a0407f8cf680db004c00e804300da11c4601406d807e2c3c0178f6911e1006677c801880d70bb40c34019802a006431981b7004601ac2388a4e80d7005400c8633036e15942388a348033008c00c8a60802b104c03586351b2200ec25b80150a2101ae00a8027804e004c0024069877a01da033c3c100ed01961e3807680c7120403b405f877201da02ec47500ed01561d58076805712d4015404b84aa012a007c00f178d014e2288e3a805b00b403b404d802e008c4a240439a4e00a201ec3cf009900e61eb8029802e18940044005800a0e2a013c00504f500860028328802f001425040138a9201da004c79f000b02bc002803b005200540dc80090042134403b847300a500262098005800a00a44a24005804200e40458005002e1cd43558009032e00842f583970a36004c14e827f02021adc0134039800a005c39a86ab032e038c151801380520ac2002c005002500a601080050bd602bc0d58054801b10940154005805209e4002863b0102146401e4005807a00140338021185a01f409280cf1a3500164a2800d058600ec0578197000900860e9862500ba008401c8029061d00e623d8043007101760e9862500423c82029c021025d01361cd8076807300842b08b84800b001401089f9007232d406d40218aca01342af8aef00420fe407d80eb015e0a0c00b404d80a6143c2f5804d069e015603f806680a703ac01d80170e6a3ca42b2855f0d261aac0d6826280a312a4015404f874e00aa026c50f1289012615b832b0405010e23f80688083119c03b403f88da01da003c007156500f624580768063121c03b402b805601dc2098030805700ac2458040805700c46a1802b08ea2382015c03d006200fc015804318460122021c02b006200f431a803b008601267f58ef10baa01447b484751495010e2ec84eb015100ae018802b1a8611d4580403f890200c46a18475174100f601d803d08ea278201ecd43006300ec018803f008621d4017806d00a200f44c2829b19322782021c0311df200c4036803f0062014402488e9111a0a04192825904ce038c02180a311c10126018804914aa11c464c8a4a809301447b4803e808b02d4039403f805600c4583847119322c0201ecef9006300c45f5856116f500c601f8031007900fe1d98031806218945bf850f0ac600fa018c1590056004c022855f0062018a022c02b002611ec0188bae80830ecc01ecbf50ac618944b2402b808a0104033803b0056098c2af856313d20174482402b807a0114020800d00a21704015805e807b00f42f382e30991011677c803c8087039407488d28083010c1d9403d807a010402280eb14ae00140824045807a17c45f785f1040900f601e85f10087017477e403d801a010402e8005007a01bc4874041807617c44f580eb13d201740eb8904807f158449e862516f900e60bf84a51729000e32d864100ea000c02c82ba806f02d401ac15700e5001e01a803703c623742dd85bd01ea01343068039045a00fc2db85bb000e104c3f140398b6e00fc2dc85bb0082010c022803918ce1454209807a808b00d4305860d0c0a16ec16880491a9a331c08b8c92808700d42dd8c710092353465e8117191501060968034800f01346338c6b042e001a01fc03f006e00d402685b70b7616f40f1804101ce00e40ee8493009a1834116860b0b7218142db82d118ce31ac63880070a2a085c4b7403f91ba182c30686050072001416840398b7616f407a4037806e00d42cb85b70b7616f42ce80c3009e010c067845e806f16e42db85bb082601dc691839f1a3a00141234035806a019401b804d0c0a105c20184370b1900d601a80650c16167401c82d7095d00e60268065082618142c680371f16019420b815d00ca165c3028417007200fc1f6858a807f020c0324039806e0194209804d0c0a01c42c6403580ca00dc01a803908260b7201cc037006a165c2ce82ff08bd00d601a8065006e0134302858d082e123a01ac59b0b2e01ac2a085b7006a30ec615803f188500d6306859f00ca166c2cb806b0a8200dc0228317060e0edc026860b0b7218142dd85bd0072105c13a822f03d202fc107885700aa194c01a8c6905a2014c0dd4055809a015201cc0370c1a167c032859b0b2e01ac2a08045062e0c1c01c804d0b6e105c1f680851a1a345401f8ce0810b01942098037203e112c03580b3010a33a4673812919d900e601a803910ae31c2042c065076e16e40e3820f1289020e209901f006d01ae026860500ca163412a841704ea00da032c06500ee30e42dc85bb073d01960358076806f00dc03b806500d716e42dd839f089d0116026829e806f16742cb84590b76104c2dc85b7006e0112032c5970b3a01ac22e806480d70134618860d0b6e16ec2de88dd183e033c7db8c89183608b461382170fc602f403440658b6e16ec08480c280ab2374635405398e614b4634404d8b7209bc4a24045867a03ca01fc52d05b1)) (q (ReplayFast.packedGroup 6 0x40028049010601f4020801c800b0034003800b00020012005c06300020034021805d000e024c007807300162eac23e841317b1003e000841300410016021807100160012006c06b0002014400b8a4300ba024c2358a4e8017002c01240078002001c0c1800908260004017800d08fa274a006c471005d001e000805e800b000400788de80070c9476e86a90d563a2c35986d11d4e096c808835306aa002c1ff823702c202d400182c4800301740428001000a00ec25b8014800b104c000c007000a0004060841a800f0014000805d013e01347d0400580520006000800900ca03dc0038005008d0006004800d008609c4032800700020c340028e5f1cba12447214001801200340218271002e000404680a3012a008c02a80131d09001e0218017000200340328009002200b4051801301290006207801b00ba000404085a700fe010c043831300ba000400c8007010201fc05384430132007c06e845b009607a200dc019014e110c068885b001b006c0068027079e0e4471a40278036003401580a70152110400b8f5e803700c4004804309d100060218000802309c4016808d00463a1474180691b7500060288001002213b43704011803601b40048027002200a415540118022006a014c01900ba0f34022401b80ba020400c85a508820004276806d0012407c002801b007e0272000c001014201940148009096e0b6c02e80810b4a01ec62b80d5014a001472d8715012e01e46fa81411ca100a600080a100ca01740048081005216943918c57000a0f340234001802e00e4004803d006e01b400e8001005200cc58280051b5e019c73d4001807601cc0a48a4d17b200bc1a48bd30ba600041c98d491cea026c01a40458116110201ec06d0032017400480810b4a110c220872300ca00141e68110806f01b402e8009003202042d284410886001473d872300a500ce58280328023026401e8565011d002e2b58091002e01440fa8001800200ec100400180ae004402c800b000213fc14085710ae617241928037202203f4057804509761b44396841d08a6016c03e845c8023002c00082810ae215cc02b8ec502c6004202bc0010ada1594037400b8ace00062b68001002e01d2000c01700020a042e480570a5e002c80880610d2a022468884531ed200244724089800201847668f6a80c300040059011064a1b4c0a1400b864a002a02bc32505023b14005c6b50d1e1aac3698cea800315ac000801701220182000c2810ae6172419280ab00ae0004005808905821b34347819b0da61a145428352815715ac05680ab00fa0c9414085710ae6172401b8ec5202214bc07e80af09760114368872d083a1172022c355008a0d4a056c2810ae215cc2e4856b015902be49080451a2102b600b832501221e0c01b8cb28157005c048895680b7159c2b580731ed20244432404582a6011201bc64b0d1e1d4c369861b06aa00dc1a9401189fe0a0419285c900220af413481570d721a3c32e86d30a6a0d4c02d80448153110c053c5a5010501360f2804c80cb0314032406b809a01ac2af8ebe813706f411b82a0806b13fc04d80a703320a042e6803500b2016c16086b90cba144c29a4035816a00d404d40a787fe3a9c3a5874d0d561a3c76e810f2021026e192828104b61e8c490874b0d561932046c073011a07b201ec03d013628f2011c4c70045012600788d8807b00f402440a5807a047a051c03d02d5028601e8320813b00f40ad409b807a0caa04ac03d046500a604a802881330ba40144097807a0652049c1b7005102460df8028811f00f41fd408d807a206a045cd910051021e01e8308810b188c01440839de200a2040ced5005101fe2ed802880fb1764014407b8bae00a203bc03d161d01d601e8b1880e700f41264071807a14a2037c03d15dd01b601e834680cb00f40ba4061807a249202fc53d0826018a02ec6330051013632c80288063027c05284030099008e004805d00622f6200ac0150051003e011818108e2003a011c41300ba003e014800f00be005c77c8a42801f017c01e80290a5201847b48023001d018601480230595017e01d802900be06046a1803d0052349c29489d317560194030806b85ce00a2032c02900be060410f803d005214a46938bab13a601867b48a3e80bf017c00480431755017e6d2802900be002477c8a3e80bf00f4014852902da330c3678e8b00c1014677c80288097012c2c6404f819a00ba026c43b001900f62f88028806700cc02f80651b5500ce6d480671ced009e00c87231f66110a010c47108d6060200cc04d0052181c76a85a5003200a43038ed51a4e175c47e826f037e04ec1c740198882008400c803d112a08c2010c0290c0e3a6a00cc1e30079005e0118028802b008c15c8330801b003400a4011850217340d24009993200a2002c00507ae0022002c021000a00240088016802b00ac0284009802a00641cb8008803300540138625002d005600a80190c6636440368033009e17c42388633008601ac587803b005e0da414084ff00860adc65c85670d52248c3598167196600ac003832080d700ec0178281064a0904659802b0d6a0844221404f80da010c00a82b508e200ce036806b073218cc6c881b70086006400a801d006615945bc40338c6606dc2f8824d006600ec0178f6911c500ce31981b70be2) (ReplayFast.packedGroup 2 0x1c80110076002c20980030086000400b82928007000c23280390012004400e4003800600ec0034003802e0a64002800300720032001c299000a157c01c800e8003005c03b8bfb000e0004001806a802300ec002400b8076002a000c001009d003e0008bc8801b00045e0400b8072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26415 : (runProg 6 (evenMask 217) (s26415,get4 s26415 0) p26415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h69 h78 h79 h84 h99 h102 h104 h108 h116 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4526 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1051,Z5419,Z1051,Z1051⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5842,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3198 126),(R Z7072 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u78 78) u102 102),(R Z4951 u78 78),(R (R (R Z295 u69 69) u78 78) u102 102),(R (R (R Z295 u69 69) u78 78) u102 102)⟩,⟨(R u57 Z1239 57),Z5514,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6172,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3472,(R (R Z7801 u99 99) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z519,(R Z5197 u102 102),Z519,Z519⟩,⟨Z1479,Z5617,Z1479,Z1479⟩,⟨(R u57 Z2518 57),Z6484,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3754⟩,⟨⟨(R u1 Z814 1),(R Z5316 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5730 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2860 120),Z6767,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,Z5437,Z1107,Z1107⟩,⟨(R u57 Z2095 57),Z5964,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,Z7199,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z328 71),(R Z4978 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5535 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2330,(R Z6256 u28 28),Z2330,Z2330⟩,Z3546⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z5236 u102 102),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1554,(R Z5648 u117 117),Z1554,Z1554⟩,⟨(R Z2611 u118 118),(R Z6560 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3809⟩,⟨⟨(R u84 Z894 84),Z5339,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1760 u102 102),Z5753,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2954 121),(R Z6839 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u108 108),Z6020,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,Z7298,Z3319,Z3319⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5001 u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1365 u28 28),(R Z5568 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z6324 u99 99),Z2404,Z2404⟩,Z3593⟩,⟨⟨Z654,(R Z5262 u102 102),Z654,Z654⟩,⟨Z1594,Z5673,Z1594,Z1594⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6652 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3866⟩,⟨⟨(R Z940 u20 20),Z5361,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1827 44),Z5774,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z3019 57),Z6886,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4926 u78 78) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1206 u56 56),Z5488,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6096 u116 116),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3386,(R (R Z7529 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z436,(R Z5021 u78 78),Z436,Z436⟩,⟨Z1424,(R Z5594 u117 117),Z1424,Z1424⟩,⟨Z2444,Z6406,Z2444,Z2444⟩,Z3645⟩,⟨⟨(R u7 Z723 7),Z5287,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1644,(R Z5704 u117 117),Z1644,Z1644⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6732,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4083 u78 78)⟩,⟨⟨(R u84 Z1008 84),Z5382,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z5806,Z1897,Z1897⟩,⟨(R u121 Z3057 121),Z6906,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4534 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5423,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2019 71),Z5852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),Z7083,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4955 u78 78) u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u121 Z1268 121),Z5519,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6200,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3500⟩,⟨⟨(R Z543 u76 76),Z5208,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1496,Z5630,Z1496,Z1496⟩,⟨(R u121 Z2547 121),Z6500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R u65 Z843 65),(R Z5323 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R Z5734 u102 102) u117 117),Z1723,Z1723⟩,⟨(R u120 Z2913 120),(R Z6783 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u118 118),(R Z5443 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2119 121),Z5976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3261,Z7218,Z3261,Z3261⟩⟩,⟨⟨Z334,(R Z4983 u78 78),Z334,Z334⟩,⟨Z1328,(R Z5541 u102 102),Z1328,Z1328⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,Z3563⟩,⟨⟨Z606,Z5245,Z606,Z606⟩,⟨Z1564,(R Z5656 u102 102),Z1564,Z1564⟩,⟨Z2619,Z6572,Z2619,Z2619⟩,Z3830⟩,⟨⟨(R u84 Z902 84),Z5345,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1764 u102 102),Z5759,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2958 121),Z6848,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4679 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z5472,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u108 108),Z6030,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3333,(R Z7333 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z387,(R (R Z5006 u78 78) u102 102),Z387,Z387⟩,⟨Z1373,Z5575,Z1373,Z1373⟩,⟨Z2415,(R Z6344 u116 116),Z2415,Z2415⟩,Z3608⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5267 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u79 79),Z5679,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2669,(R Z6704 u116 116),Z2669,Z2669⟩,Z3881⟩,⟨⟨(R u84 Z948 84),(R Z5366 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,(R Z5779 u117 117),Z1834,Z1834⟩,⟨(R u57 Z3029 57),Z6890,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4391⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4930 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5495 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u44 Z2245 44),Z6118,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3425,(R Z7658 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z456 12),(R Z5029 u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1431 84),(R Z5601 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2452 u79 79),(R Z6422 u99 99),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3663⟩,⟨⟨(R u12 Z770 12),Z5296,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1654,(R (R Z5713 u102 102) u117 117),Z1654,Z1654⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6740,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z4107 u78 78) u117 117)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5391,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5817,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨Z3069,Z6937,Z3069,Z3069⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4547 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1077,(R Z5427 u117 117),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5859 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7119,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4964 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),Z5523,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6224,Z2310,Z2310⟩,Z3506⟩,⟨⟨(R u12 Z548 12),Z5216,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1530 126),(R Z5634 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u54 Z2561 54),Z6512,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3793⟩,⟨⟨(R u65 Z854 65),Z5328,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,(R (R Z5739 u102 102) u117 117),Z1740,Z1740⟩,⟨(R u57 Z2941 57),Z6790,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4266⟩⟩,⟨⟨⟨Z35,Z4630,Z35,Z35⟩,⟨(R u7 Z1132 7),Z5453,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),(R Z7236 u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4987 u78 78) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1338,Z5558,Z1338,Z1338⟩,⟨Z2347,Z6296,Z2347,Z2347⟩,Z3570⟩,⟨⟨Z625,Z5249,Z625,Z625⟩,⟨Z1580,(R Z5661 u102 102),Z1580,Z1580⟩,⟨Z2632,(R Z6596 u116 116),Z2632,Z2632⟩,Z3854⟩,⟨⟨(R u84 Z906 84),(R Z5352 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1789,(R Z5764 u117 117),Z1789,Z1789⟩,⟨(R u121 Z2962 121),(R Z6856 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4326 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4702,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5477 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2198 44),Z6048,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3353,(R (R Z7381 u99 99) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R Z5012 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5582 u117 117),Z1388,Z1388⟩,⟨Z2428,Z6360,Z2428,Z2428⟩,Z3615⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5685,Z1614,Z1614⟩,⟨(R (R Z2692 u20 20) u56 56),Z6715,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3885⟩,⟨⟨Z969,(R Z5372 u102 102),Z969,Z969⟩,⟨Z1871,Z5795,Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z6894 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4941 u78 78) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R Z5504 u117 117),Z1222,Z1222⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6138,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3443,(R (R Z7739 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5037 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1447,(R Z5606 u102 102),Z1447,Z1447⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6440,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z782,Z5302,Z782,Z782⟩,⟨Z1658,(R Z5719 u102 102),Z1658,Z1658⟩,⟨Z2842,(R Z6746 u116 116),Z2842,Z2842⟩,Z4195⟩,⟨⟨Z1023,(R Z5399 u117 117),Z1023,Z1023⟩,⟨(R u54 Z1934 54),(R Z5828 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6980 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u54 Z1089 54),(R Z5432 u102 102),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5871 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7156 u99 99) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4971 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,Z5531,Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),Z6240,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5227,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u126 Z1541 126),(R Z5639 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2584 u58 58),Z6532,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3803⟩,⟨⟨Z882,Z5333,Z882,Z882⟩,⟨Z1753,(R Z5745 u102 102),Z1753,Z1753⟩,⟨(R u121 Z2950 121),Z6815,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4650,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z5458 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2151 44),Z5998,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7258 u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4993 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5562 u117 117),Z1358,Z1358⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6312 u28 28),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,Z3577⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R Z5258 u102 102),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1586,Z5666,Z1586,Z1586⟩,⟨Z2657,(R Z6632 u99 99),Z2657,Z2657⟩,Z3861⟩,⟨⟨Z915,Z5356,Z915,Z915⟩,⟨(R u44 Z1820 44),Z5769,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6867 u99 99) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4719 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,Z5483,Z1182,Z1182⟩,⟨(R (R Z2236 u99 99) u108 108),Z6068,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z5016 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z5588,Z1392,Z1392⟩,⟨Z2433,Z6380,Z2433,Z2433⟩,Z3620⟩,⟨⟨(R u7 Z716 7),Z5280,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5692,Z1637,Z1637⟩,⟨(R u54 Z2729 54),Z6720,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4059 u78 78)⟩,⟨⟨(R u84 Z1001 84),Z5376,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z5801,Z1879,Z1879⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4426 u102 102)⟩⟩,⟨⟨⟨Z268,(R Z4946 u78 78),Z268,Z268⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5510 u102 102),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u44 Z2253 44),Z6160,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3452,(R Z7776 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z5043 u78 78) u117 117),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5610,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),(R Z6456 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3738⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z5312,(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5724 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2856 120),(R Z6757 u99 99),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4206⟩,⟨⟨Z1044,(R Z5404 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5837,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7038,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4527 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1054,(R Z5420 u102 102),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5846,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3199 126),Z7073,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4952 u78 78),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u57 Z1242 57),Z5515,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6176,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3489,(R Z7815 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z535,Z5198,Z535,Z535⟩,⟨Z1484,(R Z5621 u117 117),Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z6488 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),Z5317,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5731 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2868,(R Z6777 u116 116),Z2868,Z2868⟩,Z4229⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5438,Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z5968,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3258,(R Z7200 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4980 u78 78) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5536 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,Z3547⟩,⟨⟨Z599,Z5240,Z599,Z599⟩,⟨Z1557,(R Z5649 u117 117),Z1557,Z1557⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6562 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3823⟩,⟨⟨Z897,(R Z5341 u102 102),Z897,Z897⟩,⟨(R Z1761 u102 102),Z5754,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2955 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),Z5467,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u108 108),(R Z6022 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,(R Z7305 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5002 u78 78) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1366 u28 28),Z5570,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2407,Z6328,Z2407,Z2407⟩,Z3594⟩,⟨⟨Z657,(R Z5263 u102 102),Z657,Z657⟩,⟨Z1597,Z5674,Z1597,Z1597⟩,⟨(R (R Z2664 u99 99) u116 116),Z6664,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3868⟩,⟨⟨(R Z942 u20 20),Z5362,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,(R Z5775 u117 117),Z1828,Z1828⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4379 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4927 u78 78),Z141,Z141⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5490 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2241 u99 99),Z6100,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,(R Z7588 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z5022 u78 78),Z440,Z440⟩,⟨(R u84 Z1425 84),Z5597,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2449 u79 79),Z6408,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3647⟩,⟨⟨(R u7 Z725 7),(R Z5288 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1646,(R Z5708 u102 102),Z1646,Z1646⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6733,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4086 u78 78)⟩,⟨⟨(R u84 Z1010 84),Z5384,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5807 u117 117),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u121 Z3058 121),Z6920,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4535 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5424,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5853 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),Z7084,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4956 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z5520,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6202,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3501⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5209,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1497,Z5631,Z1497,Z1497⟩,⟨(R u121 Z2548 121),Z6504,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R u65 Z845 65),Z5325,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5736 u102 102),Z1724,Z1724⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6784,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),Z5444,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3291 126),(R Z7220 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4984 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1331,Z5549,Z1331,Z1331⟩,⟨Z2344,Z6284,Z2344,Z2344⟩,Z3564⟩,⟨⟨Z609,Z5246,Z609,Z609⟩,⟨Z1566,(R Z5657 u102 102),Z1566,Z1566⟩,⟨Z2620,(R Z6576 u99 99),Z2620,Z2620⟩,Z3833⟩,⟨⟨(R u84 Z903 84),(R Z5348 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z5760,Z1773,Z1773⟩,⟨(R u121 Z2959 121),(R Z6849 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z5473,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨Z3339,(R Z7341 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5008 u78 78) u102 102) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5576,Z1375,Z1375⟩,⟨Z2417,Z6348,Z2417,Z2417⟩,Z3609⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5268,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u79 79),Z5680,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2674,Z6708,Z2674,Z2674⟩,Z3882⟩,⟨⟨(R u84 Z950 84),(R Z5367 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1838 44),(R Z5784 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z3030 57),(R Z6891 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4399⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4937 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u120 Z1217 120),Z5498,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6126,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3427,(R Z7676 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z459,(R Z5031 u78 78),Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z5602 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2453 u79 79),(R Z6424 u99 99),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3665⟩,⟨⟨(R u12 Z771 12),Z5297,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1655,(R Z5715 u102 102),Z1655,Z1655⟩,⟨Z2825,(R Z6741 u99 99),Z2825,Z2825⟩,(R Z4114 u78 78)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5395,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5819 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3071,(R Z6939 u99 99),Z3071,Z3071⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4554,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z5429,Z1079,Z1079⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5864 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3211,(R Z7128 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z314 7),(R Z4965 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z5524,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6226 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5218 u117 117),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u126 Z1533 126),Z5636,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u54 Z2573 54),Z6524,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3795⟩,⟨⟨(R u65 Z856 65),(R Z5329 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,(R Z5741 u102 102),Z1741,Z1741⟩,⟨(R u57 Z2947 57),(R Z6791 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4267⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4635 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z5454 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7250 u28 28) u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4989 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,Z5559,Z1339,Z1339⟩,⟨(R u126 Z2377 126),Z6300,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨Z644,Z5251,Z644,Z644⟩,⟨Z1581,(R Z5662 u102 102),Z1581,Z1581⟩,⟨Z2634,Z6600,Z2634,Z2634⟩,Z3858⟩,⟨⟨Z907,Z5353,Z907,Z907⟩,⟨Z1790,Z5766,Z1790,Z1790⟩,⟨(R u121 Z2963 121),Z6860,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5480,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,Z6052,Z2202,Z2202⟩,⟨Z3357,(R Z7444 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R Z5013 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R Z5583 u117 117),Z1389,Z1389⟩,⟨Z2429,(R Z6364 u28 28),Z2429,Z2429⟩,Z3616⟩,⟨⟨(R u7 Z710 7),Z5277,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5687,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2722 54),Z6716,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3886⟩,⟨⟨(R u84 Z997 84),Z5373,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1873,Z5796,Z1873,Z1873⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4418⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4942 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5505 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2250 44),(R Z6142 u99 99),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3445,(R (R Z7751 u28 28) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5038 u78 78) u117 117),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1461,(R Z5607 u102 102),Z1461,Z1461⟩,⟨(R u104 Z2482 104),(R Z6444 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3733⟩,⟨⟨Z804,(R Z5303 u117 117),Z804,Z804⟩,⟨Z1659,(R Z5720 u102 102),Z1659,Z1659⟩,⟨Z2843,Z6749,Z2843,Z2843⟩,Z4197⟩,⟨⟨Z1025,Z5401,Z1025,Z1025⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R Z3119 u116 116),(R Z7007 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4586,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1095 54),Z5434,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5954,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7176,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4972 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1296,(R Z5532 u102 102),Z1296,Z1296⟩,⟨(R Z2321 u61 61),Z6244,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3524⟩,⟨⟨(R u12 Z557 12),Z5229,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1544 126),Z5641,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2596,(R Z6536 u28 28),Z2596,Z2596⟩,Z3805⟩,⟨⟨(R Z887 u20 20),Z5335,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1754,(R (R Z5748 u102 102) u117 117),Z1754,Z1754⟩,⟨(R u121 Z2951 121),Z6818,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4279⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),(R (R Z5460 u102 102) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6002 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7263 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4995 u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1362 u28 28),Z5564,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,Z3579⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5259 u102 102),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1588,(R Z5668 u117 117),Z1588,Z1588⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6642 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3862⟩,⟨⟨Z917,Z5357,Z917,Z917⟩,⟨Z1821,(R Z5770 u117 117),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4730,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,(R Z5484 u117 117),Z1196,Z1196⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6076 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3382,(R (R Z7472 u99 99) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5017 u78 78) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5589,Z1393,Z1393⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,Z3635⟩,⟨⟨(R u7 Z719 7),(R Z5281 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z5693,Z1638,Z1638⟩,⟨Z2735,(R Z6724 u99 99),Z2735,Z2735⟩,(R Z4067 u78 78)⟩,⟨⟨(R u84 Z1002 84),Z5377,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z5802,Z1885,Z1885⟩,⟨(R u121 Z3048 121),Z6902,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨Z269,(R Z4947 u78 78),Z269,Z269⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5511,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u44 Z2254 44),(R Z6162 u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3454,(R (R Z7780 u99 99) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z5045 u78 78),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5611,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2503 u108 108),Z6460,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3739⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z5313,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5725 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2857 120),Z6761,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4210 u102 102)⟩,⟨⟨Z1046,(R Z5413 u117 117),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4530 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u69 69),Z5421,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5848 u117 117),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3200 126),Z7076,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u102 102),(R Z4953 u78 78),(R (R (R Z297 u69 69) u78 78) u102 102),(R (R (R Z297 u69 69) u78 78) u102 102)⟩,⟨(R u57 Z1248 57),Z5516,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2259 44),Z6188,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3491,(R (R Z7830 u99 99) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5200,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1487,Z5624,Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6492,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨(R u1 Z823 1),Z5319,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1706 u99 99),(R Z5732 u102 102),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2869,Z6781,Z2869,Z2869⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u118 118),(R Z5439 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2115 121),Z5972,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3259,Z7203,Z3259,Z3259⟩⟩,⟨⟨(R u71 Z332 71),(R Z4981 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,(R (R Z5538 u102 102) u117 117),Z1322,Z1322⟩,⟨Z2336,Z6264,Z2336,Z2336⟩,Z3548⟩,⟨⟨Z602,Z5241,Z602,Z602⟩,⟨Z1560,Z5652,Z1560,Z1560⟩,⟨Z2613,(R (R Z6564 u28 28) u116 116),Z2613,Z2613⟩,Z3824⟩,⟨⟨Z899,Z5342,Z899,Z899⟩,⟨Z1762,Z5755,Z1762,Z1762⟩,⟨(R u121 Z2956 121),(R Z6845 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R Z5469 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u108 108),(R Z6024 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3324,Z7314,Z3324,Z3324⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5003 u78 78) u102 102),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1370,Z5571,Z1370,Z1370⟩,⟨Z2409,Z6340,Z2409,Z2409⟩,Z3595⟩,⟨⟨Z663,(R (R Z5264 u102 102) u117 117),Z663,Z663⟩,⟨(R Z1600 u79 79),(R Z5676 u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2665 u99 99),(R Z6668 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3875⟩,⟨⟨Z943,(R Z5363 u102 102),Z943,Z943⟩,⟨(R u44 Z1832 44),Z5777,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4383⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4928 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 Z1212 120),Z5492,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 Z2243 44),Z6108,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3390,(R Z7594 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z452 12),(R Z5023 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1427,(R Z5598 u102 102),Z1427,Z1427⟩,⟨(R Z2450 u79 79),Z6416,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3649⟩,⟨⟨Z758,Z5290,Z758,Z758⟩,⟨Z1650,(R Z5710 u102 102),Z1650,Z1650⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6738 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4091 u78 78)⟩,⟨⟨(R u84 Z1013 84),(R Z5386 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z5810,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4539 u102 102) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5425,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2061 104),Z5856,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3206 126),Z7106,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4958 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),(R Z5521 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z6208 u99 99),Z2295,Z2295⟩,Z3503⟩,⟨⟨(R Z545 u79 79),(R Z5211 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1498,Z5632,Z1498,Z1498⟩,⟨(R Z2556 u117 117),(R Z6506 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3776⟩,⟨⟨(R u65 Z847 65),Z5326,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5737 u102 102),Z1726,Z1726⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6785,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u118 118),Z5445,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7224,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4985 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1336,Z5550,Z1336,Z1336⟩,⟨Z2345,(R Z6288 u116 116),Z2345,Z2345⟩,Z3566⟩,⟨⟨Z615,(R Z5247 u102 102),Z615,Z615⟩,⟨Z1574,(R Z5658 u102 102),Z1574,Z1574⟩,⟨Z2623,Z6580,Z2623,Z2623⟩,Z3835⟩,⟨⟨(R u84 Z904 84),Z5350,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,Z5761,Z1787,Z1787⟩,⟨(R u121 Z2960 121),Z6853,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z5474,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2194 44),Z6040,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3341,(R Z7353 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5010 u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5577 u117 117),Z1379,Z1379⟩,⟨Z2423,Z6352,Z2423,Z2423⟩,Z3613⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5270,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u79 79),Z5682,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2680,(R Z6712 u116 116),Z2680,Z2680⟩,Z3883⟩,⟨⟨(R u84 Z952 84),(R (R Z5369 u102 102) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1857 104),(R Z5785 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3031 57),Z6892,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4939 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1219 84),(R Z5499 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2247 44),Z6128,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3428,(R Z7703 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z476,(R Z5035 u78 78),Z476,Z476⟩,⟨(R u84 Z1438 84),(R Z5603 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2454,Z6426,Z2454,Z2454⟩,Z3708⟩,⟨⟨Z774,(R Z5299 u117 117),Z774,Z774⟩,⟨Z1656,(R Z5716 u102 102),Z1656,Z1656⟩,⟨Z2836,Z6742,Z2836,Z2836⟩,(R Z4119 u78 78)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5396,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u54 Z1930 54),Z5821,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u44 Z3079 44),Z6940,(R u44 Z3079 44),(R u44 Z3079 44)⟩,(R Z4470 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4562,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z5430,Z1082,Z1082⟩,⟨(R u104 Z2074 104),(R Z5865 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3231,(R (R Z7135 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z315 7),(R Z4966 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),(R Z5528 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6232,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u12 Z551 12),Z5221,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1535 126),Z5637,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2576,(R Z6526 u116 116),Z2576,Z2576⟩,Z3799⟩,⟨⟨Z859,Z5330,Z859,Z859⟩,⟨Z1746,(R Z5742 u102 102),Z1746,Z1746⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6794,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4270 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4646,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z5455 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z5992 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3302 126),(R Z7254 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4990 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1340,Z5560,Z1340,Z1340⟩,⟨(R u126 Z2380 126),Z6304,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5254 u117 117),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1583,Z5663,Z1583,Z1583⟩,⟨Z2637,(R Z6602 u99 99),Z2637,Z2637⟩,Z3859⟩,⟨⟨Z908,Z5354,Z908,Z908⟩,⟨Z1791,Z5767,Z1791,Z1791⟩,⟨(R u121 Z2964 121),(R Z6861 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z5481,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨Z3359,(R Z7459 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R Z5014 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z5586,Z1390,Z1390⟩,⟨Z2430,Z6368,Z2430,Z2430⟩,Z3618⟩,⟨⟨(R u7 Z713 7),Z5278,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5689 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2723 54),Z6717,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4055 u78 78)⟩,⟨⟨(R u84 Z998 84),Z5374,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1874,(R Z5798 u117 117),Z1874,Z1874⟩,⟨(R u121 Z3045 121),Z6898,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4419⟩⟩,⟨⟨⟨Z247,(R Z4944 u78 78),Z247,Z247⟩,⟨(R u120 Z1224 120),Z5508,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6144 u99 99),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3446,(R (R Z7766 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z5040 u78 78),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1464,Z5608,Z1464,Z1464⟩,⟨(R u104 Z2489 104),Z6448,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3735⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R Z5308 u117 117),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5721 u102 102) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2848 u56 56),(R Z6754 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4199⟩,⟨⟨Z1032,Z5402,Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z5833 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u108 108),(R (R Z7020 u99 99) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z5435,Z1103,Z1103⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨Z3254,(R Z7192 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4975 u78 78) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5533 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6248,Z2325,Z2325⟩,Z3525⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z5231 u117 117),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R Z1547 u78 78),Z5642,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6538 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3806⟩,⟨⟨(R u84 Z891 84),(R Z5336 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,(R (R Z5749 u102 102) u117 117),Z1758,Z1758⟩,⟨(R u121 Z2952 121),(R Z6832 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4658 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R Z5463 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z6004 u99 99),Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R (R Z7276 u99 99) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4998 u78 78) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z5565,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z6318,Z2402,Z2402⟩,Z3589⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5260 u102 102),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1590,Z5670,Z1590,Z1590⟩,⟨(R Z2661 u116 116),(R Z6644 u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3863⟩,⟨⟨Z935,Z5358,Z935,Z935⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4921 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u20 20),Z5486,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2238 u108 108),Z6080,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,(R Z7477 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z5019 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1421,Z5591,Z1421,Z1421⟩,⟨Z2438,Z6400,Z2438,Z2438⟩,Z3642⟩,⟨⟨(R u7 Z720 7),Z5283,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5694 u117 117),Z1640,Z1640⟩,⟨(R Z2745 u61 61),(R Z6729 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u84 Z1004 84),Z5380,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1888,(R Z5803 u117 117),Z1888,Z1888⟩,⟨(R u121 Z3055 121),Z6903,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4431⟩⟩,⟨⟨⟨Z270,(R (R Z4948 u78 78) u117 117),Z270,Z270⟩,⟨(R u120 Z1228 120),Z5512,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6164 u116 116),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3456,(R Z7794 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z493,(R (R Z5052 u78 78) u117 117),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5613 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6468 u99 99),Z2507,Z2507⟩,Z3741⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5314,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5726 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2858 120),(R Z6762 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4221⟩,⟨⟨Z1047,(R Z5414 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5839 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7053,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4531 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5422,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2018 71),(R Z5849 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3202 126),Z7079,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4954 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1265 121),(R Z5517 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6192,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3498⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5204 u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1495,Z5625,Z1495,Z1495⟩,⟨(R u121 Z2542 121),(R Z6496 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩,⟨⟨(R u65 Z840 65),Z5320,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5733 u102 102),Z1712,Z1712⟩,⟨(R Z2877 u117 117),Z6782,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4249⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4607 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1125 u118 118),Z5441,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2117 121),Z5974,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3260,Z7204,Z3260,Z3260⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4982 u78 78),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1326,(R Z5540 u102 102),Z1326,Z1326⟩,⟨Z2339,(R Z6268 u99 99),Z2339,Z2339⟩,Z3550⟩,⟨⟨Z603,(R Z5243 u117 117),Z603,Z603⟩,⟨Z1562,(R Z5654 u102 102),Z1562,Z1562⟩,⟨Z2614,(R Z6568 u28 28),Z2614,Z2614⟩,Z3825⟩,⟨⟨(R u84 Z901 84),Z5344,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1763 u102 102),(R Z5757 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2957 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,Z6028,Z2187,Z2187⟩,⟨Z3326,Z7326,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5005 u78 78) u102 102),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1372,(R Z5573 u117 117),Z1372,Z1372⟩,⟨Z2413,(R Z6342 u116 116),Z2413,Z2413⟩,Z3596⟩,⟨⟨(R Z673 u30 30),(R Z5266 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1602 u79 79),Z5678,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2668,Z6672,Z2668,Z2668⟩,Z3880⟩,⟨⟨(R u84 Z947 84),(R Z5364 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1833 44),Z5778,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4390⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4929 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1213 84),Z5493,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2244 44),Z6114,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3424,(R Z7653 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5025 u78 78) u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1429 84),(R Z5599 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2451 u79 79),Z6418,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3651⟩,⟨⟨(R u12 Z769 12),(R Z5294 u117 117),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1653,(R Z5711 u102 102),Z1653,Z1653⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6739,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4099 u78 78)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5390,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z5813 u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3060 121),Z6926,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4546 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5426,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5858 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3209 126),Z7107,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4959 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),Z5522,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z6212,Z2308,Z2308⟩,Z3505⟩,⟨⟨(R u12 Z547 12),Z5214,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1499,Z5633,Z1499,Z1499⟩,⟨Z2560,(R Z6508 u99 99),Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u65 Z849 65),Z5327,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5738 u102 102),Z1735,Z1735⟩,⟨(R u57 Z2940 57),(R Z6786 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4263⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4627,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1129,(R Z5450 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3293 126),Z7227,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4986 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,(R Z5555 u117 117),Z1337,Z1337⟩,⟨Z2346,Z6292,Z2346,Z2346⟩,Z3569⟩,⟨⟨Z621,Z5248,Z621,Z621⟩,⟨Z1579,(R (R Z5659 u102 102) u117 117),Z1579,Z1579⟩,⟨Z2626,Z6592,Z2626,Z2626⟩,Z3837⟩,⟨⟨(R u84 Z905 84),Z5351,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨(R u121 Z2961 121),(R Z6854 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4695 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z5475,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2196 44),Z6044,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3351,(R Z7377 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5011 u78 78) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5580,Z1384,Z1384⟩,⟨Z2427,Z6356,Z2427,Z2427⟩,Z3614⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5273 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z5683 u117 117),Z1606,Z1606⟩,⟨(R (R Z2689 u20 20) u56 56),Z6713,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3884⟩,⟨⟨Z961,(R Z5371 u102 102),Z961,Z961⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5792 u117 117),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u57 Z3032 57),Z6893,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4940 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5502,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u44 Z2248 44),(R Z6130 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3430,(R (R Z7734 u28 28) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z486,(R Z5036 u78 78),Z486,Z486⟩,⟨(R Z1443 u76 76),(R (R Z5604 u102 102) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u44 Z2461 44),Z6428,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3710⟩,⟨⟨(R u12 Z777 12),Z5301,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1657,(R Z5718 u102 102),Z1657,Z1657⟩,⟨Z2840,Z6745,Z2840,Z2840⟩,Z4191⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5397,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6943,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4575 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5868,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7145 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4968 u78 78) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1282,Z5530,Z1282,Z1282⟩,⟨(R (R Z2319 u46 46) u61 61),Z6236,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5222,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u126 Z1539 126),Z5638,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2579 54),(R Z6528 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3800⟩,⟨⟨Z864,Z5332,Z864,Z864⟩,⟨Z1752,(R (R Z5743 u102 102) u117 117),Z1752,Z1752⟩,⟨(R u121 Z2949 121),Z6795,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R Z5457 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2140 44),Z5996,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3303 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4992 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z5561,Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6308,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5257,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1584,Z5665,Z1584,Z1584⟩,⟨Z2652,(R Z6624 u116 116),Z2652,Z2652⟩,Z3860⟩,⟨⟨Z910,Z5355,Z910,Z910⟩,⟨Z1818,Z5768,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6866 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4718 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z5482,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2228,Z6060,Z2228,Z2228⟩,⟨Z3372,(R Z7461 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R Z5015 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5587 u102 102),Z1391,Z1391⟩,⟨Z2432,(R Z6376 u99 99),Z2432,Z2432⟩,Z3619⟩,⟨⟨(R u7 Z714 7),Z5279,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5691,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),Z6719,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4058 u78 78)⟩,⟨⟨(R u84 Z999 84),Z5375,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,Z5800,Z1876,Z1876⟩,⟨(R u121 Z3046 121),(R Z6899 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4422⟩⟩,⟨⟨⟨Z267,(R Z4945 u78 78),Z267,Z267⟩,⟨(R u84 Z1225 84),Z5509,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6148,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3451,(R Z7769 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R Z490 u76 76),(R Z5041 u78 78),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5609,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u104 Z2495 104),Z6452,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3737⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),(R Z5309 u117 117),(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨(R u1 Z1666 1),(R Z5723 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2850 u56 56),Z6755,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4202⟩,⟨⟨Z1038,Z5403,Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z5834 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7025 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4590,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5958,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3255,Z7193,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z322 71),(R Z4977 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5534 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2326,Z6252,Z2326,Z2326⟩,Z3545⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5234,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1553,Z5646,Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6548 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3808⟩,⟨⟨(R u84 Z892 84),Z5338,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1759 u102 102),(R Z5752 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2953 121),Z6833,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4659 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),Z5464,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,Z6008,Z2180,Z2180⟩,⟨Z3318,Z7295,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R Z5000 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5566,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,Z6320,Z2403,Z2403⟩,Z3591⟩,⟨⟨Z653,(R Z5261 u102 102),Z653,Z653⟩,⟨Z1592,Z5671,Z1592,Z1592⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6648 u99 99) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3864⟩,⟨⟨(R Z938 u20 20),(R Z5359 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1826 44),Z5773,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4923 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5487,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6092,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3385,(R Z7486 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z5020 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),Z5592,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2439,Z6404,Z2439,Z2439⟩,Z3644⟩,⟨⟨(R u7 Z722 7),Z5286,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,Z5696,Z1643,Z1643⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6731,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u84 Z1007 84),Z5381,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,Z5805,Z1894,Z1894⟩,⟨(R u121 Z3056 121),Z6905,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4434⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z4950 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1235,Z5513,Z1235,Z1235⟩,⟨(R u44 Z2256 44),Z6168,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3458,(R Z7800 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z503 12),(R Z5056 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1475,Z5615,Z1475,Z1475⟩,⟨(R u57 Z2509 57),Z6472,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3752⟩,⟨⟨Z811,Z5315,Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5728 u102 102) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2859 120),Z6764,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4222⟩,⟨⟨Z1049,Z5417,Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),Z7059,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4518 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26415 ok26415)
