import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 138001997692998) (lf 57349)) (node (lf 53330676293661) (lf 109960491941960) (lf 891817190159335450) (lf 53330676293661)) (node (lf 4765294659) (lf 85770363420700) (lf 4765294659) (lf 4765294659)) (node (lf 125909249589412) (lf 136347495776314) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7379382255801213173892) (lf 819738698689216523) (lf 7305649318299359805448) (lf 7379382255801213173892)) (node (lf 3691307043) (lf 1080989263955099748) (lf 8781559997477323096102) (lf 3691307043)) (node (lf 114912455598217) (lf 1116987273641558060) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731837136) (lf 109958277054536) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1204243) (lf 810742500255236140) (lf 6051207673089068548108) (lf 1204243)) (node (lf 12819243183) (lf 864774696439644184) (lf 130849266532440) (lf 12819243183)) (node (lf 132506252353681) (lf 98962086920244) (lf 132506252353681) (lf 132506252353681)) (node (lf 3187075) (lf 1117015860944044122) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421454868) (lf 1008906381418037302) (lf 7453250299084138692628) (lf 10330573015638421454868)) (node (lf 12819292339) (lf 8264952078723155656732) (lf 12819292339) (lf 12819292339)) (node (lf 52232909905947) (lf 8412679167994082541622) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 137998776336406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3457381) (lf 7305541231908302716936) (lf 1597573)) (node (lf 1008894837687255184) (lf 136348502523980) (lf 855780696961450016) (lf 1008894837687255184)) (node (lf 55530505183301) (lf 810742494819418156) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121098345) (lf 1008911876090331200) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293049477) (lf 1008889888475185176) (lf 855780695350837256) (lf 95118293049477)) (node (lf 96768164659336) (lf 136348771008632) (lf 909820589123387434) (lf 96768164659336)) (node (lf 113263322349706) (lf 1026915280154820652) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 117653784674380) (lf 2056403) (lf 2056403))) (node (node (lf 29138736029715) (lf 94567328989228) (lf 855771899526119436) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 963853888912982040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 1116991671688183860) (lf 14430134467) (lf 14430134467)) (node (lf 3178761) (lf 1080987063388291168) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 9328754746) (lf 720658409657204758) (lf 50031738724379)) (node (lf 12953510041) (lf 900805692213379100) (lf 12953510041) (lf 12953510041)) (node (lf 69825364418639) (lf 1026920779055136822) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309873) (lf 138001461280800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 666607518621007880) (lf 4630585349)) (node (lf 12013887651) (lf 123151745499143) (lf 855775199671664676) (lf 12013887651)) (node (lf 118210990497987) (lf 819749698637578284) (lf 118210990497987) (lf 118210990497987)) (node (lf 1957999) (lf 1116998268757950528) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 83572212875288) (lf 7453376393276635529224) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 7379472332187444281368) (lf 111063425941578) (lf 24741897609229)) (node (lf 5302214727) (lf 819754095341912116) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 1117015860944044108) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 98961147199495) (lf 792710506137124876) (lf 12147990677)) (node (lf 8855301943827497320592) (lf 1026904284635807768) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151126) (lf 100060658876470) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 1130488177992351752) (lf 3326223) (lf 3326223))) (node (node (lf 2214830101) (lf 900825487650652224) (lf 7305703369191469744150) (lf 2214830101)) (node (lf 172627285327898) (lf 864776897476165660) (lf 172627285327898) (lf 172627285327898)) (node (lf 6510288977) (lf 1008916274136809530) (lf 6510288977) (lf 6510288977)) (node (lf 3506491) (lf 1130512369261789222) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3359103) (lf 855768600722751496) (lf 1105927)) (node (lf 15369281699) (lf 8456454155) (lf 90166933520420) (lf 15369281699)) (node (lf 48933166964745) (lf 9150449846254446313516) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436039342) (lf 109957203198024) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473609) (lf 963856091224653852) (lf 5682263784414951669772) (lf 3288473609)) (node (lf 130303739076749) (lf 9150395792063801491480) (lf 8781560015069509140550) (lf 130303739076749)) (node (lf 1712209) (lf 7896071253637961613364) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 1117010363385856086) (lf 2105581) (lf 2105581))) (node (node (lf 819738705199775878) (lf 1116991672695062580) (lf 7453160227091591118868) (lf 819738705199775878)) (node (lf 169328347856932) (lf 9150666008041444212760) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426882073) (lf 900819987072614454) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 1130494775330652172) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413228684) (lf 109956263641095) (lf 82470352125974) (lf 846764701413228684)) (node (lf 21475369008) (lf 1026906483658948636) (lf 21475369008) (lf 21475369008)) (node (lf 6778806339) (lf 1026938369496236090) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 1130514568956166192) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548869) (lf 3342681) (lf 1130534361910591562) (lf 548869)) (node (lf 87046200935750735069642768) (lf 9328869452) (lf 891797394520850458) (lf 87046200935750735069642768)) (node (lf 5570650179) (lf 9150593952646429409308) (lf 5570650179) (lf 5570650179)) (node (lf 7449944135) (lf 136347898544186) (lf 7449944135) (lf 7449944135))) (node (node (lf 352267) (lf 864774700399067160) (lf 6272640657369000624136) (lf 352267)) (node (lf 12282290339) (lf 125353386295396) (lf 8781650069469870669862) (lf 12282290339)) (node (lf 114362699776136) (lf 8412679162496524402732) (lf 114362699776136) (lf 114362699776136)) (node (lf 1153054011731607728) (lf 8412724213885960978504) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1812127763) (lf 94567328596012) (lf 675616915825278988) (lf 1812127763)) (node (lf 16040452267) (lf 864774698452910104) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 1080962874132234292) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3252619) (lf 1117018059967332442) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 1080963975187660854) (lf 104463537471508) (lf 84122774184073)) (node (lf 12819292311) (lf 810733703289798684) (lf 12819292311) (lf 12819292311)) (node (lf 745549) (lf 1026920777310224438) (lf 745549) (lf 745549)) (node (lf 3195179) (lf 1130491477735243802) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3424615) (lf 630578721601978376) (lf 1597575)) (node (lf 1335331) (lf 9329164364) (lf 936853186835775520) (lf 1335331)) (node (lf 15369543875) (lf 810742496966901804) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 1116998268757835840) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774704907479523466) (lf 1026904286984699928) (lf 792708308187611144) (lf 774704907479523466)) (node (lf 58827831877675) (lf 7084252369413516525592) (lf 891809490222497840) (lf 58827831877675)) (node (lf 5167996997) (lf 1116987273641803820) (lf 5167996997) (lf 5167996997)) (node (lf 1728691) (lf 1080981565829988428) (lf 1728691) (lf 1728691))) (node (node (lf 10182728842672787832836) (lf 94566456066059) (lf 7305649320498383061004) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 83569997873176) (lf 11879702701) (lf 11879702701)) (node (lf 1720468) (lf 9150593965840568942644) (lf 1720468) (lf 1720468)) (node (lf 3293449) (lf 1117015861346893920) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 123154631229498) (lf 6272631657866327261206) (lf 85232590831888008332066826)) (node (lf 16711606425) (lf 1008892084880883740) (lf 16711606425) (lf 16711606425)) (node (lf 123160269340878) (lf 9150666024534118629430) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424565) (lf 137999447556128) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 6124994647185017716744) (lf 4630683653)) (node (lf 55528357404707) (lf 125353386082394) (lf 765702102512386084) (lf 55528357404707)) (node (lf 963880284776317062) (lf 94564040261676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523751535) (lf 9150593972437638709312) (lf 8523751535) (lf 8523751535))) (node (node (lf 1695889) (lf 810733698323546123) (lf 891787499989942280) (lf 1695889)) (node (lf 97318390292645) (lf 8264916047727113371672) (lf 12751536216) (lf 97318390292645)) (node (lf 7449731143) (lf 864790088797077556) (lf 7449731143) (lf 7449731143)) (node (lf 136356019486902) (lf 1117018059967332428) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 47830433718291) (lf 963869285364187188) (lf 104463000731660) (lf 47830433718291)) (node (lf 3557187603) (lf 83571340165144) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 100062672142390) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277077) (lf 1130500272620437512) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397525) (lf 963875882433953856) (lf 104463671689238) (lf 88521223397525)) (node (lf 12953559197) (lf 900805692481929244) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 1117002666804314170) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 137999850209318) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3473791) (lf 693629116385280008) (lf 581639)) (node (lf 12148121765) (lf 1026943869671735392) (lf 8781415882289246978086) (lf 12148121765)) (node (lf 44535120437257) (lf 900814489514475564) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 1080973869248512072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 1008892084880637963) (lf 6272559594774731063308) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 819738701105381400) (lf 108858631192646) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 864790091615698996) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884563640414) (lf 8855446079352376918102) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870385950048390) (lf 98965375664180) (lf 6051225691885624573972) (lf 963870385950048390)) (node (lf 12685058213) (lf 7895981168451274506268) (lf 12685058213) (lf 12685058213)) (node (lf 66526426767385) (lf 8855337975369133785142) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211553) (lf 1130512367516958732) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 963880277192015883) (lf 6272613645666841002010) (lf 2214846487)) (node (lf 12953575601) (lf 85770363306012) (lf 12953575601) (lf 12953575601)) (node (lf 125359560868002) (lf 131948912263226) (lf 125359560868002) (lf 125359560868002)) (node (lf 3244363) (lf 138001864179780) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3293533) (lf 1130534363252768862) (lf 286739)) (node (lf 106113677893785) (lf 125351037075467) (lf 855774099891585056) (lf 106113677893785)) (node (lf 15235326147) (lf 9150611967044938924060) (lf 15235326147) (lf 15235326147)) (node (lf 7986864167) (lf 8265042170506912530496) (lf 7986864167) (lf 7986864167))) (node (node (lf 1400971) (lf 900803497686532120) (lf 747672310840082440) (lf 1400971)) (node (lf 11208532105) (lf 9329164394) (lf 792726999885283370) (lf 11208532105)) (node (lf 58829979639883) (lf 94565114265644) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 8855464086054305038408) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 963864887586111532) (lf 6272586616372495335436) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 7896107267041817853976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 8265105214304626065460) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 8456585306) (lf 3326211) (lf 3326211))) (node (node (lf 88520954912905) (lf 1116992772475125814) (lf 7674755343157132083220) (lf 88520954912905)) (node (lf 16577388695) (lf 7896026204447548293148) (lf 16577388695) (lf 16577388695)) (node (lf 630813) (lf 100064014581814) (lf 630813) (lf 630813)) (node (lf 3391789) (lf 1130512368456482842) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3441003) (lf 6051198663690790535176) (lf 1335443)) (node (lf 3422871587) (lf 1008923973335646294) (lf 891800693055733792) (lf 3422871587)) (node (lf 15369543813) (lf 7379517379178834346028) (lf 15369543813) (lf 15369543813)) (node (lf 61030076604459) (lf 8412679173491640680512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 1080947482513244184) (lf 104462732165128) (lf 253969)) (node (lf 90068884532267569981440010) (lf 702645110793535512) (lf 891820491110137924) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1116987274044571692) (lf 44535388872717) (lf 44535388872717)) (node (lf 991351) (lf 125351037190220) (lf 991351) (lf 991351))) (node (node (lf 12147925139) (lf 819754097556504628) (lf 855775198061051916) (lf 12147925139)) (node (lf 11879686289) (lf 963853889181499416) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 1026919679543509044) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244301) (lf 9150666049822886068324) (lf 3244301) (lf 3244301))) (node (node (lf 10403070090) (lf 7114014731) (lf 855775198732140566) (lf 10403070090)) (node (lf 2039989) (lf 1116978477548388380) (lf 2039989) (lf 2039989)) (node (lf 14967029966) (lf 105558217064506) (lf 14967029966) (lf 14967029966)) (node (lf 3408183) (lf 138001461313572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 7305586267904576503816) (lf 11074084997)) (node (lf 55528357404677) (lf 9329000538) (lf 7453277329477995986980) (lf 55528357404677)) (node (lf 44535120453701) (lf 1116987273641410604) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960495) (lf 1026926276613275712) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695879) (lf 85765799510027) (lf 936823495189987336) (lf 1695879)) (node (lf 95119232770189) (lf 9150359763266782461976) (lf 7674737355146901635140) (lf 95119232770189)) (node (lf 14966989007) (lf 1008905279020417076) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 8456585292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84022336846697872777953286) (lf 1008905281637974068) (lf 891789699013197836) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 1008889887871205400) (lf 3959840787) (lf 3959840787)) (node (lf 1108003719927611542) (lf 864791189114060854) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277079) (lf 1130517864806744072) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 1008911878707740736) (lf 882787996242837526) (lf 103914386186389)) (node (lf 864795044384964764) (lf 8412616103305648078876) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 140752589668560) (lf 123151745384506) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 1130512369530224682) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 117656804573195) (lf 855771899257683976) (lf 1630343)) (node (lf 15369412773) (lf 1080987065200279648) (lf 999903582021730342) (lf 15369412773)) (node (lf 57730333810761) (lf 9150485875051465343020) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657386792662138960) (lf 8265105225299742343240) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940557) (lf 1080949681536499740) (lf 7305577262904345001996) (lf 14026940557)) (node (lf 3288719403) (lf 819738703521300504) (lf 1071965570348154950) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 7896107282434980642868) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018097) (lf 1026938371241181270) (lf 17249018097) (lf 17249018097))) (node (node (lf 48929945346069) (lf 900819990092513334) (lf 7305604288900155785236) (lf 48929945346069)) (node (lf 1499191) (lf 9150359765465805717532) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 100061598548022) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178789) (lf 1130534357749841932) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 1008916277022687304) (lf 720660608680460314) (lf 6375596055)) (node (lf 12953559217) (lf 963856089278496796) (lf 12953559217) (lf 12953559217)) (node (lf 1603338648727339076) (lf 123152416636986) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 16845881432) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 5903588682303826657288) (lf 1106053)) (node (lf 123708011454621) (lf 9329000524) (lf 855777398426517536) (lf 123708011454621)) (node (lf 15235375299) (lf 85770363551772) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238713250562086) (lf 9150485886046581620800) (lf 13208400238713250562086) (lf 13208400238713250562086))) (node (node (lf 80999653353768227677749252) (lf 963853892469833752) (lf 7453250292487068925960) (lf 80999653353768227677749252)) (node (lf 1450149) (lf 131950724497520) (lf 7453367404769078444074) (lf 1450149)) (node (lf 13826089154) (lf 8412724198492798189612) (lf 13826089154) (lf 13826089154)) (node (lf 2023651) (lf 109959619362888) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1008900880973791239) (lf 693631314334793740) (lf 14161207443)) (node (lf 35737416605713) (lf 900803495471939608) (lf 35737416605713) (lf 35737416605713)) (node (lf 12470404365078690807826) (lf 1008905279020679220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3482023) (lf 1026943867457142880) (lf 3482023) (lf 3482023))) (node (node (lf 720660063086346376) (lf 105562444922938) (lf 693636811892932630) (lf 720660063086346376)) (node (lf 9076653868811560468630) (lf 819740901202378780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1008906380545622070) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 1130534358689366042) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3375473) (lf 7305577260705321746440) (lf 1089541)) (node (lf 15235063971) (lf 1117010364392734806) (lf 8781587015776552484896) (lf 15235063971)) (node (lf 5839069255) (lf 8264961094718503436332) (lf 5839069255) (lf 5839069255)) (node (lf 16175177957) (lf 1008911876090445888) (lf 16175177957) (lf 16175177957))) (node (node (lf 253959) (lf 1116976278524854283) (lf 7305793433487435923464) (lf 253959)) (node (lf 95668988559498) (lf 8855139800492854706200) (lf 999907981678854214) (lf 95668988559498)) (node (lf 5436465227) (lf 7896026217641687826484) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 8456454220) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876933) (lf 864790093830291508) (lf 765688908372852748) (lf 10268876933)) (node (lf 12953460881) (lf 8855401009271242670104) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 9150666023434607001652) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 136347898544234) (lf 3211535) (lf 3211535))) (node (node (lf 2214830107) (lf 136348502523962) (lf 747680008495218710) (lf 2214830107)) (node (lf 2039961) (lf 7896071240443822080028) (lf 2039961) (lf 2039961)) (node (lf 6510338081) (lf 105560230330426) (lf 6510338081) (lf 6510338081)) (node (lf 3359035) (lf 1130534359360454692) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 675614717875765256) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 136347495645195) (lf 1071961175925571620) (lf 10773348923200854310916)) (node (lf 48933703852103) (lf 7896071249239915102252) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523735087) (lf 9150666030031676768320) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140957193) (lf 864776899690758172) (lf 1071931485487562760) (lf 1140957193)) (node (lf 130304007577765) (lf 810731500911099928) (lf 936856481612562500) (lf 130304007577765)) (node (lf 16040714443) (lf 1116991671687921716) (lf 16040714443) (lf 16040714443)) (node (lf 17181909238) (lf 1008923970718351446) (lf 17181909238) (lf 17181909238))) (node (node (lf 84023517546408279781031942) (lf 98965375500340) (lf 5903633724897170210836) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 1026904286380720152) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 8855301946572114755638) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 1130534357481406472) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638221) (lf 1116998269764829248) (lf 891795196571336726) (lf 103914654638221)) (node (lf 105565935550638) (lf 900805695837372444) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589553824) (lf 136347495530554) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342661) (lf 138000118644778) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 774702701744422923) (lf 720650714149552136) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 1117015862219309152) (lf 891803991590617126) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 1008900880974053420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192107217) (lf 9150548940839411433544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11879587985) (lf 1116978477548142603) (lf 8191020978444014092300) (lf 11879587985)) (node (lf 7449468971) (lf 1026904284635545624) (lf 8781650089261079969866) (lf 7449468971)) (node (lf 132506252353743) (lf 8855337974269622157364) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952513) (lf 1117010363788755030) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143619751945) (lf 100064618561590) (lf 6493974571253223391252) (lf 18143619751945)) (node (lf 1396180759362289702) (lf 7379508363183486566428) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376087579) (lf 1080963973643862070) (lf 6376087579) (lf 6376087579)) (node (lf 3309861) (lf 1130494776001740822) (lf 3309861) (lf 3309861))) (node (node (lf 18143888220177) (lf 1080973870792310856) (lf 7305658335394219212826) (lf 18143888220177)) (node (lf 17248559281) (lf 1026906483659063324) (lf 17248559281) (lf 17248559281)) (node (lf 125909316706469) (lf 1080989262411497530) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277139) (lf 1130534361507938372) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 1130534361642156102) (lf 90117)) (node (lf 35736342700049) (lf 117656804573260) (lf 104463940124698) (lf 35736342700049)) (node (lf 5033730115) (lf 8412724189696705167388) (lf 5033730115) (lf 5033730115)) (node (lf 1062975421309026468) (lf 8456585274) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1138699) (lf 819738704393715736) (lf 738665111585325064) (lf 1138699)) (node (lf 3691372583) (lf 1080989264223535204) (lf 999890383050309670) (lf 3691372583)) (node (lf 114362699792580) (lf 94566456328236) (lf 114362699792580) (lf 114362699792580)) (node (lf 1153054011731837104) (lf 1080973869248626760) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 819749693805658123) (lf 6272568601973985820684) (lf 1543675923)) (node (lf 16040468655) (lf 7896071238244798824472) (lf 1071978764487688286) (lf 16040468655)) (node (lf 1080987069898670280) (lf 1008905279020564532) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3195139) (lf 123153758814298) (lf 3195139) (lf 3195139))) (node (node (lf 10330573011789929414664) (lf 1026920777309929483) (lf 765693306419363860) (lf 10330573011789929414664)) (node (lf 12282388647) (lf 8412526031313100505116) (lf 12282388647) (lf 12282388647)) (node (lf 52232909840411) (lf 963870382929657910) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 1130525562327777302) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138823) (lf 3539301) (lf 7453115184498247565320) (lf 1138823)) (node (lf 1008911880453062808) (lf 136347495530507) (lf 7674638256163890004000) (lf 1008911880453062808)) (node (lf 11953832472922519257092) (lf 7084360466799689891884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161865) (lf 1026926274868248640) (lf 7584161865) (lf 7584161865))) (node (node (lf 6346382602072256233604) (lf 1008889885857349643) (lf 7305703361494888349704) (lf 6346382602072256233604)) (node (lf 1400875) (lf 6346382606463792283672) (lf 999903582692818992) (lf 1400875)) (node (lf 44535388921925) (lf 9150611975841031946284) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 1008923970718318668) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 1080958477897957420) (lf 7305631306099873546252) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 83568924131352) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 98964502954036) (lf 14430134419) (lf 14430134419)) (node (lf 3211529) (lf 1117015860944126048) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 117653516009483) (lf 8191075027137100775446) (lf 50031738740763)) (node (lf 16711688375) (lf 85767007715356) (lf 16711688375) (lf 16711688375)) (node (lf 69825364418591) (lf 1080963973644107830) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326257) (lf 1130514567882424352) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 5682272789415183171592) (lf 1409392645)) (node (lf 15235113123) (lf 123154362794074) (lf 855777398694952996) (lf 15235113123)) (node (lf 118211393167559) (lf 864785690750566444) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 8412724209487914467392) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187979) (lf 774704900767711243) (lf 7674737322161552801800) (lf 1187979)) (node (lf 26941055082509) (lf 774702703892070424) (lf 114361960693840) (lf 26941055082509)) (node (lf 6375989323) (lf 8855256909476329340980) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 123153758814284) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147925125) (lf 98965106819124) (lf 792710507210866700) (lf 12147925125)) (node (lf 1466419) (lf 83569997987864) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 100061598400566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178773) (lf 1130491476527284232) (lf 3178773) (lf 3178773))) (node (node (lf 2214830093) (lf 105562176585792) (lf 792716003695263766) (lf 2214830093)) (node (lf 1414162721943142426) (lf 8855301932278463594524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288929) (lf 1026930672914726970) (lf 6510288929) (lf 6510288929)) (node (lf 3522875) (lf 1130514568285077542) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3383707) (lf 7305604282303086018568) (lf 73735)) (node (lf 99517413499043) (lf 9329164378) (lf 855777398829170726) (lf 99517413499043)) (node (lf 57729259986953) (lf 864785694911365164) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436039342) (lf 1008916274136842312) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957257) (lf 963856087935844363) (lf 5903624713299868942348) (lf 5435957257)) (node (lf 6936768500368374268044) (lf 810731504266543128) (lf 936857580050448454) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 864790090541957172) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105533) (lf 117656200626262) (lf 2105533) (lf 2105533))) (node (node (lf 963853893275631750) (lf 1116991672963498036) (lf 675621313871790100) (lf 963853893275631750)) (node (lf 169328347856916) (lf 1116976278928293912) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769417) (lf 8265042165009354391606) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 1130496974353940492) (lf 3277083) (lf 3277083))) (node (node (lf 846763051944411276) (lf 109960223096904) (lf 999881587628425238) (lf 846763051944411276)) (node (lf 21475368992) (lf 85769021128732) (lf 21475368992) (lf 21475368992)) (node (lf 876643) (lf 123151745499194) (lf 876643) (lf 876643)) (node (lf 3457353) (lf 1130517867491098672) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 1130534362313244752) (lf 286727)) (node (lf 87046201075363972919820304) (lf 123151745384459) (lf 891797395594592282) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 1008892086894460956) (lf 13356277955) (lf 13356277955)) (node (lf 7449944103) (lf 900825483691229248) (lf 7449944103) (lf 7449944103))) (node (node (lf 614411) (lf 864774695634010123) (lf 6494001586253917896712) (lf 614411)) (node (lf 819750800901554310) (lf 131948912394247) (lf 855780697632538666) (lf 819750800901554310)) (node (lf 1663051) (lf 8855401020266358947884) (lf 1663051) (lf 1663051)) (node (lf 1153054011597390000) (lf 1008916274808094792) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 5570224147) (lf 864785695783780396) (lf 5903651734897633214476) (lf 5570224147)) (node (lf 12819226791) (lf 8855301930079440338968) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 1116991671688069172) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260675) (lf 125352782102618) (lf 3260675) (lf 3260675))) (node (node (lf 10268893333) (lf 1080963973643681803) (lf 7453376399873705295892) (lf 10268893333)) (node (lf 16577454263) (lf 819740897981153308) (lf 16577454263) (lf 16577454263)) (node (lf 745501) (lf 100062672404534) (lf 745501) (lf 745501)) (node (lf 3244331) (lf 1130494776270176282) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3457383) (lf 5534689829625983565832) (lf 1204363)) (node (lf 2617548835) (lf 117653784674311) (lf 104464342777888) (lf 2617548835)) (node (lf 15369576645) (lf 8412526040109193527340) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 105561572606016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907278172292) (lf 1026904284635267083) (lf 882809989696618504) (lf 774704907278172292)) (node (lf 58827831894059) (lf 7379400274593406222360) (lf 909823887658270768) (lf 58827831894059)) (node (lf 42336231399437) (lf 94566456573996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126035161941164210) (lf 1117010363385823308) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10268876947) (lf 94567329153068) (lf 7453223273088327909388) (lf 10268876947)) (node (lf 16174686383) (lf 1080947480969445400) (lf 16174686383) (lf 16174686383)) (node (lf 14094467220) (lf 1008905281033994292) (lf 14094467220) (lf 14094467220)) (node (lf 3326217) (lf 1080989262411546724) (lf 3326217) (lf 3326217))) (node (node (lf 85772310036618) (lf 125351036928011) (lf 6493992586751244533782) (lf 85772310036618)) (node (lf 1581237) (lf 1026906483658801180) (lf 1581237) (lf 1581237)) (node (lf 15034212566) (lf 1080963974583681078) (lf 15034212566) (lf 15034212566)) (node (lf 3473717) (lf 1130534359092019232) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 6272568599774962565128) (lf 4630814725)) (node (lf 55528894275619) (lf 125351037190155) (lf 765702103586127908) (lf 55528894275619)) (node (lf 963883583378350214) (lf 1026915279751823404) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69826572574767) (lf 1026926275271098432) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433739) (lf 810733704162213916) (lf 8781541966586139164680) (lf 1433739)) (node (lf 97318390292621) (lf 8412490000317058220056) (lf 122058542219358) (lf 97318390292621)) (node (lf 7449862223) (lf 900818886352912436) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 125352782102604) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 963869285632622644) (lf 7305793435686459179020) (lf 30238650343447)) (node (lf 3959873587) (lf 8412724187497681911832) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 1080963973643714614) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162391) (lf 138001461084168) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 963875882702389312) (lf 999903580947988502) (lf 88521223397517)) (node (lf 12685058221) (lf 7896107269240841109532) (lf 12685058221) (lf 12685058221)) (node (lf 123710025113761) (lf 109959619084346) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440961) (lf 1130534359494672422) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 3506559) (lf 6051252706886319079432) (lf 1122439)) (node (lf 11611185285) (lf 123154362876000) (lf 891817190964641830) (lf 11611185285)) (node (lf 57730333745221) (lf 8265042159511796252716) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 1117002666804346952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 1026906483658555403) (lf 6493920523659648335884) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 8412535036313332006936) (lf 1071965570348023878) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 8855301945472603127860) (lf 62128917192777) (lf 62128917192777)) (node (lf 210015244697710) (lf 9150593984532266614870) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1253401) (lf 100064618299446) (lf 6272586620770541846548) (lf 1253401)) (node (lf 12685058197) (lf 774704903854850076) (lf 12685058197) (lf 12685058197)) (node (lf 12691900407449987498056) (lf 9150485880549023481910) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244321) (lf 1130514566540247052) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 963880280748900424) (lf 6493974574551758274586) (lf 6375612447)) (node (lf 12953575585) (lf 963856088204754972) (lf 12953575585) (lf 12953575585)) (node (lf 1876069) (lf 136347495645242) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 138001998397510) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 138004682096744) (lf 548883)) (node (lf 123705863938201) (lf 125353654517836) (lf 738678306798600224) (lf 123705863938201)) (node (lf 13624729795) (lf 1026906485403975708) (lf 13624729795) (lf 13624729795)) (node (lf 7449665575) (lf 8412616123096857378880) (lf 7449665575) (lf 7449665575))) (node (node (lf 1663115) (lf 83571944030232) (lf 747672311913824264) (lf 1663115)) (node (lf 1450151) (lf 1117024658043895920) (lf 909831589742592042) (lf 1450151)) (node (lf 99739700883462732043010058) (lf 1080958476085837868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 9150611991234194735176) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 94564040146951) (lf 855768600991186956) (lf 12013707411)) (node (lf 1450033) (lf 900803494398197784) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 8412679166894570913844) (lf 5839151171) (lf 5839151171)) (node (lf 3350935) (lf 1117024657037197402) (lf 3350935) (lf 3350935))) (node (node (lf 10805780629) (lf 100064618856502) (lf 999880487445659668) (lf 10805780629)) (node (lf 105015642841255) (lf 819740900128636956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1567305452923486236) (lf 8412724203990356328502) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3440941) (lf 1130514567479771162) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457387) (lf 6272559592575707807752) (lf 1597587)) (node (lf 11208532131) (lf 1008923970718318603) (lf 8191246169420499304480) (lf 11208532131)) (node (lf 1026930679425286276) (lf 819749695282135084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545429098570) (lf 963875880487796800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647185) (lf 1080947480969019403) (lf 999903580008464392) (lf 647185)) (node (lf 783720904639398026) (lf 8264843990133075312664) (lf 107764890927172) (lf 783720904639398026)) (node (lf 5436448781) (lf 7084369478396991160372) (lf 5436448781) (lf 5436448781)) (node (lf 8121147479) (lf 7114276940) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657349) (lf 98959939239947) (lf 855777397084340236) (lf 86321931657349)) (node (lf 16174686381) (lf 8265105198911463276568) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1080962874132480052) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 1080989263351119972) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 9329000506) (lf 7305658333195195957270) (lf 1286173)) (node (lf 1581209) (lf 85770363158556) (lf 1581209) (lf 1581209)) (node (lf 1843297) (lf 963875879145439290) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 1130512369127571492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 7453160220494521352200) (lf 13221568645)) (node (lf 55528894275589) (lf 131948912263175) (lf 792723700276658212) (lf 55528894275589)) (node (lf 48933166964805) (lf 94566456180780) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 1080969471202246720) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695919) (lf 85771235573788) (lf 936823496263729160) (lf 1695919)) (node (lf 130303739125925) (lf 774702707247513624) (lf 891820484265033796) (lf 130303739125925)) (node (lf 16040730831) (lf 1026919677798334516) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 1117024657037197388) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 1026919680147488820) (lf 909804096448970764) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 1026904285038542872) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553853078) (lf 864791190053584950) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293463) (lf 137997836812296) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186381) (lf 1026926277217255488) (lf 882787997316579350) (lf 103914386186381)) (node (lf 105565935550638) (lf 900805694495195164) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709957996704) (lf 125351037075514) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178821) (lf 1130514568553513002) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 9060728843) (lf 7305631303900850290696) (lf 1122313)) (node (lf 15369281669) (lf 1117015860944044039) (lf 104464745562150) (lf 15369281669)) (node (lf 48933703852041) (lf 900814491930394668) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662138928) (lf 8412679177889687191624) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805715081) (lf 1080949679992307723) (lf 7453151215494289850380) (lf 10805715081)) (node (lf 3288719399) (lf 900803493190123544) (lf 936859779073704010) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 900818887560986676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17249018081) (lf 1080981565830152278) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619768329) (lf 100064618446902) (lf 693635712381304852) (lf 18143619768329)) (node (lf 30239992635415) (lf 6715425576528734748700) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987383320) (lf 1008906378532192310) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195173) (lf 138001461182484) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 1026930675263766600) (lf 6272631660065350516762) (lf 1318945)) (node (lf 12953559201) (lf 8855401011470265925660) (lf 12953559201) (lf 12953559201)) (node (lf 1603338648727339044) (lf 1117015860944044090) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 138003609010270) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 6051162634893771505672) (lf 1138821)) (node (lf 123705863905425) (lf 131950455947340) (lf 7453250305681208459296) (lf 123705863905425)) (node (lf 1613893) (lf 9150666010240467468316) (lf 1613893) (lf 1613893)) (node (lf 7584161893) (lf 900825487046672448) (lf 7584161893) (lf 7584161893))) (node (node (lf 81000833945388945089052676) (lf 83568923705351) (lf 765686709349597192) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 136347898544135) (lf 7453376411968333201450) (lf 11879620745)) (node (lf 113263322349706) (lf 8855446056262632734764) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 9150666034429723279432) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1008900883859898412) (lf 693631315408535564) (lf 14161240211)) (node (lf 62126769446957) (lf 8855337958876459368472) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761491) (lf 1026919677798596660) (lf 1761491) (lf 1761491)) (node (lf 3514795) (lf 8855464099248444571744) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 109960223064122) (lf 6272613643467817746454) (lf 1269787)) (node (lf 12953510069) (lf 8855256896282189807644) (lf 12953510069) (lf 12953510069)) (node (lf 69825498701911) (lf 1026920777712959542) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 1130494776672829472) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3408241) (lf 7674512142180183867400) (lf 872488965)) (node (lf 11476983971) (lf 117656804900950) (lf 999887084515426336) (lf 11476983971)) (node (lf 5839052867) (lf 8412535047308448284716) (lf 5839052867) (lf 5839052867)) (node (lf 16175177901) (lf 1026926274868363328) (lf 16175177901) (lf 16175177901))) (node (node (lf 385055) (lf 1116976279800709144) (lf 7674728314962298044424) (lf 385055)) (node (lf 1417261) (lf 9150287705672744402968) (lf 108864402686022) (lf 1417261)) (node (lf 5436465223) (lf 819754094268170292) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 1026943867054456908) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147957909) (lf 900818890580885556) (lf 765688909446594572) (lf 12147957909)) (node (lf 16174817457) (lf 9150548914451132366872) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470487) (lf 1080962875072053300) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 1117024657439916144) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 136348770959418) (lf 6494019608349008805910) (lf 15944730714125)) (node (lf 1116998272919437464) (lf 864776896402423836) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332690018385) (lf 1116998268757737530) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 1130496976098770982) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8781325793804024987656) (lf 11074183301)) (node (lf 10773348927599370608644) (lf 136348770959450) (lf 891802892078989348) (lf 10773348927599370608644)) (node (lf 57729796874311) (lf 864785692495446060) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108085454) (lf 1080969472141819968) (lf 16108085454) (lf 16108085454))) (node (node (lf 2214731789) (lf 85770967285788) (lf 999873891047030792) (lf 2214731789)) (node (lf 103915728511117) (lf 810731501850624024) (lf 107759119564868) (lf 103915728511117)) (node (lf 14966972615) (lf 98964502691892) (lf 14966972615) (lf 14966972615)) (node (lf 2105595) (lf 1026938369496268886) (lf 2105595) (lf 2105595))) (node (node (lf 118207768879251) (lf 1080962875676033076) (lf 6272568606372032331796) (lf 118207768879251)) (node (lf 12282388627) (lf 1080947480969691160) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 9150449851752004452406) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522841) (lf 1130484879725854732) (lf 3522841) (lf 3522841))) (node (node (lf 103914386137229) (lf 1116998270033264704) (lf 8781541974282720559126) (lf 103914386137229)) (node (lf 12819284142) (lf 963856087936237596) (lf 12819284142) (lf 12819284142)) (node (lf 1859683) (lf 8456339514) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1130534359763107882) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205143286557491204) (lf 774702708119928856) (lf 6125057697579801018376) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 123154363039840) (lf 8191246172719034187814) (lf 125906229436549)) (node (lf 114912455614661) (lf 1026915279751970860) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507191877809) (lf 963880279876485192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 1116978478823964700) (lf 666609717644263436) (lf 14027071633)) (node (lf 7449468967) (lf 83569997725720) (lf 1071967769371410506) (lf 7449468967)) (node (lf 132506252353737) (lf 9150485879449511854132) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248821441) (lf 1026943867054456922) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233365) (lf 100064886997046) (lf 855771900062990356) (lf 48930482233365)) (node (lf 1396180759362289686) (lf 810733699934355484) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6107586635) (lf 100064014467126) (lf 6107586635) (lf 6107586635)) (node (lf 3162407) (lf 1130496975025029142) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732825) (lf 1117002667811340360) (lf 6494019610548032061466) (lf 35736342732825)) (node (lf 141300197630113) (lf 85769021243420) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497435301) (lf 1117018059967332410) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 1130514570432561222) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 1130525565817438282) (lf 155653)) (node (lf 53330676293657) (lf 117657073008716) (lf 999903581216423962) (lf 53330676293657)) (node (lf 5570601027) (lf 1008892085552283676) (lf 5570601027) (lf 5570601027)) (node (lf 129757741613220) (lf 1117024657037197370) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 106507) (lf 83566776221707) (lf 738665112659066888) (lf 106507)) (node (lf 10846928735012479320070) (lf 1117018060974129252) (lf 91266445148198) (lf 10846928735012479320070)) (node (lf 110514207752328) (lf 963864884297777196) (lf 110514207752328) (lf 110514207752328)) (node (lf 1085498367919390896) (lf 1117002666804461640) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 6493929530858903093260) (lf 1812111379)) (node (lf 11745452199) (lf 864774697379168280) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 1026919677798481972) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3219847) (lf 125351439925338) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421454856) (lf 1026920779927552054) (lf 855780696156143636) (lf 10330573015638421454856)) (node (lf 12282388631) (lf 8855247889082935050268) (lf 12282388631) (lf 12282388631)) (node (lf 12765570287405265141786) (lf 963870384271835190) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 137998776467478) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 3359079) (lf 7674476113383164837896) (lf 1204359)) (node (lf 1008911880453062800) (lf 136348770959436) (lf 792721502327144480) (lf 1008911880453062800)) (node (lf 13490495683) (lf 7379508371979579588652) (lf 13490495683) (lf 13490495683)) (node (lf 8121032777) (lf 105560230428736) (lf 8121032777) (lf 8121032777))) (node (node (lf 702640716170477700) (lf 1008889888743620632) (lf 7453277314084833198088) (lf 702640716170477700)) (node (lf 32438747504683) (lf 6641530511643681980440) (lf 104465416650800) (lf 32438747504683)) (node (lf 5436448843) (lf 1026915281496997932) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 1026938369496236108) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 1116987274916986924) (lf 7453205258689818394636) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 1008889885857775640) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14161584277) (lf 8412724202890844700724) (lf 14161584277) (lf 14161584277)) (node (lf 3227913) (lf 123153758896224) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 117657073008698) (lf 720658410730946582) (lf 50031738707987)) (node (lf 1499289) (lf 963856087936090140) (lf 1499289) (lf 1499289)) (node (lf 105784551419033653416149022) (lf 1116992771199942710) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 1130517866417356832) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 5903633718300100444168) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 123151745499147) (lf 7305676355290286866468) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 900814488306401324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574827) (lf 1008911876761583680) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 774704907143184412) (lf 891787498916200456) (lf 1187975)) (node (lf 1351106279510458380) (lf 7895981166252251250712) (lf 999913479236993104) (lf 1351106279510458380)) (node (lf 7449731147) (lf 9150404814656219037748) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 125351439925324) (lf 16712130743) (lf 16712130743))) (node (node (lf 6641530511650192507012) (lf 98961147199499) (lf 909831587729326092) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 1080947480969560088) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 1008906378532044854) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195157) (lf 1130494775062216712) (lf 3195157) (lf 3195157))) (node (node (lf 1946329101) (lf 105558217064459) (lf 792716004769005590) (lf 1946329101)) (node (lf 12953559221) (lf 9150449837458353291292) (lf 12953559221) (lf 12953559221)) (node (lf 6510223393) (lf 109958276907066) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 1130517866820010022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3408255) (lf 7674539163777948139528) (lf 188423)) (node (lf 125905692565667) (lf 1026943867054456839) (lf 7305676356389798494246) (lf 125905692565667)) (node (lf 48933703852101) (lf 900814488574951468) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040706222) (lf 1026930672914759752) (lf 16040706222) (lf 16040706222))) (node (node (lf 3288604689) (lf 85767946993675) (lf 6051198665889813790732) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 7379517368183718068248) (lf 936857581124190278) (lf 8707709976289488486564)) (node (lf 62127843434569) (lf 8265006135112823734324) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941693) (lf 8412724221582542372950) (lf 1941693) (lf 1941693))) (node (node (lf 7896026202252887867526) (lf 98965107228724) (lf 8781325800401094754324) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 7379472334386467536924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287234073) (lf 8412616117599299239990) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 1130500272888872972) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413179532) (lf 963880277192015879) (lf 1071939182069088278) (lf 846764701413179532)) (node (lf 175926222913568) (lf 1080949679992700956) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 125351037190202) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 138000521297968) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3178845) (lf 138004682096728) (lf 548871)) (node (lf 87046201075363972919787536) (lf 123154631229516) (lf 909811793030365210) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1026906484061798428) (lf 13624713411) (lf 13624713411)) (node (lf 7047012391) (lf 7896107289032050409536) (lf 7047012391) (lf 7047012391))) (node (node (lf 1155211) (lf 864774700667502616) (lf 855775197792616456) (lf 1155211)) (node (lf 11879637157) (lf 131950724382826) (lf 7305703380186586021930) (lf 11879637157)) (node (lf 50032947060803) (lf 1008900880974168108) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 9150593976835685220424) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 94563100622859) (lf 6051225687487578062860) (lf 5570256915)) (node (lf 16040452263) (lf 864774699795087384) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069898621072) (lf 98964502839348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3285391) (lf 131948912394330) (lf 3285391) (lf 3285391))) (node (node (lf 88520954929289) (lf 1080963975456096310) (lf 891794095985967124) (lf 88520954929289)) (node (lf 12282290327) (lf 7379517370382741323804) (lf 12282290327) (lf 12282290327)) (node (lf 794701) (lf 1080963973643976758) (lf 794701) (lf 794701)) (node (lf 3260715) (lf 1130496975293464602) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3359083) (lf 5682263782215928414216) (lf 1335435)) (node (lf 2885984291) (lf 117656804606038) (lf 999903581619077152) (lf 2885984291)) (node (lf 13490495621) (lf 9150395803058917769260) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 963875879414054976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139275) (lf 83572212711448) (lf 891817188951375880) (lf 139275)) (node (lf 90067113590792198824411146) (lf 702645109854011416) (lf 96764003287088) (lf 90067113590792198824411146)) (node (lf 5167996941) (lf 9150666019036560490540) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 117656200593484) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 819754097288069172) (lf 738667310608580620) (lf 99516339626131)) (node (lf 132504104607919) (lf 1116976278525280280) (lf 132504104607919) (lf 132504104607919)) (node (lf 1605780) (lf 8855464075059188760628) (lf 1605780) (lf 1605780)) (node (lf 3178765) (lf 1117018059967381604) (lf 3178765) (lf 3178765))) (node (node (lf 10470252682) (lf 125353654517818) (lf 738672808166719510) (lf 10470252682)) (node (lf 12953493657) (lf 85769020981276) (lf 12953493657) (lf 12953493657)) (node (lf 15034212558) (lf 1116992771602710582) (lf 15034212558) (lf 15034212558)) (node (lf 3522869) (lf 1130494776941264932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 6493929528659879837704) (lf 9463472261)) (node (lf 29140078338053) (lf 125353654517850) (lf 855780697229885476) (lf 29140078338053)) (node (lf 963883583311200390) (lf 94565114003500) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523735147) (lf 8855464081656258527296) (lf 8523735147) (lf 8523735147))) (node (node (lf 1695883) (lf 819740903148535836) (lf 909801897425715208) (lf 1695883)) (node (lf 130304007577771) (lf 774702705905336344) (lf 1071978769856446558) (lf 130304007577771)) (node (lf 14027448523) (lf 98961147248692) (lf 14027448523) (lf 14027448523)) (node (lf 66528440295513) (lf 131948912394316) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 47832447000599) (lf 98962086723595) (lf 891789697939456012) (lf 47832447000599)) (node (lf 3691405347) (lf 1008889886529028120) (lf 3691405347) (lf 3691405347)) (node (lf 999917328870719638) (lf 1116992771199549494) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211543) (lf 1130512367248523272) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638235) (lf 105562176700480) (lf 104463671820310) (lf 103914654638235)) (node (lf 12685058205) (lf 900805693421453340) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490593) (lf 117653516156986) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473729) (lf 1130500274902138922) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3539327) (lf 6272613635771236352008) (lf 1237127)) (node (lf 15369347237) (lf 123154631311456) (lf 909831589474156582) (lf 15369347237)) (node (lf 48933166948361) (lf 8412616112101741101100) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856716849) (lf 109959619117128) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 85769020735499) (lf 855765302456254476) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 819738702179123224) (lf 999907975907491910) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 864790092957876276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 210015244697694) (lf 1008923972731666518) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 18143619768341) (lf 100064886734902) (lf 6493947549655459119124) (lf 18143619768341)) (node (lf 12148056213) (lf 774704904928591900) (lf 12148056213) (lf 12148056213)) (node (lf 12691792317210438467608) (lf 900819989488533558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277089) (lf 1130517865075179532) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 109960223211592) (lf 855771900465643546) (lf 2080595991)) (node (lf 17248559295) (lf 8265105201110486532124) (lf 17248559295) (lf 17248559295)) (node (lf 57731139264549) (lf 8456454202) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391821) (lf 138002266832970) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 5460866824533992112136) (lf 548899)) (node (lf 106113677893777) (lf 7114162183) (lf 747685504979615776) (lf 106113677893777)) (node (lf 14161600707) (lf 1080949679992946716) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012188328006) (lf 900825485704495168) (lf 13208400242012188328006) (lf 13208400242012188328006))) (node (node (lf 1155085) (lf 83572212465688) (lf 6494019600652427411464) (lf 1155085)) (node (lf 11879637129) (lf 1117024658312331376) (lf 104465013997610) (lf 11879637129)) (node (lf 99740291233317385855918090) (lf 1116987273641672748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 1026930674659786824) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161191059) (lf 94564040146955) (lf 7305604284502109274124) (lf 14161191059)) (node (lf 35737416622125) (lf 8265042148516679974936) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 8855401024664405458996) (lf 5839151123) (lf 5839151123)) (node (lf 3416479) (lf 131949851967578) (lf 3416479) (lf 3416479))) (node (node (lf 10268876937) (lf 100064887291958) (lf 81370840498196) (lf 10268876937)) (node (lf 105015642742935) (lf 8264961085922410414108) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8855446061760190873654) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 1130517866014703642) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3539307) (lf 6493920521460625080328) (lf 1597603)) (node (lf 11476967587) (lf 1026938371845161046) (lf 891800694129475616) (lf 11476967587)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 8855401031261475225664) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253963) (lf 1116976278524854279) (lf 104462732296200) (lf 253963)) (node (lf 95669055742090) (lf 8412417942723020161048) (lf 936857586895552582) (lf 95669055742090)) (node (lf 12248998395249496195084) (lf 7379517383576880857140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121147447) (lf 131948912263244) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339658901) (lf 98965375107124) (lf 7305676342096147333132) (lf 99516339658901)) (node (lf 106114751766673) (lf 8412679151501408124952) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317923927) (lf 1116991671688314932) (lf 65427317923927) (lf 65427317923927)) (node (lf 3326221) (lf 1117018060370149476) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 131948912001035) (lf 747680007421476886) (lf 18143888236565)) (node (lf 2040001) (lf 7379562406379015110684) (lf 2040001) (lf 2040001)) (node (lf 6510338137) (lf 105559156588602) (lf 6510338137) (lf 6510338137)) (node (lf 3473719) (lf 1130514568150859812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 675614716802023432) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 131950724382810) (lf 792723701350400036) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 7379562415175108132908) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324271) (lf 1116998268758081600) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927837190414745734) (lf 864776899422322716) (lf 999873890375893000) (lf 927837190414745734)) (node (lf 130303739125901) (lf 7084360455804573614104) (lf 891820485338775620) (lf 130303739125901)) (node (lf 13893198023) (lf 98963160514612) (lf 13893198023) (lf 13893198023)) (node (lf 206716307046488) (lf 131949851967564) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84023517546404981246148614) (lf 1026919677798285323) (lf 76972793987084) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 8855464059666025971736) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 8412580088802280210486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 1130525561388253192) (lf 3326231) (lf 3326231))) (node (node (lf 88521223348365) (lf 105562445267008) (lf 891795195497594902) (lf 88521223348365)) (node (lf 12886466742) (lf 8855337961075482624028) (lf 12886466742) (lf 12886466742)) (node (lf 140752589668512) (lf 7114162234) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227973) (lf 1130517867088445482) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9739988966106397196292) (lf 702645113813434392) (lf 720650713075810312) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1117015861950873696) (lf 1071961176059789350) (lf 99517413499013)) (node (lf 57729796874249) (lf 963864884029259820) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792661942320) (lf 963880278534307912) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456905) (lf 1116978477548142599) (lf 7674512144379207122956) (lf 11879456905)) (node (lf 7449485359) (lf 83567984459800) (lf 111057654448202) (lf 7449485359)) (node (lf 123709085573321) (lf 8265042163909842763828) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018049) (lf 117656200757334) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233367) (lf 963870384875814966) (lf 6051252713483388846100) (lf 48930482233367)) (node (lf 65424633159703) (lf 810733698726395932) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087635) (lf 1026920777310109750) (lf 6376087635) (lf 6376087635)) (node (lf 3227941) (lf 1130534358286712852) (lf 3227941) (lf 3227941))) (node (node (lf 18144022470681) (lf 109960223342664) (lf 6493992588950267789338) (lf 18144022470681)) (node (lf 106115557105825) (lf 963856090620674076) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603336999258325028) (lf 123153758814266) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 16845881448) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 6272523563778688778248) (lf 1204357)) (node (lf 123708011454617) (lf 131948912148491) (lf 765699903489130528) (lf 123708011454617)) (node (lf 55530236715075) (lf 1116978477951549468) (lf 55530236715075) (lf 55530236715075)) (node (lf 8121032805) (lf 963875879145537600) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000834017446539126980612) (lf 83571944144920) (lf 765686710423339016) (lf 81000834017446539126980612)) (node (lf 1351817) (lf 136348502573176) (lf 891806191687614506) (lf 1351817)) (node (lf 13826089098) (lf 9150593961442522431532) (lf 13826089098) (lf 13826089098)) (node (lf 2023603) (lf 1080973870188331080) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1026915279751708679) (lf 8781343810401557757964) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 9150485864056349065240) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728707) (lf 98963160776756) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 9150612004428334268512) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 109955995090955) (lf 6493974572352735019030) (lf 32437673631771)) (node (lf 1499317) (lf 9150404801462079504412) (lf 1499317) (lf 1499317)) (node (lf 69825498701903) (lf 8855464076158700388406) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244337) (lf 1130496975696117792) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 666607517547266056) (lf 1409359877)) (node (lf 12013854883) (lf 117656200593419) (lf 87967910264864) (lf 12013854883)) (node (lf 5839118407) (lf 819749697295401004) (lf 5839118407) (lf 5839118407)) (node (lf 15906676909) (lf 105560230543424) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 83571944439832) (lf 882780299661443080) (lf 647199)) (node (lf 26941055131685) (lf 702645113209454616) (lf 1071965575716913222) (lf 26941055131685)) (node (lf 6376005711) (lf 8264961099116549947444) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 123152416637004) (lf 974935) (lf 974935))) (node (node (lf 99516339626117) (lf 900818886352863243) (lf 855780695619272716) (lf 99516339626117)) (node (lf 16174686353) (lf 963853891597418520) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1116991672091082804) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 1130480481410842632) (lf 3260687) (lf 3260687))) (node (node (lf 1946378261) (lf 8456192011) (lf 765694405930991638) (lf 1946378261)) (node (lf 172627285393450) (lf 8265006121918684200988) (lf 172627285393450) (lf 172627285393450)) (node (lf 53332690018337) (lf 109956263641146) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 1130500274633703462) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 5903651732698609958920) (lf 13221666949)) (node (lf 11611185315) (lf 8456454151) (lf 891802893152731172) (lf 11611185315)) (node (lf 44535120453641) (lf 8412580083304722071596) (lf 44535120453641) (lf 44535120453641)) (node (lf 16108085422) (lf 1116998269160849472) (lf 16108085422) (lf 16108085422))) (node (node (lf 3288473613) (lf 85767007469579) (lf 1071931485487693832) (lf 3288473613)) (node (lf 130304007577741) (lf 8412526029114077249560) (lf 909835982286176326) (lf 130304007577741)) (node (lf 16040714439) (lf 7379562419573154644020) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 117654858448982) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 1080962874132037643) (lf 6493929535256949604372) (lf 118209782161559)) (node (lf 819754100241744018) (lf 1116976278525526040) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882121) (lf 900819986133090358) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 1130491476795719692) (lf 3162395) (lf 3162395))) (node (node (lf 720662262378037388) (lf 105562176995392) (lf 936831191771381782) (lf 720662262378037388)) (node (lf 1581121) (lf 85767947386908) (lf 1581121) (lf 1581121)) (node (lf 827491) (lf 117653784674362) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 138001461411888) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 810731505138958360) (lf 6272631650169745866760) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 125353386131556) (lf 891803992664358950) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 94565114150956) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057660081) (lf 1008916274136957000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 85770362912779) (lf 8781316788803793485836) (lf 14027202705)) (node (lf 11879702699) (lf 1116976278525132824) (lf 114356189331536) (lf 11879702699)) (node (lf 123709085524113) (lf 900818889976905780) (lf 123709085524113) (lf 123709085524113)) (node (lf 1157561459784024256) (lf 123152416637018) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 48929945329673) (lf 1008906381149601846) (lf 720657310145576980) (lf 48929945329673)) (node (lf 11437512780695877238806) (lf 7896017197248293535772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586587) (lf 963870381855916086) (lf 6107586587) (lf 6107586587)) (node (lf 3211559) (lf 138001461198870) (lf 3211559) (lf 3211559))) (node (node (lf 53328528777241) (lf 1117002668079775816) (lf 855777398023864346) (lf 53328528777241)) (node (lf 9445602264933595480224) (lf 1080949679992815644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 129757741859012) (lf 125352782102586) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408215) (lf 1130517868967493702) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 138002266128458) (lf 286725)) (node (lf 87045020344130017658339344) (lf 6040420363) (lf 104463940255770) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 8855446047466539712540) (lf 5033746499) (lf 5033746499)) (node (lf 7047241767) (lf 131949851967546) (lf 7047241767) (lf 7047241767))) (node (node (lf 221195) (lf 83572212318232) (lf 8781388844198808289288) (lf 221195)) (node (lf 11745419427) (lf 1117018061242564708) (lf 1071947978161979430) (lf 11745419427)) (node (lf 114362699792520) (lf 8265105209906579554348) (lf 114362699792520) (lf 114362699792520)) (node (lf 9445818464107209818288) (lf 109959619231816) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5570207763) (lf 94561892663307) (lf 7305586270103599759372) (lf 5570207763)) (node (lf 12819226795) (lf 8412580072309605793816) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 98963160662068) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3227907) (lf 1080989262411497562) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929301) (lf 100064887128118) (lf 891817189756682260) (lf 88520954929301)) (node (lf 12819292327) (lf 9150395794262824747036) (lf 12819292327) (lf 12819292327)) (node (lf 794715) (lf 1008906378532306998) (lf 794715) (lf 794715)) (node (lf 3162411) (lf 1130534358420930582) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3408231) (lf 630578720528236552) (lf 1335431)) (node (lf 1008911880453030032) (lf 9060728908) (lf 8781442900588476366880) (lf 1008911880453030032)) (node (lf 125907571876035) (lf 810742496027377708) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642341) (lf 1080969471202000960) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774698310208405636) (lf 1026904284635267079) (lf 792708307113869320) (lf 774698310208405636)) (node (lf 32438613270563) (lf 702645108646051864) (lf 891809489148756016) (lf 32438613270563)) (node (lf 44535388921869) (lf 1080958476085968940) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 117654858416204) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 94566456066055) (lf 855774098549407756) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 1026904284635693080) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1720516) (lf 8855446060660679245876) (lf 1720516) (lf 1720516)) (node (lf 3260681) (lf 1080987064327864416) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 9328869434) (lf 8781370837496880168982) (lf 85231410240267290920763402)) (node (lf 2039991) (lf 85767947239452) (lf 2039991) (lf 2039991)) (node (lf 123710025162959) (lf 100064014712886) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391797) (lf 137999447425056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 6051207670890045292552) (lf 2483200005)) (node (lf 1351717) (lf 123154631229530) (lf 7453250307880231714852) (lf 1351717)) (node (lf 927851487757353094) (lf 94563100737580) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856929871) (lf 8855446067257749012544) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433745) (lf 810733703893778460) (lf 8191246156226359771144) (lf 1433745)) (node (lf 1351104630041640972) (lf 774702704831594520) (lf 122058542137432) (lf 1351104630041640972)) (node (lf 6375989319) (lf 819754096684089396) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 1080989262411497548) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 98965375254580) (lf 104463000600588) (lf 1237015)) (node (lf 3959857203) (lf 1116976278525394968) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 1026920777309962294) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 1130496974085505032) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 105562445021248) (lf 891817189890899990) (lf 10477894764999764770828)) (node (lf 12953559213) (lf 864776898818342940) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 1080973869248479290) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 137999850078246) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3441023) (lf 693629115311538184) (lf 319495)) (node (lf 125906229436579) (lf 1026943869403299936) (lf 7453250308979743342630) (lf 125906229436579)) (node (lf 57729796874309) (lf 7896107278036934131756) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 109958276939848) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 85771235835932) (lf 6124985642184786214924) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 819738700165857304) (lf 999907975236354118) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 8412580087702768582708) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754267504828) (lf 1008923971389489238) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 963870386017198214) (lf 98964502642699) (lf 5903651739295679725588) (lf 963870386017198214)) (node (lf 169328347742228) (lf 774704902915325980) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769369) (lf 900819988146356278) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 138001461116940) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 963880280480464968) (lf 6051252716781923729434) (lf 2214846491)) (node (lf 12953575613) (lf 1116978477548535836) (lf 12953575613) (lf 12953575613)) (node (lf 15369789603) (lf 7114276922) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 1130534360165761072) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3195229) (lf 138003608305758) (lf 155659)) (node (lf 87046201075363972785569808) (lf 125353386082380) (lf 84669375381530) (lf 87046201075363972785569808)) (node (lf 14161584323) (lf 8855464061865049227292) (lf 14161584323) (lf 14161584323)) (node (lf 7449894951) (lf 900825484630753344) (lf 7449894951) (lf 7449894951))) (node (node (lf 1269899) (lf 900803497418096664) (lf 7305658325498614562824) (lf 1269899)) (node (lf 1368229) (lf 136348770959466) (lf 792726998811541546) (lf 1368229)) (node (lf 58829979623499) (lf 1026915279752085548) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1008916276150272072) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 963864884028997643) (lf 6125012663782550487052) (lf 10134659219)) (node (lf 16040583343) (lf 900803493458673688) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 963869282344288308) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 136347495776346) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 1116992772206690358) (lf 891794097059708948) (lf 10268893321)) (node (lf 16577388711) (lf 819740899189112860) (lf 16577388711) (lf 16577388711)) (node (lf 794653) (lf 1116992771199811638) (lf 794653) (lf 794653)) (node (lf 3375405) (lf 138001461231642) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3391851) (lf 5903624711100845686792) (lf 1597579)) (node (lf 2886000675) (lf 117657073041494) (lf 104464342908960) (lf 2886000675)) (node (lf 125907571875973) (lf 810742499382820908) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076801067) (lf 8265105220901695832128) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 139271) (lf 1080947480969019399) (lf 936853185225162760) (lf 139271)) (node (lf 90068884478223274941366282) (lf 7895909108658213191704) (lf 8781650074967428808752) (lf 90068884478223274941366282)) (node (lf 5436448837) (lf 1080958477025542188) (lf 5436448837) (lf 5436448837)) (node (lf 8523817079) (lf 123151745499212) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 819754091852234763) (lf 738667311682322444) (lf 10537312403)) (node (lf 12953460909) (lf 83571340050456) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 9150611980239078457396) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 125352782151780) (lf 3195149) (lf 3195149))) (node (node (lf 85772310036618) (lf 7114014727) (lf 738672809240461334) (lf 85772310036618)) (node (lf 1482905) (lf 1080949679992553500) (lf 1482905) (lf 1482905)) (node (lf 123160269340878) (lf 900825483422728250) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359031) (lf 1130496975964553252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 855766401699463176) (lf 10000343173)) (node (lf 55528894341157) (lf 9060565082) (lf 7305703376888051138596) (lf 55528894341157)) (node (lf 1646665) (lf 1080958476085575724) (lf 1646665) (lf 1646665)) (node (lf 7449960527) (lf 9150611986836148224064) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433735) (lf 819740903416971292) (lf 909801898499457032) (lf 1433735)) (node (lf 103915460059301) (lf 8855211858086892765208) (lf 130854635290728) (lf 103915460059301)) (node (lf 14027448519) (lf 98962086772788) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264484952) (lf 136347495776332) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 47832447049751) (lf 98965375369268) (lf 8191246158425383026700) (lf 47832447049751)) (node (lf 3691405331) (lf 9150593950447406153752) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568553951382) (lf 7379562420672666271798) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227927) (lf 1130514566271811592) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 105562445135936) (lf 1071961174986047510) (lf 86322065875085)) (node (lf 12684992669) (lf 8265042150715703230492) (lf 12684992669) (lf 12684992669)) (node (lf 141302345375905) (lf 6040420410) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522881) (lf 138001461362730) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 6493974564656153624584) (lf 1368199)) (node (lf 12148056197) (lf 1080987064931844192) (lf 104464745431078) (lf 12148056197)) (node (lf 57729259970569) (lf 900814490588217388) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 963880277460566088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 85771235967004) (lf 7231790286609372577804) (lf 11879456909)) (node (lf 1433647) (lf 9150404799263056248856) (lf 8781650087062056714310) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 900818886621462580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 210015244632158) (lf 8855464093750886432854) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 13745439023113) (lf 864791193341919286) (lf 855768601528057876) (lf 13745439023113)) (node (lf 846776247694688404) (lf 8855211860285916020764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691900407449987498008) (lf 963870381587398710) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3293473) (lf 137998105378828) (lf 3293473) (lf 3293473))) (node (node (lf 6375596059) (lf 1008916276754251848) (lf 7305631313796454940698) (lf 6375596059)) (node (lf 106115691323553) (lf 8412679153700431380508) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 1026943867054456890) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 138002669486160) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 5682227753418909384712) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 7114162187) (lf 8191102054232423186464) (lf 123705863938193)) (node (lf 15235342531) (lf 1116978477548781596) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012188327974) (lf 8855337980866691924032) (lf 13208400242012188327974) (lf 13208400242012188327974))) (node (node (lf 42334217805837) (lf 963853892201398296) (lf 7305676339897124077576) (lf 42334217805837)) (node (lf 1368201) (lf 131950456062064) (lf 1071961176328224810) (lf 1368201)) (node (lf 99740291233317385788735498) (lf 94566456442924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 1080973869248757832) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 94567328858156) (lf 7453178237092054122508) (lf 10403111059)) (node (lf 62126769446959) (lf 8412616101106624823320) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586627) (lf 9150548929844295155764) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 136347898544218) (lf 3449251) (lf 3449251))) (node (node (lf 10805780617) (lf 105557411708939) (lf 855768601662275606) (lf 10805780617)) (node (lf 135802505322663) (lf 8412535038512355262492) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 9150593966940080570422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 137999044902938) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 855765302187819016) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 1080981567373705302) (lf 936836690403262496) (lf 12013838499)) (node (lf 5302198343) (lf 819749696221659180) (lf 5302198343) (lf 5302198343)) (node (lf 1630361895557480490) (lf 963875881829974080) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647179) (lf 1116976279532273688) (lf 1071961174046523400) (lf 647179)) (node (lf 94569476931722) (lf 702645111867277336) (lf 108864402554950) (lf 94569476931722)) (node (lf 1695823) (lf 819754093328646196) (lf 1695823) (lf 1695823)) (node (lf 1040503) (lf 136347495645260) (lf 1040503) (lf 1040503))) (node (node (lf 10537345173) (lf 864790088797028363) (lf 7453250294686092181516) (lf 10537345173)) (node (lf 132504104607917) (lf 963853890255241240) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 98964503085108) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 1117024657037197418) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 131950724382778) (lf 8191102048734865047574) (lf 18143888236557)) (node (lf 16711688345) (lf 864776895462899740) (lf 16711688345) (lf 16711688345)) (node (lf 6510338129) (lf 1026926274868150330) (lf 6510338129) (lf 6510338129)) (node (lf 3522871) (lf 137999715991588) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 8191029983444245594120) (lf 11074117765)) (node (lf 10773348927599370608674) (lf 136348502523994) (lf 104464611344420) (lf 10773348927599370608674)) (node (lf 40136939708425) (lf 864785691555921964) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735119) (lf 105561572851776) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 864776894657298443) (lf 74773770731528) (lf 1187857)) (node (lf 97318390243469) (lf 7379508360984463310872) (lf 936856480538820676) (lf 97318390243469)) (node (lf 14966972619) (lf 1080962874132086836) (lf 14966972619) (lf 14966972619)) (node (lf 17249018103) (lf 136347898544204) (lf 17249018103) (lf 17249018103))) (node (node (lf 84023517546408279848181766) (lf 1026919680415924276) (lf 5682272796012252938260) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 9150611964845915668504) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 864791191127326774) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408153) (lf 137997836943368) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 1080969472745799744) (lf 8191246163922941165590) (lf 103914654638229)) (node (lf 12886466734) (lf 9150485866255372320796) (lf 12886466734) (lf 12886466734)) (node (lf 1153045214564843680) (lf 131948912148538) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293509) (lf 1130525563669954602) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760533807327459983364) (lf 702645114081869848) (lf 8191075019440519381000) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 1117015860944044043) (lf 7453376409769309945894) (lf 125906229502117)) (node (lf 57730333745161) (lf 94564040409132) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792259289136) (lf 8855401035659521736776) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 666609716570521612) (lf 14026940553)) (node (lf 3154468903) (lf 83568923983896) (lf 1071967769371279434) (lf 3154468903)) (node (lf 132505178595529) (lf 8412616116499787612212) (lf 132505178595529) (lf 132505178595529)) (node (lf 17248952545) (lf 1080981566769725526) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945346057) (lf 963870385144250422) (lf 6272613642368306118676) (lf 48929945346057)) (node (lf 1396146124410372118) (lf 7084360458003596869660) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6376087627) (lf 100062672289846) (lf 6376087627) (lf 6376087627)) (node (lf 3260709) (lf 1130491477466808342) (lf 3260709) (lf 3260709))) (node (node (lf 35736342749209) (lf 109960491778120) (lf 855775199000576026) (lf 35736342749209)) (node (lf 12953460897) (lf 1008892084881145884) (lf 12953460897) (lf 12953460897)) (node (lf 1603338648727093284) (lf 125351439925306) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162451) (lf 138004682752110) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 6493884492663606050824) (lf 1335429)) (node (lf 864779649611399312) (lf 131950724382796) (lf 765699904562872352) (lf 864779649611399312)) (node (lf 55530505150531) (lf 6715425585324827770924) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047258185) (lf 105559156686912) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293082253) (lf 83572212580376) (lf 8781415865796572561416) (lf 95118293082253)) (node (lf 1450121) (lf 136347898544139) (lf 8781541985277836836906) (lf 1450121)) (node (lf 13624688778) (lf 1008900882987483180) (lf 13624688778) (lf 13624688778)) (node (lf 2056419) (lf 1117002667207360584) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 94565113888779) (lf 6272613637970259607564) (lf 1220629)) (node (lf 62126769446929) (lf 900803496814116888) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 1080962874132348980) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 1026943868799320160) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 109960491499578) (lf 855771900197208086) (lf 50029725442067)) (node (lf 1581239) (lf 819740902544556060) (lf 1581239) (lf 1581239)) (node (lf 69825364451415) (lf 9150611981338590085174) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 1130500274231050272) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 8191020976244990836744) (lf 2483101701)) (node (lf 15235080355) (lf 117657073336406) (lf 1071944679627227168) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 9150404810258172526636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957302001836) (lf 1080969471202115648) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 647215) (lf 83571339624459) (lf 882780300735184904) (lf 647215)) (node (lf 26941055131661) (lf 6641602569237720039448) (lf 111063425810506) (lf 26941055131661)) (node (lf 7449747535) (lf 8412535051706494795828) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 1080987063388209228) (lf 974903) (lf 974903))) (node (node (lf 10537312389) (lf 900818890849321012) (lf 7305703363693911605260) (lf 10537312389)) (node (lf 132504104607889) (lf 1008889885857890328) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215151174) (lf 900819985864540214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293455) (lf 1130485978969063432) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 9329164346) (lf 765694407004733462) (lf 18143888187405)) (node (lf 172627285393434) (lf 8412580074508629049372) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332689952801) (lf 963880277192015930) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 138001461329958) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 6493947543058389352456) (lf 13221798021)) (node (lf 12148056227) (lf 9060728922) (lf 909817290588504100) (lf 12148056227)) (node (lf 57730333745223) (lf 864785693569187884) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957436039342) (lf 963880277192048712) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2214731785) (lf 85771235721244) (lf 5534689831825006821388) (lf 2214731785)) (node (lf 103915460010125) (lf 8855247886883911794712) (lf 909835983359918150) (lf 103915460010125)) (node (lf 16040845519) (lf 864790089602433076) (lf 16040845519) (lf 16040845519)) (node (lf 2056381) (lf 1080981565830021206) (lf 2056381) (lf 2056381))) (node (node (lf 118209782145171) (lf 1080962875944468532) (lf 855766402504769556) (lf 118209782145171)) (node (lf 1482805) (lf 83571340296216) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 7896107283534492270646) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 1130493675819008012) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413228692) (lf 105562445430848) (lf 936831192845123606) (lf 846764701413228692)) (node (lf 175926222913568) (lf 1008892084881031196) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 1008923970718318650) (lf 7181475939) (lf 7181475939)) (node (lf 3260743) (lf 1130512369932877872) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490135177) (lf 819738704125280280) (lf 6493992579054663139336) (lf 13490135177)) (node (lf 1368103) (lf 125353654567012) (lf 909818391173873702) (lf 1368103)) (node (lf 114912455614601) (lf 1080958476085723180) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 1026930672914874440) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7674638256168252833928) (lf 810742494416699403) (lf 5682272791614206427148) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 7379562404179991855128) (lf 122052770775128) (lf 11879702695)) (node (lf 132505178546321) (lf 963869282075770932) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162371) (lf 1080987063388209242) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 1008906378532012043) (lf 855777397621211156) (lf 48930482233353)) (node (lf 1396180759362191382) (lf 810733700873879580) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6107521051) (lf 8265105215404137693238) (lf 6107521051) (lf 6107521051)) (node (lf 3227943) (lf 1130514567211335702) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732817) (lf 109960223506504) (lf 7453250302382673575962) (lf 35736342732817)) (node (lf 1597507) (lf 1116978477548650524) (lf 1597507) (lf 1597507)) (node (lf 129757741858980) (lf 131948912394298) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424599) (lf 1130525565549002822) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p34523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c11782f7050a1dec3bf87010e121e6439d93cb1fce4f7c19053cb81720ce41f78fab2796035425b84d10182039c80553cb9f561b7c046808f1ee207847cc81b711894ede04493cf27ae01b405c93b727a60f6c1b883951f96019c11782f7050a1dfc384873b0182035c9ef83ef1f56036c0738f71201602349e580d51f3213342c19008a7bf035c7f380dd01c23dc47ac808d009a029a9e9c0cb01a64f2c9e953cfa79e4f5e05c8f8727ae40449ef83d701a60c1c2d88fdb0a5e4f669ec93b5820204249da53dfa7ae40447c3806501720f749ee80c70196034c1778301060e3f9c7ed808927b74efc9e08fab265a402a9a1c09326854f5e7c3806501724edc2cf93d70116160c7cc808f03624f340808fdb27b20f749ed93dd873e0f6a9edc08f035a02e406380d305de0c047f393bf27923eac06e81cb1ee14f6603283d507ae0dc4177830b02b23f2c3a9822f050a1c3c3c153d78b32167c2ca86db0d421a5c804809326b2155464385791f3206b40d880330942034c26683d727ab08642eb53d39f32160c24e9008a7a32194417c85f105d4f3e1c483d4a79b0c1c15a40b9a01a3eac05c8f9903da3e1c1c493bd87d60f5205cd00d1f5602d4058808f035a07240d981cb1eea3dc402180990e5e1c143cd900d1f5602ec05880b907ae0f741f783211fcd40360f381e91f323e1c0cec08f279505561178284817302ec05c80cb01a60c2c1808307279a3f2c7f38fdb202208bc2d885ad0a5e06741ea8371050a1e043868751277a3e640d88101022e04447c38f7502aa05c480653bd83da31c61c48f86833b02ec05a80b107ba4f3c1908f990f32079c3808fab0f0e086415681a3033a2daa028cc7107aa0f7441f93bd0196034c177830b06020c1c7e58fe71fb6019c117808900a202c419087990e021e1c15693cd202216b49e78f990346079c0ce8fab04322daa9e7c1ad0362086408b8fab03d23e1a9e6c1f103de3e1c7cc93cb822e06c2028c3dd277e3eac9e0900b265a40449db93c901ba03847b88f5900a2029a9e4c321278f03049e2c7992787216c39b53c181d20c843cc87010e6e030425c84bb27654efe07283210f321e7c380870d0e6e1db406093b7202216b42d9820b03664ee40d68f98a77b31c41ed53bb881a17f29dcc1b3036a06dc7ba8f7100aa028a9dbc4c709864ece8019359201120fe06383da8e331c6441f40518dba1a7c02880530c05404e35786eb19174c4c3674c718dba1b6c34f8697201a322c9d985fd0db2404c638847108be402c9979002a76b4cdc7cc4c8b8712322a9d9c6a1276310ac2935337811e06c2645c3871f96403436e86db0d421a7c34b8f870bfe17f4809805f1916153c2a884db26b24cbc2d69009266e402c34083eb07ae031c0658301014e3f9c7b8866f094e31fa645cc8b0a6e14e48089003275f136c2d84c8b8dba1b6c31286210c1a319c645900308f60a6434353178d5e4c5a625c6a10d2e111c22484db0a9d30ee26d85d08e2f30ec1c487169877323c6508c3b26b240242478c7a98773e1c80686a10d2e1544801853919111c5e1ea8c3b194a1aec3758c4b0696403443387170f660fac1d9837b1f5605d456553ad861e0f5a3dbc4d30cc91c7638e87b6a6f34de43dc423d847a08fc35553aba7164e669cc8860a753047c0cc53a78d5e1bb29b9d3730f714e961a393a38da64e861b1939f909e4e7642f87a6a737214438b87cb07c14e6638f884d0da54e5e35e84390a7d4e5608f8362a7271bc436c53918d5e1b4a9c7c237006d4e3638f87c6a70f146c9c3538b8d761bb29c4c20507c54e1e0a08528a70b1c7c3e383e2a7070f8c1bd93818f8e1ebe43187aea6ff146c9bec1370a511ea63d483e30e2e1f2a9bdc86126f3218c3d25377868a0d8a9bac07f090d21260a6837a8eb3212434a471b8e361d629b9c86310994dc637283fca6df08642ec536d8e2e1ecc1bd47fb90c61fea9b5d3690d550cfe42987a8865b0cfc19680d4a6d300c401985e8a6cf1b042ad9365829a15029b1c30505654d8634c935f8de61b623e9c423002e1f4c42d86fea6bb1ba4338850d90c2218c41c45038a060324286535b8d760de29acc09309aa104c2505357830e043c0a25355a6aa186c30e8ed2a6ab3b243108ec6a6a74d4c868845b21894d4e9a590d308be430a9a8c77b269f216c3cc534d878e1b9a9a5c47108b243229a4c071088d4d1e03580f3032202023efc7df268b20dc3a84239819a034401b4237846e08e4355534389ae12829a0c0710db21b0c226533f8d021a2c181933d89be035299dc4d10b514ce606282248aa7216c3f7454d8aa61a6c2a653378db617622e7c5cf0dcd4cd62e486e6a6673d3c2c18f54a6634cbc2a6449b8126103424d532f899e01c423d840b088d4cb62e584d10b594cae03584cf08fe111a994c06b01ee1204040449b899a126a133c27b04ce00da993c6b50ace1b4a992c3cf0dcd4c8e1e486e6a6430c2415a531f8da217cc98ec84f103b217c40e531b8bbe1a5298cc4f509fa035298bc6d1262b1bac989c84d2623218c430530f8d66158436941ab823606aa986c6b50da54c2e28e851f006d4c2618d8676a59b0d2c1de5271a59a4ae43099270a60f08ec182828a9c5f38bc2ac855d1c2138be70685631c5d4c169828d5f0ac635fa982c5590aba358a23cc43908f1) (ReplayFast.packedGroup 6 0xae415d8031266e3e2c0f68f711f3603949e3866b1f915006a00940ca8233f0c3098ffaa81b4f04a06941128323f0aa0dc85d0e5d4f1e9e38322a8334f040289417a6b23f043048fc8a82b4fec343541180a25034305941126b2401aa08c0512003184c3059000a81b06749e08051281a3e2c3058f96814f0234053540d80a25034318857f28211c7e38f88610dd9504636e86db2821504e988881aa79b1a549e6881aa8233c4432486831e19503e20d8526a81b06749eb805127e60bd49e08fbb1f1a019c3098fd126b24fd4a068fd31fae13140f7858301821cdc39c873b0e021c1438487990ebe1f9c3bf940f28220a141b883d507ba0c9c32486431e21504615d86131fa24d647e984c50dba1b6c0088015045606a424b84931f5e06cc321864d012e3c545318f630d0e03c402b80a2a81f019c26282f501821ce438287e70e6e1c043cc8f87064600543218496a81b01b406b80e501d2038406e8f9d1faa3d1c7b1818d009a11fc04047a18f421dfa053c0f1014d4fd626d93f4a817024c24e54098e6e216c3965407811a013405154058126133424e53fb899a4fea389c0c10e261d02a01c73b01815006183838907b54ffe42587dca7fb1c3c19153fb811a12729fcc03105714fde9e98f9ea7eb15242d853f3a78201449f8cfbd0c163f929f7d3591ffd4fb603a800502a10c9619280c0a7d7026419093e98e5e4f9e42e879aa7cb024c26680d48e7f1cfc06053e390961d3a72dce5b0c9a394a9f0c74f0f43212c39d473f8e7a4d140a843258e7e0c94387c70f0f413e0e0f681ef1f054f5e04380891f193d4607480e11ea14f0e04680a6a7830c2c9dac38707b54d467c681ed1ef5403642d874aa00701949eb4ff980ca00fc06f81731fb701d47e5c0c11f734f0c3904717906e1d8a028c6df0dba01449e0808d0e2e02c418593dd05ca08ec15c433587d20e1c1ea40b18e2e3ee47e5822b00ce014415d86df0dba0cd405880bb201a3eac1f78fe705ca0c1c1ed83d706e20f749a8433580a20cd47f38301065e0f5a19ac7171f723f2c11593c1011a014415d86df0dba0c4c1728307057200c499b8f99010e0cd47c380e51ee23eaa19ac3072782023415c8027066a12dc06a4f8785e6019c06093c90e760f7438483d50efe0dc41424f7582aa0f741b883d48e2f4f0438b81b300ae0cd4638c08d01491c5e38b816b27823fe47d593d31f32400c1b8829d1eb2018c02882d71fce0b447ed82f118e21c043a5877b02aa3f2c1ca8f87276a07b40a84c718e2e05ac9e0805105ae3f9c14e8f5901c2018c7fc8fab0e4201d401e81931ee91c5e80183712782014416b8fe7053a3d6407080631ff23eac1688fdb05e20cd438b83d7043e0c2c0ea8fcb1eea055401e877b0e021c8403a816f18e11c5e7fc8716a7a7072c27250039ff24ef47d54ff9a0064f0402882d11fb64f7c1858fcb019e0b5c7f382f101124f4c1ea83dd1ff14f4e9e0805105ae3f9c1688fdb045e0bc41b893d318e14d46190935105094f7e1ed839f07ad4f7618093db87d20f5a9ecc85d0ebd4f06028900906020f5c02883e920131b7c36e82e905da024418393c0866b014436f86dd0186031c1eb833520120ba417693c1846a0ae2804c051018e0f5c19a8fe707ba20fc06480c3057603c407680eb093a402c7d58f59201240341c3806301163f2c17993c0a79f216c3ed53bf90ba1ce21f7c30107de0f5a9dcc7670411139604781ac80a34f2c7ed80510046009403580c5019e4cdc7ac83d71ee23e641f48fab277213947f34051a7963f6c9df8f711f5601447f383e907aa0dc41c483871f0e3f2c032822f05ee0a6414f82851f723d643bd803f01be05cc380872100e93dc61f583d680a34f2c7ed8051057a3ee415f8f7100ae023417893bf1f56403414e8f5909ca06cc051883f035a0dc41c483871f323e1c7e58109045e4f3a9ebc10901821cdc39c873b0e021c1438487670ebe1d3c10481a90b2e054a272c2f101120f6c1eb8389070e0f747c38fcb02e613929dfc05127963f6c04480c701960bbc18583011f963f9c15e82bf1f723dc402b80a303664efc1ea83dd07d63eac7fc9003853a3d627fcc4e502d605e40b98f751f0e1c36087816089cb03948068067040e1d9c3b5876d0e021c2438687370e4a1e7c060807d00ea0c9c21b84e50082400c805932f1ff14efe06380cb27963f6c02883011fce0af47dc82bf1ee2015c051830b1f9608bc177837107123e1c14e8f5927a63eac0e581d5277d4f4e03382850ef61c0439080e1201a4f3c0b9800500e94f3e033817302a20a143a888370f014efe7cc810903da019c7ba829d1eb205bc01e80e1276f054403a931b8e96216c39042ab8ed202e642e874480a30aac1ea838900a2325c15583d501724f2c7ed8f8727b20e9c1d286b9192a2b1c3759313261d0aae9ee83dd27963f6c0288c4919220aac48b89130172022498d405181724f2c7ed8089276e249c4958c5319560aac02883dd27ba4c6e06380d306023f9c9df871787d63eaa028c3d507124f2c7ed93b707aa32ac62980b900a21c5c7c393d9074e0e741d28511196230bc56986b3261e0d1c98d884d279b218c42253cb81224f329dbd3cf07ba4f5c05c8089276e40449e580c70196034c177830b06023f2c7f3806727b54f2e04483dd00da0f6c1b883951f96)) (q (ReplayFast.packedGroup 6 0x3b9a9a3c6db0dba035433080f10d1536e67ee8fcf05e20224072892101a612847f68db9061a3efc11782af0cb61e2433393469b733f747e782f1011203946dc8ff69ff306747be81e901ca019415c80d305de0c2424e8ff71fda022c6dcc4c51a934f1c3358ff48f0f24840ce8f7d00ca3f740d881ad27a600c4019811103663d9c7b9808501ba010c04c872f0e5a217442d87390f361e1c6a482b901a60bbc18484a106463fdc7f6866d098a3fbc060932d03e23fca6a4cf67010a3f747e782f1055e08bc1168fbf051e3ec266acfdd0dbe1b6c1ee83fd036206b49e98031022206cc7b38f73010a037402180990e5e21743cd832105de0bc415c8fce99531e1c9a78320994f0d8c57dc11f0a51248636f86dd012202341748920851b049c14683e9024e0a34392d41f07ad0a367c7869f05321b742ff819d0d461a5c14983990db63fd4392828d187a366c1998da30c4e1b646d2428d851a0c4c1a5877b077d1c9634f82990dba17fc3928c5f1c960ccc30d8e528ef70f849c687b88e4b0cbc1da833b194e32843138ca8851b3134199832f06520f5c6ff869f0dba0a642ff8df70c363fd2093d3df0e4a0a347c7819d06261a8c34f86970dba0a4c14c83990bfe35246fb81271b720ed41d5833b1c0233543bd8dfe824f0aec6ab819d07c23df47e78fbf0f920bdc1b9939d024d1c9614693df1f6e3f7415d8d5713661b7c36d87251b720e7c1da83ab07660ff46a48e0119aa2bec1a281ad27a608647c48df1048e4c9c4d7d39f06c11c9618c83150576355c0ce89b1135e3df47e78ff9057a0afc7df8fb11ece08bc14e942305623d2c7b9878b284a05bc425872500e93ede9ef8f8e8f03199c32d42a58d72166c3764291a75a0c72146d3df1f6e0a443dc88630f8e0a347ee82991f620f843c0428d9f6e3e3c0ce8f7d0576355c7e782a505221ee443187a5057a0afc7b394231ee6040c1469421868e0d827dbc2910f72218c3d282bb06e20d2ca108fb71aae3f3c15281271f7e3fe614782931f620af47ee412786e23edc15d8d571f9e022409382bd05823f747b3829f1ff23d2aa13d40b1fd93fe6077819d1efa023c0d893d3004a00cc7d081e91ff212dc06a84a1060650667f684c51fed355e0478d56824f023c15d8fb106c20a7414c8f4b1fba049c7b382bf1f9e08d415b412781c250940ce8f7d28463dcc081816f1a665064093542186e23e3c7dbd41f07b5355e15b8ce980624cda660c46f008201e23c0c69f0dba17fc3c08d571b36093c6604781873e0e74674824f1c951dee12786271f6d1d1630e931e85230efc1e0835106960d1c152828d851a4f7c15d8f8f1e9606747be87451ece03aca03942303963dcc7d0816d033a3df4075940703963e840f494231ee601940a8874b0ea2216c41b87430f02049c0aa80471f7e0a447d8474585820afc7d8829b1fb90a36a108f8f011e06747be87451f4206c49e981111ece3dcc06c816f05191d160ce8f7d01be05cc146d42500c601d4390872310b621743bd874502aa3efc0938f6705820afc7d8828d1fb9049e04794231ee6049c0d981aca847023ca115425811e00ec01e8f671ee6508e08881cf035d5086a0f83d719830e7c1d58cc0a7bf4f7ca0fc30f06020c72a0ec34b077d21864318861274d50663a2885d0e45505e1a383bf0f72218c42686d0a6674ccc7a0540d8d161982a00c4d301a94fce17882f31f753f260368fc8a7cf4004803c30f27bd4006189831c9f930e240b04d37868e34da7d7c2af01824efc3c44f899f123f247b14fa99fa64d647e84f8781220c1c15a82b9057608a47c347a18f4205527cbc84b0efd3e2616182bf1f5d3e163b58f7590961c92699c0671a653dbe0b982069ea3019406093e102b13cf607480c09a6f0d849bc83be8e2b218c3dc470181c203747a893fb1e790c769e0831d00a21c049e08051063a1c549ac90008e2b3f0c30590068e130c1c1eb470581a6502a380d4171f85184607280e11e850c769f980510e2a1844072831d07d63ea218ec6110e2a3e2411780510c62019c04593f305ea1b7436d83d506e205543be87050f120abc18c831d0d06394a308c0511f1218c47c28715098a022c9f982f50c2207a40f68701057e3ea43058f6f27a63e5a380c22f00ce0abc3c387890e021c143cc877d1eea0c82308c22f00ce0bd47c380c1057a1cdc39d87010e121e643bf81550c22182c1b8837307aa0f741da83ab064e192469b8f3926a30d847ecd39f0da13e2602887151f124f2c3058fd89f133e1438a806700a21314045940127e60bd436f86dd057640247c482e5053a3f647a3866b01c24f1c0f4935127a63e727c4d009011a0aec7c2871500a2131404593f3060e0ae47b8803104524cdc7c48f8701ca3ea63058fa89f1307a40f68f889f0b1c5402894011f094e863c49347a7ce0c8a7c2c60b1f093f2615e8f5e9cb7013c9a34d33807a01d238ac05127824fcca00940d1f7618c4a0c8f9b07d60f541d3839d0e291e9e9d086d08e2b1b7436d869f0d063f243358dff1e6e34cc72d861d068e0f8c79587c90bfe1c5412387a706c1506602893c127e65004a068fbb0c623de403284c501160bd436e86db01ca07a406087370e021e643418fc90cd64f1c19382bd07ba3eb41ea829d074a3d140b98b5aa81b3de403284c501160bd40488307056a) (ReplayFast.packedGroup 6 0xbbc332474182a21d042308ff10fe30c3c3324741845240140a885b10a5e021c031874101821cdc39d885b10961c843ee8f69087d1d0680281e70cca0c3c398cfef265a3e82114c19f200a05442d685b3010e018c25d845d04524e34a28805127823f3c7ee82f90cda13cc3fa87c50e8203040d190108453117425d819f200a05442d685b30b6214bc04380631efe014424687310346030411487f09eff117425d80630cca0c3c3ed843f07fe101c7b08fec8fb71f6c42d87ef0f0213ca0cfc293033d3d7e1ca83da9ebb4cb41f78fee833f0544a1180510992021c0cf8f5f00c6401424c87dd10961cec06081e71f55126621a8f5d07fe101c24c4f61812612827afc2ef27b650d27aec4c90b6214bc031843f08c2184c7e3419f82a2508c02884c9200a16c4297808700c611740cf87f10c263d747df82f907de03040f38f9a9ebb10d4a088613012612847dd80351f711fc626484350e76212c3ee843f07fe126624c9410833f11740a8942300a2132480285ad0b6616c4297808700c6101c21f87db0fba216c42587ef0e7613cc276848f033e068c06082ef05f63fda0cfc6491c05054680284db09be05447f5831d01a6401426d945f02a3401426f84d102a23fbc18e80d3200a13440a893db1fdd054680284d702a24f042bf8fec82a3401426f84d10db61b740a8868700a2067c17c84d709b612dc0438063282218c411480c10346380c3248dfe84531cec42587dd0e6e216c3f7845d00c6101c21f86130a5e3ef42d5866d1ebd054680284d70452054419a8fec82a3054480284df00a2067c26886db0dba18c470186490d0237fa0a8c229200a135c06981a1034a15fc7f683db07ae0fbc1b8839507ba3e8c0a88f7e8453401426f805101a6184c7fb419f833e4e349e08fce833f401426f819f00a2135c25b80d3019a1fc415a82bb0452068c398c61320223ef2114c48d010e018c1148fe10cda4f1a246c2f505f63ef20cfc19f271a0cd47e7419fa00a137c02884d709b61234a088731033e0b2c3f8c6131f75067e7b3819f07de079c7ae4731894e37543268dda891b401425b80d3010e068c0d08731091a067c16593db1f9d067e80284df00a2135c25b8f63033e3d82398d00509be014426b84b71fa63f0c0cfc2fb033d123601d8407094e026c398872f109621743ee87f109193eaea118fb5265a3eac3098f9a9f6b3ed48054fc59f3e4cb47f14fb58c263f127d9c30d28193eb60318f69801201e27afc5b309e51236031845d087e3f5427642c98126135c24e4229810e018c060873b10961f7420386130592034c2d8852f045210fa164c0910e6e216c3908063057208d47d6803f00f208a62308fc6833f024404380630182401417e82c905960ad415c82bb004e08a40cf8f5f091a3fea7afc6db09b616b406a80fd01f21762246c73910ba1c0c39b885b0e5a021c0318fb31ed200fc246419f810e018c060873910ba1c0c39b885b0e5a3d7c01f86131f863d84203819e9ebf1ce442e87030e6e216c396808700c63ed47af84070076067e0cf8098a8c313442d85451861a1992807c6db0dba0c2433094590d154016a288579201e4012808c6db0dba138433686871c0e19346ff500fa6b240447ff8609201d0b2e17e82ca891b517404c848d033f067c00b545fa7b63faa7fbd3db1f7d01460288ff6a8bb00ec04e5451a8a240162bc857f20093d9607080d91ec9516e3f784eea8b3024415c80270dbe1b7404882b50572035411a80f105d9515e0488309057200d426c84a0a8ab134ca29c3090cc9514604984d90939513e3a080c0a89b512c17c86651fed512e9c68fcea8933f3c17c8ff6a88f030439b885b0e4201e2a22c06302e6054aa21c631092d05460b98150a8830af47e7543f8e6e0302a1ed3b71f9d50ee9e38fcf057a3ec29e2d3c5064d50e626184c71fda50de9ac8feaa86b3fdc17d8fbea7df4fbc80254338c623f3aa18c641063950be3058ff4908f217c42386949f53018c7d4542d9eea1e727e5cfcb00f950ae031807c9fab14bc2d985aa9f5300fc03a4f9d82e6037c179801094671a5c36d86a1011202140458f9d1ec63f4c7d4935927f614f42aa85d71faa16fc51953ed80c63f6a9dbc2f11fb91e0e031804108de01da008c06327da205c3c182850022001c9db53ed80c61ca43a993eca85312747f64761a7c61d829dfc01701824efc381542386061992164c23505911f5642587d4a83f043c7e447e18f8a1f82165c08d05960ad2a04d40901814f7e39c80c08aa7030427985530e6d4e360488304a70b3e041f242c981220b2415b534f9f0a081a6a4cdb91a914d1e7ba8730855b02241564ff9a66e04440f24fb985fa0ae27dbc8650f77217c3dd415180c6037c0f4820702a24f8c3b54fa7906e1e327c0c8510f951c4e38987f4860b08ec18282b89eef03047dc80769b7336e47bb817f1e7d36e60bb81751e8535267c08fa702e63d4a490c67b0cc121ae35786d08f734e143dc485190a62142400cf8f033a3df23c3c801103221aa146c16d06c506b61a38362824f049c14693df1f6e06747be87871f4207a40328fdd12421b7c0d881ad00620094019811103ca3fe47e78db9268e3fdc6a484b7098a12847f64d4985e202240728d48a68f3e847be86970db61a849a384d309be13747f78ff30bae3fac2aa85bf0a7a))) (q (q (ReplayFast.packedGroup 6 0x117429e8077087e08a69e78720833f134c490415180123e3c7e7808f00274fe40d840098012037c070801302a23e7c18e830f1ee105469ee8013801203847ee8293033e054400480d901c6004c7f780d71ece014404693fb1fda18c47888a4f0452133c06a832b0c923c32114c2ff1f7d067e00480e10026067c7b28fe71f9a023418293f0833f002406c819e80270024070801309a624847ee40138012038c7f740098596002418e815500130ac400980bd096e00240318073045250e47f98feb0b621cc499685490a5e3df46a48109288a1d2c42d872100ea010419a4229802612dc2609426816312dc807401586125162009c2cb00260c740aa8013816200241658151010e018c2468229271a50f4060873910ba1d7c3c487e70e761d4424a8fef00a23fac9ac8fed1b7218c4a218013002a06a415781b305760afc7b380f1015112563a8873b001212340438063059608a49c6943d01821ce442e87e702a23fbc0288495280a3fb23a8d44b04511cee0048229061a1edc7f74335a65e3fa2114c335001212340438063045250d4060873710b61c8439d8fee89330aec1904335866a08a6004848d0596021c031822909324edc060873710b61c84158873b9fd64cbc7f48cc11fe9126600482291eba0b2c8078fce891b079c3988446856300247f740b1859602c418e80b102ab190415840098596138400484b7097612fc25c93b3093205549ac8fec82ab12ec25c875105923fea004c2cb00120c7400480b109c20b2c36d86dd0d0e054424640b185963f72004c00909c202c418783db070e0b2c0aa8499061e0f6c1b8808700c6137c26e8fc11ffe0bcc0f78f8701821e847e841559fbe137424c40b189c20b2c36d86dd0d16002432d84dd1fd5002627082cb02a21b6c36e80090d0e05549e08fa3016112367c1805082ab138416586db0dba0024343815100a23e0c7ee40099ebe138416586db0dba123416584e11ebe01f400484470b6216b429785b31efd01f636d86dd1f6500267af845d0596021c0318f9b276e030439b873b10b6212c39087dd0efe3efc0aa807900fa0dc4004816b0cca10fc067852f029a059c7be4f9b9ebe514c7e74f5f89c20b2c0a886db0dba3e6c9c68f5f27821a1c7ee8fad088e01447e784d70cda3fb43188f0c9f5b0b2c7cd938d1ebe4f047ee944908ba021c03180c10e6e216c3f780510cda13cc2c684ee9f0719b47d54f5f9f36034c26f8fad088e3d7c7c14fad9f36034c9da84df01a61174165808700c63eb49db80c10e6e216c3f7865d0cce13cc7f985bb1fe13eb6a258f9a9f473eac3368fa29f573c543268f0c9f47184c7de4f9b85963e6c18e83351f37034c27082cb0db61b747b4c68b0cb93d7626984dd1ff91e362ec85ac8e9f15442d84495880e510a223c1ef1fe50b2e14993dd05963fbc22384b71242506419a9436888f0b2c7f7808700c6111c7f9873109a2079c49085b1286a0cd429780c11fd61cec9fa884b1efa1d3c3c6444785963fbc07e8151010e018c0f78447124250d402880c10e7221743af87e7066a3fac03893591fda36e406a82fd1f9e18c4a218495002616440d44db9812250cc528492186062482223c2cb1fde3efc26784d305fd0ffe07e83fe8597111c7df82cb010e018c6dc85b1284614bca1a80510c263da26dcc4db09be0bfe17f8fea892321743f34447896e12ec25f84b928464eca1ffc09105fa0352165c151010e018c11482cb0ea23fcc7f581ef00e24d647f69423286a014406087370e72216c42e87210fce12441ff8fad089e111a3a8c4bd09724fba396c0f901a90b2e1148151010e018c06680d3096e3fcc7f581ef26b213747f6943500a2030439b873910b6217439687e7092200241658fcf0c62129424a42cb85960ad47b382bb094e0272248d44309263f3c25382cb1ecd0cd617f8fbe845308a47df42ff8c260142114c60d1fe9067e7b382cb1f9d0546802815101be0384071873127ba3f120a8c22927820bfc114938d033e05447f5935928a250f4a0c8f9a85ff08a419a815104520bfc332940b28323eaa114c22909221d44a18478d821251123a8d3dd092308a4320819f1fd63ed49ac94188453014411482b1a00e0142114d00502a216c42d682291eba067c2d9852f010e01cc7df8feb1fde3f747f8873126b24fd4807932d27e636e40f38fed1efa3f3c7cd8491021208bca22874b0ea2216c41b87670f1a08240d082b09ebb1b6c1818f5d0cc219ec2ec422982a208a4a288051097e3e8c9e08fdd05ea3e6a7d1c151200a16b411484e10db60bfc7d181510452514402884bf1f5751347cd422989c240140a8822900a212fc7da8fab06393ed6a1a8f9a9f5716b436d8fa387de17627cdc19f200a05442d8852f010e018c7b4cfeb27ea3df47f8810903da05dc3a0c0c127c2054a114c4e102a21b6c36e942304520bbca06422982a2508c270819f09323fac114935909723fb224cc6db0dba1236187940c8453067c802808700c63fac9fa8f7d1fe207b40bb84731f95067e80281510b6214bc0438063033e08a4246945100a24f042648fdd1fe21cc417a846103ce05fc06087370e76216c42587210fba01dc004843e891b08a40cf8151200a021c031874100a2132424c848d0fba212c39d80c103ce0c74398474182a23da43a084c10cca032c18794289ed3) (ReplayFast.packedGroup 6 0x4f0a42dc30f07b1214e3d787a49097037402282c31081029602a80a4908b07bc80147db85e21f6a420c08527d50276042809c906f1ad4a0b48338b2a28ca416c07118950cd60388334905707a47ce4829810a5172412c00926652086239934a80f3018c03c407580c601d203dc06300f501de0318076834f021c0d3428580ce0a12157c089055d06a604381a88133021404c443f80d210fa0acc06502b1054e032815282af01940ab44938116124a04dc0850135125e04584968eb3214c3ac481f90a620a23ffc8530ffd1ece42987b29033214c40f47ed90be1fb23c8c85f0f211c1e4258706900b212c402477590961dd23a3c84b0e8d1c4642d87108fcb216ca1f46ff90b61bfa3e8c85b0fc91f3e3e887ce8f871f443e147ad8fa21eb23cbc7d10f2d1d6e3e8875a901720644054817908220ca40ac84110551f8e42087e290232104410469590c61a52407c8631059202643188248f8b1f1440447f58f8a1fd23ecc7c50fb11de640b87788a3320dc28c480d906e2052403c837100d1db641b876c8fef21743fb470390ba1c0a3b9c85d0ee51a5642286948b2720342c947f99022164a3fbc80f0b2514663fc85188e231fdc28c40178e22005a385c70b002d1c1e38380168e071c0c00b46ff8dfe005a386c0df00c61c327a0c09126c502ae04680aa893f024c24f428b80de0a2a15cc09105710ace04882b2856b024415a42b781220ada0b3c06d02cd05a60368168810301ac04040a3811a028a054c08d01510596036816482c701b40b141ab811e06aa0d7c08f035d11260388448889701c4225444580e21112245c48b09293cfe0c5941e9e7b01bc9834db980123d62699c0091ea933560048f52998300247a74ca980123d32647c0091e91293e0048f44924300247a1480180123cfa3f5c0091e811f9e0048f56814b075405247dd861e50023edcca9055d1ede0bf82088e1b4d3c03a418780da061c38647a1821e058603681608f2b0b1c3d5878d90821e523c4c05518e11e060708d328eff0f1c172476380da06340b0475f8de61d7636186d8814b023407680a4889b01c422647519f4e1d8a3a7c0fb0a0d1d2e2cd8c848e931f143f54495a7ba004a00ac85b0eb9004e0098015092a3fb239ec08501ba0b0c0228098892b067404786df0d461a5c36e8737052e0a741cc849527a6065c27282ed0392355c1b78fdd1f12335434b86db0db20eea24ac737033620047df8fa11fba3fd47d881e9266e00cc045860b0c1a01447f584dd265612547f7473780123d2a009c2930025049e350873b0a4d004e00a829f0025030603280671ef1004e0cd8127011e00247a28f4f01823d643188f4705fa004a060c3030012199426e8f570c1a3d3200ac01500120302398c06f071a0582060c2971e95005600a8f8e80fb0244990401580fa3fb47df8015018250bc02840c183e63efc7ee80091e9603043988ff10e6e0a747d8473789be16c429785ad0b6603a425c8067010e12540f68f7d27ea3fac20384590fb610fa24ac0e905e6019c24a873710b6196c33287990cce0c24a20832281833efc04384471fe6130c2c180091e961a7c36e8197053a030439d8fe90c0651547d88fdd0dbe1b747e782e5057a323c2f78ff48e77014c99440c19fba00247a5829d05e6019c36d86dd1fde03041848f6881833f740748fb11f9e0af49e3866f1fe9005603e8fed002a15fc0288fdd0db61b743418ff50cd63eaa00acfdd1f423efc179806700123d2c00a84df018203dc39d84c11fd61cf433387488e77137ca29873a8e9303940f380091e9616b42d893f50b663fc42978f7d021205d40a9874b10b61d9c3cc8209064606cc0db82bb280e3d9a39ec4df0cb51cee0f380870e7a0394179806700121cec7a5473d89be1e02060c4df0db61e3200acfa103ce021c7f984c30182134c00a80091e96134c7ee80e500ce0bcc3c0873b853a50ea060cfa103ce021c7ee80e500ce0bcc7f984c301821cdc42d880d0b063fbc2df81b9094a164a39cc44f09e51cbe060866d278912866c6861b1b11127639e80c0892b12e479e448d809a03ac9e1433581fa133c06a42b181fa134406a409da81202720d8c6970d421d3a0a8c32b01a901f6004829f1e95002603e800902a20c720aac8370e9105460aa800880fb4f74004c0091f1e023c0d8803300fa127c7f6407d801220047c7808f036204447b9816f02a20ac4a12812701160cd47df938d1f9e50f43188051091a4fb40f881e91fe63e8426f932d00f9123625b9450866b022c00488011f1e023c0d881111ee605bc27281b302a20ac4a128d330e462174397833503e207a47f98fa10e624f4c7b384a701350cd60a88fdd001220047c7808f036204447b9816f056234cc390885b0e961cdc179808b0202018c0608153096e130c29785b11fe50bfe33684ee859713ec34542b181be03849fb8f6482a30024093806305623e3c4008051011e06c4a12803302223dcc0b7815101120be43188fed26b212847f584b7099a135c17f8fef1fe611740f88f7682a3054417e8fce8563002436f8303033e0bfc7c78fef011e13940d8802502220b2c00488011f1e023c0d881111ee605bca128063096e136426f84dd1fda3fcc7f5840705610b2e16580d4860b023c24e42ff8012037c06c80e31f4a3db49e98f94859703bc07c81e48563)) (q (ReplayFast.packedGroup 6 0xfdc1f58219119e23bc046809125160b0c89948ef87660eac47789870f5a50842c68946930f2164993858d112923be1e4945904320faca3c8a0c919f0234154913d130e25644568a6d28424e7c99348cb87560ecc046808f21fe0fdc1f588cb11de0aa44679113012e2862467c02b0036051404681a1119e43b415f918491df0fac015801b028a024404791fd034245fc467c89f024a253a465c08d0122023c46788cb069623bc88f83c3222247ec3de82c3067e5082477c0930122239c47782a90afe4a4a87fc3b30756519c87f910b223f0aa4477510b90ee00ac00d81450122442c8bb915b02ea460a885c8770122442c8cd81712439442e0b6817b237943fe01583b300360eac0a29467011a023c88f82a923ce45a48b690ff221605b445651e787660eac015801b028a447c1549470a2db0afc16081bf23d60a648f35169811a023c87082bf058245b414c9168a90345241609256a27b0b0415e913ca49b213c9ce9420a24f449c15f924ca3d3177c2f9511f812247a488f81b7037645da88fd1e9011a024487481b5223d51fe065809307b6004aa38d47111dd51f610c81e0a8f3024c0488a4723e629b28fac11f03c545ae36088489a6f26ec69b916b11f6068452d51f38552123c949516b8792516410c8a7994f2161c52d46378bbe0aa424786369a6f0234047916b11f60f2469b947b124a51e40468091011e443454782a922220b0c8fd510d811a0244047910d23e60afc8fa4d378756258c1238d36a8f70f240468091011e0b8ca3cc3f703c145aea3c947b03660234015801b0122023c1d983ab117605144b1812521c245a4160916aa8f706cc046802b0036024404783b305320eac45d814512c60494870916d057e45aaa3cc991069624940468091077e1ef419f832f05c6091ca1083ab12c551de38c8670a8eb18ec1745473902e1efa8f4c08d0122023c88891e9037e45aaa38c1a114a151be2ef86270be551ae046808f23db44848f65467805605a4a339328a8971ad4a355121a89645ec0dd9120a8db1eec3d8544da6da219a8f6d44d23d951a6a34837aa8d70dec36994698e3a2162a33c02b1fa1519635a834b28c70d8ca2fc85306f55176046808f04260782a2dc9cf0b12271aa2cc08d011e0782a2ac75910cd514e2158fc2a8a3162c4d3544da2de06fc889544b836a06dc87642438b32269a120c24104861aaaa24c0a7079e31c237fc06704561bfaa22c1090e81510e04584c30fc9510635b86eaa87f1884312861d1d212186430884ca87b4c04942861325d150ee31385f728734c74368541f80da507aa1bc5df0be950d625384a321dd50ce7f98634a86319cca17c71910a950a6801930ca84f146c2a85425a1ee05dc86f47c58f8a1caaa0fc0710a99476e07d80ed21e90dfe8ec91db0c1646ca1bbc3770d1e0dfaa0cc6311e914746239846923a1505e2058526a68f4d1c04c54118b961412a06c04902515026048830701a91d8638187228e8301943a041a7820606ec0f681a70ec2054aa03c05f006d4fa69f48322a7f3045c0b453f789b6112a9edc4d527b54fd618383d285bb0b7407793c2a7e30cfc3e553ef8552191494b53ed8bba17ca9f5c111035d4f8632286eaa7bb1a942fe53db88264d229e2c5f1103220c29e0c6f10dcd4ee631c868aa76f1e4441d53b58db21a642ff53b38f5a0d829d0c1f30ba916162cf8584a6c71be419d8682a69f146c295534b885614b299ec6f70dcd4cce37b84fb0bb14cae1a2837aa653146c2945321878a1b9a407c80f0f1d4c1e3de833f03594286363815d0a9d404637286e30d01403e42786d2a0171be43735007827e14aa802c5e70bca00da801cf8107c53ffe10b80d49ffb05041b742c586360b127fdc797058d3fde1a383c29feb022c0448fec9fe721444184ff190a21b4a7f7c4d10a0203527f6c5df0c6d3fae18383da9fd3023407680d49fcf03c47f1c05918e13e9e07d8fa6845308a403c4fdf9fbe42827f0c04101c211bc03c4fdf85ea42da7eec4d30cbd1d8e08b87629fab032406386609fa3062c0b04fcf8d5608dc01b85e504f93d2615e822d1e913f3639080789f9701649e14fc78bd21aaa7e2c3010681105e20b84150d550fd61fd83f50dcd3f0e28d85269f830dc40b04fbf89b611327dec05527853eee2e582269f730fc43734fb580b6043c1b68fb3831605127aec01918e119fe17b822f0112019ca018f971eb919f633f867d0dcd3ec62ee85f49f5b036401d80749f57034c2824fa78b96089216bc0ef00ae0b5c9e14fa5879e18ec1754fa386020ac27d0c10f02d11c3601d81b70e193e7e26f8f4e9f3b0c3c99e4f9b9f0a08227cac34707793e3e0dd81289f13133c2224f8786c23e0e9ce87c907c13dfe2e3820885c3031c1eb42df85c20b7c37343ed87da1b9a7bec03508651d0e0a9900d0e853de629e81589eef1f949dc4f738fca516a7b6c03104f93da61d983d89ecf04a47b2c1550e153d7e205844c9ea30dc47a84f5d850a0dc41e94f598a5e11327abcf7500f13d5620593489ea71a543d24f4f861e198a7a6c4cf08993d2e18782e789ba0352171c2e70dca0b8a7a4c2f127420aba7a3c3c903bd3d1607693c29e870f741e94c4b9eea01d2519c40b0865218e07885068fb70afc17880891082001c3ed485f8f9e0f8a207c411081e1aaa42ec05705c2) (q (ReplayFast.packedGroup 6 0x1b482c817528f2126ca2254eb80e201ac8648453217d53a685e845521ad539e03590d700de01ac84880710c1a4312a72c0c50032512405394e38c761b9aa22c06f00da01ac22f9059212641e486790690a720bcc0f4808b098251120d8c0d100e201b40d854e186da009400c93350792537e1d98144a9bb01aca688c8ea9b71ad4a6ccfd926ed535e15f82c320f953561609094a9a701ac03890c721aa117c86d54d181a201ac0148f610917122c66054a1a9425344a5fc45d08c652faa68d303075229d4035862521ae4c0c1d48a75207615a42ae88a1146204ec1db895114f61b1c435897d299f213ca66d39d26ed528622780d1018a01c40358505299a52848c990c2a99b113c06880c50a0a01c4035919321895286038806b1041464e8c9847308ea4ba28c9d2e308ee4b9281dd03b00d601c481c918fa31e11dc8c6503ba07611849949193207f03442d8503ba65201ac81f844f294240ec82b903ca07701ac036902b207640bca61903ca9971a5442654c382ea14e444b503b8b9640f422c903aa94301ac81f806d20564c0ca50902f207a116429c903b0b9628c2a50c06b00da07cc0cc5303889e0344062806b0b6652d4a5093030a0a40ea981c5b329420ea4a5a94c3089e01ac98190d0a9931a9434c8550a98f01ac15054c591ee08044ec54c38ac6159445b81372983163c47b54bf889e03440628461297d5286a5a844f00e25304a50847726064b8aa50c44f01a20314038850525c9402ea50900b044d5306230844f08c6034406294b5297f141497e54b7a73a0d9a8f7c44f26053d760628f5ca24752dc8f781bb224552de0df81b5222952d6a5b847508e652d403892e8a97b05cc8b154bb8d5e1ba2a5bd4b5075201c403594b70ac615942e38557147222dc83994b983264ca2a5bd4b500d601c486254b588ba116c22c806b21ad52ce01480190c7210caa58c025266d52be06783e707b141769ce8360a03317742f85017a02e40640dd905ca02f06fc0da9016a95b1ea40d654ab8c7217f2a54c63d0dcd529e038806b090d3e1e1a28f86a94b1b0c1db52899a6e4fb290ac07100d6436430990c48753528c1d451e380de01b40359091236a05cc90a5057a0ae478c518856513cd478e2ad855f13dd415e450888f0aae225a1dbc07100da509a1d4c3b50752033c1d383d9258d0ea61d4806d00e2475c03791b70c1a478a1d4c3b5075214e41d38071019e0f6495c43a980da01c42a680cf00d628c4a5290d5076e272482b889707520f649445057818a01ac0b58205044e41da1dbc06d00d6415c1db889702ea4a241f59076a94b0ed403680710a9a28c406789c9294a529c44b83a907b2472aa53c0c500da05ac10282272345529603680710a9a272451880c50772089c44b820502ee48ea9aec6b70c924d72a51c0d10b595286062822707920882981c0d1018a1412944c06b216549ee93d860925114bbe98192ed0c164bba981c60d0c264c0aa4fd38b293b0f84a4dc7cf10d952669ce8362a92f091c18982a0a70707b49c15495a7020f8aa49c6a50d520912a48c40108a610faa47cbef0ab2300a7abcf570fe5013602680eb010152360108029005e00d43f4d30b0a551f5625c84a30926108c3ea87e8a91708e49a4548989ba4d22a43c0c9018e1992a42c40d1ec1520e0f6810902b11a2602e848708651a1634286e10d1151f60d981a109ca4192a3dd0030da951e60e893eaa8e31744a0f9318a8df0f3ca28cff903c14f16036806b043a06629d9c06d02c600ac06a534d909e20742f853278d621b3a90ec51b0d8e1aaa8fec6fb26993d362428f4d091147ee296851d086547d62ef85f0a3d71b1c2a751e7884218ac2f8519b8d5e1b3a7dec6e503c23ef40ef51858d8e152a8c1c5df278a18ca8bfc35702620dba8b6c037261614a4097812b043d45a632185e30c65109e213842f006d458602c80aa907b206441e510b8bbe17cc69bd3b310452a0e04680910c7a09dc1754a1988561212469d45111a5263627486708e1b079c386495792be24d6473858911bd240698886ea919718e437348c5a8ce0ed469b88cb126a255c4828917118a23bc2c3891a918b245c1d58901076621ec04788c5143204940d09157029a4ca4488498590b21b4a4abc32f12ad257e2c8858b1411255e88583c7011a024417482e30c7a091c4ab898d15062a3435a834b0bbe0eac4af94210f561e9440886950bea2566287940e92af091c1d58985135a213c40e939d28422564a378956930b1a3435a8931130a5084313915b8be6447e40887aa935b1884368493591960ed469b808d012225b448486b5221626dc49a884f0da2189c19789ad130309b41714935919624241da8d3712da2604469939d1269442e1e3808d01220cdca3a493587660eac443893521ff0d140928362943300ac00d898787660eac0a2498191de51ec4d482471302047c1b68935068a0d943d68859264e0ecc4434981878e233e046808f03c5232e1da8d3728ce232c467896c91df0f24046808f28f9233e35a80930056006c04883b30756221c49a8345119e0514469812506c61e943fd89a7265226942b0814d0a2215048ad91610b0645a2467c935068a221c046808f0792516410c89a9264e213c9ce91f506c5232e1da8d3711960f24a2c8219119e26042c3897a919f0ecc1d583c928b2) (ReplayFast.packedGroup 6 0x3e6c8c6907306ea0b6c02490b902de038422780d1018a01c403780612326126c891847724fa4b7c17987810e42504488392eca24705bc07080d1018a01c4037806124f24b7417987810e425044973910783e2510a85cc07100da4762839c04900e240a2810c31b07c93e6e7cd844f00e251e48c94f9b80e2047c2278029003240a42198f5d8a521a94625c2990bfd07660ec86e686eb01240388375246a01c423b92308b9316cc2e4437586ea1c8a42ec1e90e87037c7cd4375819e01c4036874303d2471c1ba83e707ad0dd63a181e900da01c40f591d700920b6c0bc806b1952047c22791ef266a0dd40cc942f03ca21d23a1c44f01a20314282804905b605e406f803d0e861d36625876a8e8716cc02482db02f2037c0388025041206cc3a181af22450dd603882db00921d0c0df8179023e113c1ba94b3229611b48a6437580da01c4883806b19524cd48a78199229a507c1ba474383663d721bac537112d0126038806b05b60dd402490c48b9316fca5a40b98d8e0e62024c06b00e201b48288171023e00942e490210092418c0d781cb10b90126035807100da41440b885c92042031400c8c7100d601c4036905102e2040c0f681530e9a02e49ec85c92042047c06881b3025206a4024804721724204a4290c10b06431c3a1885d83324ca444b4743818a21740358071195203440ec86e70b9a4ca42d445c980d601c40369051020652c483181ed0e863e3a1bac06b00e217241ba4f8f80863e3a2e4d4c300d601c4036905105b6047ca68907302da5344035807100da414486281990a6e157486388b70b921b64a69c69b0a515346035807100da41442e590c70a6e4312a63c6a50a55530e035807100da414486285370aae15741d48a74a85f1b8406880c529ca141a412c59501a201c4036806b00520094350869710023d8499b85550a7a20945164fb9a85e19c27cdc1731f3601d21fcc3f91f711c4e38984f0a94308ac14252a9839631c2953c2a92599430e3248614a1271924a204a378b0628b2438c6b30da50b6e16d872286eb4d4c86442db80da28dc1ba846308c2478422782db218628dc00491ef06ea115c2318461254e1654a0f92db232a4ab4a59909310e2173c0b9923ca54f01bc9424375946e01c4037837524f211dc93e4375946e01c4036837523b3475423b91d886eb430c51b807106ea4636953847725510dd616d8a3723de00242ca844f00e20dd40bb8173231a48c484994790b9d0dd61798a3701c20b6c0f891ef0b2a507c008837106ea0dcca5084770a6e225c1dc83af14721e9c4a454a18012113c038918d256e424c82086e728f352cc8145041819e1bec1ec4871898e01840f8853d10e240ee07082f30fca1d04390800500e928de8f7807100d628dc862806f2122183486b4a3785b616548209093283e113c0359479296628dc22f87e70dce173c379903a946f01c4036806b1952414486486e70a6e1bcc37b8a36a8f301c403594eb08be11ac85c5303a002323a849c6e321261752820c07100d641028c7c6fb0dce0fcc2ea50c380e201ac861918f208340e481e845f2081463e861918f08c611848ca518f80e2463a861c2db21861c8c3718595089e034406290930baa1412861d0c30e454bc6038806b24b6531a861d4d1089e0344062867d0a0d40ee16d806d00d614cc22f8a39147641e482c886b2986213c1d783a5273a25249bb8974946f28dc3168a38a05340a4969847725a940a6236846f25d11dce22b846308c24b6a391c07100d61c8c410877329c2430a3b9c45f08c2434a391c7230ee65382391c07100d64d4c86b42dba60640eca5090290e461174231846125e24bf4227845708c2118ca69800925b652cc373909305b54986012801907960f3c0a242db819e0314037806d07e20a64930923d250a478401f80df02e607a403a87270eda082416d83410cf6184c98042db85b651e48aa81b7241d4bc681d94a120521c8c23092f12126118c037806d247a4a148f092ad10560dc4a5792c8a9cf093c1b3911f0bed4bc6a69925b08c2118c22b8009089e1b9ca5992daa4b711843b9c46308ba4bf2391d02900e2464ca50902929ce534c004844f00e201bc03685cb25e2475493c923101be05cc974846f25a652cc3738723254e20ac1b892b707ce216ca77472380e20fc414c925b007e01c40379279019e031403a87230ee653b41a0867b29df182c97554ed84560aec30f8258a5e340a423b846d2942539c2e594d30012113c038923525aa4bc4a5986e7295e4aeaa59c0d1018a52cc28352f180da01c48ec81e902e6037c037927d01a203141b8882b2552141c038806d23b201bc93e867b25e20bec00854e780e2539aa69c07129a653842e494e7a5ce11dc97654e180e2464aa69c45d08c6118497f85c925f940a6038806b20524d4c864807100d6531e9a990d700e201ac9a9845921a54376430886aa127064c012801906d6075c0a25029a94240eca69844f01a20314038806f00d6141ca73902908be11ac84790b92966424c33d860b2195424e0d8909329c201ac03880cf07ae42b2849c06f298d40a622785c90362424c06280d10a0e01aca729028a12701bc035909329ce01c403594eb21ba4322a22c7730f3543760d8844f018a034428394b3266a01aca22867b0c264372a22c06b215201ac2e5907901b6))))) (q (q (q (ReplayFast.packedGroup 6 0x16342c78b7aaa6334142c88b82a77718e49dd53d18c9a54149e89440aa1318e4a84539ba7361b42a1cd43923e954bea8293d12a5553e6a7c940aaa5b161c5fd552b8c9a1adc374500f868a211c807552989f61a12a5bc84f024a52daa7fc6e129fd549621c86250aba5494369552790122132a92c855102a1852a91c24f0e8b17743588744aa430d1435f8694aa3f187c697551d8bc6193493c550f8c82543aa8dd11f06cd508ea11868aaa331b0c9c95517849e26be4d7930c82a30cf40a855158c9a30baa89c24f0bba0d1469b85f4a9d71ac4a75551180ae02aaa87c3130d09087610e85d4aa1b093ca85c34506c154263788680aa0f093c1b355058bc61934319550389f61a02944c1f32511540602b8c70a9ff13ec2e854fd89964f1aa7dc31305c953e626685d0a9ef0ccca7054f585ca0ba4345826b29e703c463854f18c9a1baaa77c4cd09b21a1aa76c4cd1ec153ae30e86d0a9d313eca2454e586661a2aa71c85f10d9538613682e4935f0d144d75057a0ae1532a6ec1ad06c60d146a354d183422f42a67cf890da54e7e9cf86d4a987080455b4ff18d5e3fc2a5fc11102893b9e2b1855d1dcd52d600489fa938300244e054af840250a285cc031006642e415c547d868a0d92a3cc6f30dcd4e169c286d2a8931bdc2e8542f86660bb2024c5e30d6201229bcd3791f29504643593731f294f5e0d6939f10d54eee20c93baa04b1ac48129168a78b18849cc918da31a219a993c621264d4ebe9bd86eaa75718b4367490d8f524dda418c6af121a20c29ccc6b70c921ba29a9c6c30a954d3619f83669f1352dc42748219f122082809c64d20254d1e9f883e4a4e3166493852f1a6224e2a7b9c0e91ee54a2637b85d6a4fb218436952798872185274bc6491d2d496e0678036a46b191480951ef8f5a0d8a8ecd4cf2619475e40b88690dd5464e13c8602a31b2144435514f848e0d9a8a5c60d191524ee004893aa27b09b4302512797ae189c5ea512384da0bb2883c3090d05430e03f8198a05350747db86ea9f33186c9444f938d764eaa420c0dd10810dd630e83749f231adc86147d588061f527c7d13d224d1ede06f87b68fb703743ed4105820a3e3a3b9c77320513e3610985d49f170c0439645858a221612165c6f7059520ce0a388329ee3186c9f64f51861a0a2a654c0f1289120a606c88289507021c0458f9326b23e440448f8d271a3e2ca2b86131f31209601380cf0572009499b93d700da01ac40087eb021201c4654802901a23d8466084c129ba01bc52782f3104a34cc2d8852f03da004c7b886111ea20f6a476c3cb150523ae2c3858d140d20d6042808911da230c41a88ea901f18e4333880f1421435614f8684a173034c7b05073810e02247fb50658dc217427fdc4df143b0c2406a4a17849e0b1a486c8510da120d67fa824f1ff620d2407ca1d010a0224486824f142e0b1c4078ff4943b18ec50e5057a30a061a4a6c9450b122532820c527204f1a6c36c50259fe61b4a80bc0f10151402e26c83090cbd3f4626f85ac9f3719243218e989f133e249a948219f12434c41090d69f13496c8c94f41a87e3a4a437c03b10dd33562a293ae99171abc64586e8946f102c7c4487f84763d02437c0d9268e01d208dc11b266d1c8e08b8fc88cf70f3c37b94e28cbb043c1c28fd08cb708cc14545c98cb6034c32e45538c921bac43387b3103e0de434886168a1719bc2a94437844247f410f43758d6217749a686d085b7177430e8049a9961b42004c06d0012012416d846108c6478216dc06d00d6415422f905883774e6437441b1a7361b520d3c1e901ca1d02030c0cf018a0ecc1a0400980924bc4030804908c6115c23092db00920b6c03081a7089e1184231800906ea48f40b794b100d6047c036819903ba21d40df81b52231069e0d3804900c20b6c0b785cb283e06c444b853d037506c616d811f034e4f142e5941f03e60124030846108c606ec29e81b128f627220ddc04908c6118497f41b18a7a10da0d3c049297e018602482db023e018429c81a7265228c42b1844f086e415a0d3c04900c211640d882db02e214e408f9329023e0314036806b004a006444b8a2d0332084c47081af28fa41940d38c71204906c616d806102e2012429c811f036206ec28585cb0426507c470858b1459142e9948a310ac610de1dc8a38837701c403688970a9a16542e5850a836305c429c811f089e01c4036806b0332225c2a681b103760dd4a5884368a1722841d48563116d10de08f806b202e077443a41bb912e047c9a74061809210dc285806b05b6047c03681bb033241d466a8049089e01841b890b10b92435c22a90bd06ea409c0df8875295e07922e4c06b05b6047c036819920ea43442e488a120821762030c86f03d201ac66a8103089e018443f867b0e7e039c06d90d1204e0dd4a74467b80de01ac84882f305f6429c86c87230cf6435c45883a70c5a22da0ddc04925e2113c06880c505b601242858505018a01ac01280190b96507c86a853d112e084c47081af20ce06ec63890268a170b6c08f850b0a591e0608f852c8a17012422782db02d601ac0b6907525e201ac66a80c5093652cc866850b0b96173ca0f90d5231e14f410f81cd146e419a285d4b301a20314805850a86eb52cc06880c50032141428394492679012602482db00e2) (ReplayFast.packedGroup 6 0x4312b37c109034d596ea858853265553bea77940aaca71a2cb378682a8d31abca349390a313596c8c455a98552594a588cb112b5134d666c82a91a6959d679c82a91c1159ce2ff86a70bca179c1b7812d006d59c61aa8357006d59b61ac966cacdf134c282566d86b600dab35c4d10a0959a63328684accf1bdc99e86832ccb4eb400953158d5e4c520ddc6af037540ee033903aacc745fc1b78355006d38063268e0094bf29ec52f859714755986363852306b61aaa9cbc5110b3e4e5ab2fd30b006e04bc294565bacb64722b2ec4e908f1596e0b790b0acb31ecc43356578226045435556558192089ab29d379284159461a383451a89593e926886aac9b027c0f0518da31a52eab25c2132665592677b855d1d3938de70d855d1c6d591e27081f30bb1591626d8486ac87590c63385691589590e2ae8561158159069fc8198ac7f1624735563d82c21542634cc650b1231a2b1dce670b123a02b1cccf30b1233bab1bc5df23cd58d676a96338b123c52b18c6af0d663bda6d5c6af0d6a36aa68ecd1f0b123422683cd070b123472b17cd230b123432b16c0f11f952cb65a38589165958ae06383d89d9f3c3c2c48eceac531624789562788161122b12c5df0c6527b62c489ecac4713ec24353658b3e4d92b10c595271555be127956ea8631914a18919aa6cb14449b2561f88360dd293cc64324f15876656824f1a71586635d9618ac37029c2ec56198c8a585e18d949cac2b526c3755613a9c65102b08c0c90b614a262ca9288ac1f2d2c2b08ee4ac1b15642b38b34ac17163468255f38b0e57ca2aac2c90aa955b6ab685f2a86f162476147878d7205349c587870a8149f6357927c9fe30a947f888669a6f34dca1b4f53849e0d147a94795883614b2137c3450f29097e12f826f006d1e463c887c89d93162476455c98c4e5722b04c0e90cda0bd49e3500f8d6a403ab03c14d23c1581619e84ff0d09580e35d86c11dd9240648088388ffb0d8c3fe8540ac03127440685a4abff162475155fd9d46167c76155fb8b3e4e2a7a9c6c11ea6542aafcc14d0abe10e48ea4f278c9a190c79355f7849e57aaafac19b03bd3db602d8f6cabe7163463b474b8b321d2a9a6d38b26f6542a3cac24f0f294abe322831b255d475e8eb85df0c690b1e127934d058d57c69ca8846a2170d14127910aabdf0c6c98493f1abca0f829c4d38927e20d8a3abd39d0ead0b9e03882e6a23f163473245f5a23e17d2af6c40f086557ae1a28f98abd3105c22655bf8d6656faaf3c0c90b5d4c5698a86d2abcb1c643e655e3840a2b1aaf0c11902c9577e07d8226ab0b09c430048318c8a562213dd585106104f609e827b06dd57767a295db80b2078a9b3c5110b2e4d9aaecc6452881575e18d8672abab202441c55d386320c5424e55d18c9219ca156c22d0e0e1e2c15655cf8c7218127a2c1df1e8a078a05cc15d017157363228670ab9709cc30255c986364e6aa19d4330da11e563ca8360a9971ac42f194cb264d571e9ac854a8aa71aec2a955c5868a1ad41bc55c3830e4cc2ae0cd3d29e234d2adfc5e30c865492adec009111d56ee00495b993c616344f755b789ae5212adac55919e156ce097852aab63178c321863499731ad43598cb8ab5f050429653dd8a4e1b849ee55ad85320ff2681d5ad1a05322e3228c8aa5f31664326848f25f156b62c685871a012c462b385590ac62c42ad5c0c3044e5162ad4d5a90ac215a473855a9962a15745995229a4524b142e3922ca45316f42dd92288b7f48ac96185bf258d569e2f38244ab4b16347144555a6b205842aa55a383be078c0768226ab4316342c38d70ab3f0bf4159559d8b123bfaacdcb3f0b122c92accc12905560822acbc6af2745565632294baa7774eec7b04fb99f72466aac9c58d1d41564610a83fca72b143c3499394ab1f123ca97558d8c724f02a4ed49d0dd551de42a84e90c5a51daac5c50f0a4d5626a18886aa29f047c8a755878c92188433855858c4a21ac42693110aee54aaac1c2bd0ce5560608f93a2aaff167c3745395a72a14aa9a8c24726a155f609b934aaaf732342c48c78aaf3361c2c48d72a69b4d343c94419883217f2abbc4391f2155d612786272adf1abcab747fda73a1ff2ab9c40d093d55c628d9352a73f4e7c1b3556f90d6417698f884f0d224172ab6c68f1a6d55ae02a80a29dfb3bf4ab4c58d0b0e3aca77ecefd0b123af2ab3c1370a5955963208682aa5b55942c7952caacb3af42c88c04aac715642b18e74aac316342c38eb0aabf04940fd890c9e0334842c48d0a9d833c042c485871d813c06780858d1d6d346678485871e39340e68185891a315566aac85872abb163475c555b9b26161c6c455599d8616247815557aaae38842c48e38aaaf161c2c68e1eaaab3aec2c48efaaaa74dfc7395551a616149a968c47108d6117c968554f970e1644685554d883650e298ed31d0d9d552e206954980ba10ca418c62510625412aa3c11f26ed55162f382610bfd3e2636982471f11550ea8d94369813550c5f3858d1811550e2c8858f1d8154f6a9e95418b8616d4a9fc3e329364e2aa9ed30d285221342dc92f0aa77300c2c6858f17c154e6a9b8e210b222ef2a9bc58d0b1e2eda601cebb0b22300aa9ad5351d86164460555358b1a163c5f455339e3e16347654b81aa66340c2c88b80aa67)) (q (ReplayFast.packedGroup 6 0xeec3638a3a8293299c062822705b61ab4068807100de01b4035852f13ba16bc4b28873117a081400491a3242e48cc83b93850292183421d816f01c214c49cf4f898d960eea501c2db0ab2280a46dc58f0b1a236a53dc0d1019e18ec32f4a75826e066251ac00913ce01c403584850012279c20d842b06ea28d2537c347077d280e2c68a02944f16345134a5f8c26452a103c0df040e3e1403b4a2d85b6297c2cd8599145929ae45e859b112d299e1da897d073e1b22521c07100de01b48e791b10c26471a518ca9d0b3628e24f7c2db13a31634510497d81a216b4a0f4951800a054a16dd49914ea0b6c518895114de188453d8649231a1654a0f495192a225f416d8a310d8e0eda4a8c2db146201bc03589d1054227bc4a8836d265127be12382db1462507c2ca934d14f5274619d89d106260b6c518941f0b2a527c53d48a182da0f8a16dd49914ea3e244be89ef05b625441a28a43009229aa16dc2db1f1225f40a683af114127bea4c8a750c4a27bc30e8a670a5e01ac014842b1e993e2616d949914ea1acc037806b074a0e7c1ce88a113a225442b0930f10b21f3c1f083e3062605b47c482a09f9b0d1c34a45a9a73a0d1c9ca86948a6300fc37f8fcc85b7526453a807100da14c48ea85611142157435983a5075e25f44a883450b52047c16d8a438a22290a2d4c8a100e20ebc4a883a512fa0d14a4c89ef00d629d41b187ad10b2121421594eb14cd14c6a4c8a750d6646cc1d283af12fa25441a285a90a6614c416d811f06c61e94988938b14f50b6ea4c800913de29d49a582db14cd16a62d4806d236f18348f051b3a93229d445085610b5229ec30993148b535abc036807100de46cca4c8a750d6614bc06883a5075e25f44a8834506fa1c7442c86d30a6616a48db56af80da01bca4c8a75114215848da47618ec201e2a4cd499074e25f2a4cd49907521654a0f8a31029a5abaa4cd4992d5f0ee44505499a9320ec44a85499874e0ed40b580c5044e25f41a280cf00da01ac53d83d90d764cac827919f0f6205e4a4c56a786960de2b52c63b0df20cdc341569d98e20bb2b4cc42b2955531e31e94c70c055a4612082b8acd305b4b34413d879a04f29eac6fb27a959de31e913c9f1b1bcc7c653838c7a5a6239fc0650e7d21160f39382859f021c4224235859e08d2b34c1e92d154d1e9a381acab73013c040558f8bfa5514213542387961b9a9ddc0fb2801496e31c85fea4a7400c368519b824a4e8a7e7c5911aed3d76181872c9403508c340486190c2466a4fbc599271527c631c8245079a09c42ff86a71ff91dce3b990bd2cee435a4cfc15f299124fe0af85512cf6153a456c3470f51047634d869d0239091631c9545048a0f3c136833329ee18142ff82ed01221a7c2f28059013e4cf4b3480252cbd22962f284290bf90cae1e4821928a1091628282450c72551419586f70d061a2c27c88a50bfa1a942f2852b0cca04bc065925a914b0cac12286390dee1a2c27c86830a0a551421486650196033cb2f489182f205b4826432b848a18e4aa2832b0dc65a42195c639048a0cacb4d95bb2d221b6c282930b112218142fe852b0d4e1a640978fce912318e4122832b2d3656ec28284292cbd141631c84312b950cae1e486f926c65a74345821909f21fc41fe42b5856a158c2b38890856b22942b489f0848b0ad4b52832b0bce0984144835904890cae19e86392d4a14147e5832b0dee491c2188429056a3d7408f812f0a4a08e4a4593bb2b72075c2ea8595115a00dc03685b10d8e1542456d253115a2a844608569140122b64568a2514b6563c54748ad915a1934a95918d10ca18949ce899f035a24fa456c8ad0ad227da929d6a7124a26ec4b18a8f24a6091cad456a7a4fa28a2929c925144a296c547848f24a556e699e945120230fbc0094f5d8c723d72282c2990c090caeb5282b506560cf419d842908625ac49a4850520225a6cb53812f026e020441095b92cda5abc01b56b1886210a406680d12cda5abc068842908620334b2f50118cca141480856a788620cf419d83a52d4d5abe2f3826105120912b56c6a50a4d5aae51296a98b12296ab52c2992d4928a6514858914c527ae44a85610ad227aa44ac8950b12227ab53d3c3044e0792b52c33b0c7217fc352937d07755a8e1e4821903c95a862ca85d4ad3f1b1c0ae8550ad3b0f2437c96530d1608540789450ad37233c09b95aaad33179c13285fead2f502c0095247826e084c0ee811b0a5104b61e681e503c204b492353afa75e5082155c2ab02515a569f38c8ead270af41f0528f8852523292fd25f1bc616246e8525f8b0e16346e75251857a3e52923c08f006d44ae8959251057e491a929d15324be0b049505249a90e1a128a0cf8f251644cc1619242a2731b8c341512da25a4a3c8a082c124a544b689682bd058644e2896d12d057e492217ecc8f27ce004a15ac2fd056948ee102923aad23594ca438682846b08d415b568f822e0582a5ec49f0bca1034301517dad0e45f4a5e903cad1b054c00787e4ad17040c0a95689866e0bb2b43d68520aa05e48d0568582da05bc83a5683860e0ae2b40cf6100251ea63d48360acff1eec4238581077d59f69ed93430a9559ee26d9348a55b48f486b92ad23c220ac9425675acea32c2b3cc6bb265559a611c80370a0a033cb34567788aa) (q (ReplayFast.packedGroup 6 0x2ae483d503d89a240f42835081946e1d3283dd08508c24972821c58916d540f6063961107b60e2c2a8503983e602542b94ab988be11dca6b90a2915f1bec0f9932f0bb1229e0848152900b070c26081f3012a0ecc555857387925142260d02d07ba16cc0e180db041e1dac7ba81ab03e61bec2ec968b010a113c215847b2d760ecc2d983dd041e1dac402844f207207cc99987670df6176455c88ef114e22c44578b5526320bbc260861d0ae5229e47785b3089e40e40f986fb0bb2186c45488a726320bbc26086210ae5130682a90c5219a07a426087e495732ad455c8627076a2aea81cd05921ae5afc864502d8df607cc24d85d8946f011403a41ab83e6010c04a810f00ba062c0d58160840f081c3a6c0450e7a535404c4207a0f6421c30990808357067404d839b0289026e1e481e080875a2c0f983b30136010c0bd917122f9041686385832181010e06d968b03860254b51809b0b660f74b5980430766083c3b58747020a06ac8b89042808716cc1ee80db0136010c0e181790e9a083a04dc1f30df61764b4583b3012a5a8c0e1809b146e00ec1ee902d22e206ac8b1915702fe079c103502d83d205cc1034a37a65245c481e9173205605d481c847b1555026e04a96a303564ca42278a3701b65a2c0e183dd0b6640b40f3820b0ed2506cb6390390076026c24d84ad23155b1e0e1968b26520ecc04a96a32d8e45c48b956c7ad164ca481681e7038616cc01d8461076645c43a19162a2e740f481581750a722aba8b8d3290a52147c0b1502d889e28dc816917108c245cab62c2bf05e20c82a16d42d064128b6516906702e646620d5c1ab0a51537e219803329bd5b0eb61846108be41a2b61d06708c6483a1f8c3f12d8319f407e8506ad7f14e42b656bd88f628da7d9c10f1f655aee01d8076945b05fc0ba9042823304640b44891945a224481a56b9a2ae05cc81656b7819a16c2b5ac05f006e10a4a31472f85ea1cbab59c1032d655ac601a80332d615ace0f4816d037e010c155820cad630d7420756af972616245c747db8c621f6ab45c1f30df60eccac0565b8676141aac0c73b0bb155b65ec8bcf0b322f32914c6f30bb13dfe0738f7e8b7f48a42df54c5822e058aa60c0f3044d515626a84130899511ea23820504022abaa23cb0303fa2ee282ec06500ce0df263fc61d0c311dfe31d877e98f70ff4372868a8e0f4f8c38385132d1531d60878164988f311c346956c988f41743684c339866320463f8c3319025314a238c2718663204a2a9581298231d4b2d8c7b0c7218141238871109e4e74623565b98661874640465b861a196aae3c3450f020d8a623d421188d51566198c810c3a5152ac0d4c118ea30cc640855918f21584561855d18ca31fca66c07f0dee13ec9a185d1090e136c7af54c198663204a6094c58c4a319263fc62118fd13be25c84eea98330cc640861d28a631eaa31c05f04f930cea318c750ebe31e4a238c2707720e9c1da8ac31866315c1a293892933047c9945463a88e309ca4c8c790de61b6434d86ad0d8a14a4619811f068a0ee4561814d28c55266a238c2719060e9c619834507722b0ca48c14d0b5d51562158c7aa88f511c1d88c809fe315647f8544d8ace50a2a23c61d0c4a188463d8c6518fe09c49ecc639275310ac302534389f6122299cc6b10c9a1ba2973d4550dd9204e2d281a927b2204a941c6490c424c5a41ec671107a17c2937c645287258942518670a4772054434523389d2561a90bc33b0df21a2c341860509a61994a43830d05420ecc02984810101473e5ef858917ed46ce2918550a35b424ca098f70a3470934a10515d8c8a4c5a8a5d3432b8d41de35d965a9ef31aeca26938a94d7072c0d780251fd10bfe07482fe94cf018ca234a5f83e214dcb454a39897614e4a484a358982101c21f4a3183e23de2516c17902e64572513cfcb03c9280e0b991ac93a3038403c49b98d664e924bec72700ed16be35c944d05490ea61d4897d137203442d78a2d00e201bc9738a5f250526e650183a992fa26e451c8a2d075126e616d859b075227424beca2705b522dea6688648293052421dc3a90d8628b20a4c2db029210ec2ac897d146922760a293288a630dd4544443b8292299c34d82db00da01ac21d8961113a07cc2de8205298a22dc2988199153a28e408f86c7131e26e49c58993a6f606b244ec2db2982299c21d81490d362a74298889d14721654363953f131d14c616d855b26fa22da0a4ca67029214c44c980d10a5e16bc1d482db08761a6c062858f11ee4df445b82272475264e5338149087614c41d4896100de01ac51c86c7131e2a74a4f9497269914c65338149019e01c403785950a62227436283d912cb4adc937860d25912276a0f8a388a63052416d852f1462299c0a4843b07721b1416d859b132614bc062806d044e29ac102814d234110ee16d89d907521b0c4e4859b13b9052616d858702920b6c2989077113a25943568a670d3601b4035843b12f1227644e8599117941de0a489650d96299c0b583ba92cb1b1c5164531829225942ca82db00e201b42cd854d129105260a483a50a6128ee2c689c28a630b6c2c781490d3614c49be88c690e70a0c30b453185b61ab42c7814914ce1a6c036806b26fa4ce44668199068a560221dc34526fa4ce49d493a2829349f43658a670292) (ReplayFast.packedGroup 6 0x19841458909153224ac548831b130124264918909123649c448b49238122248c8638a8c9213024418d93ef254629b42cc8a508487430406680cb011a02444d98a4d0dc21b8c37986f105d216b44d489bf0cc226dc4848243255d293608290c11212293431c89b7063625b4a33808d01220ee414e875d110e26940a691ab23760b0488250c1918a266446289d5020a242c15489c7012602340489133095a4a4a526c29d27692606154928a820b02340488980808b04140228a4d053e429453fc08d01220a7453f50a581960f6a53fc2e322822492526c3b90036030c0408a4d27261a6c293909709024352538d0e50bde43ba526c0cb005a0a2c2e48093040e29c453f848f149a186c52a4a7f94fe186c5464a698b9229a2022c3a7008929a65348a719426186c50f4a69812629a454c8a71151a4be452a4a698c3629a42c38a4c808b2a1c022861b152901160828a8f214a43041ce8044a18f193494b404593760a740468091008a0ccc17140458122249402282a9248543061ee80cb07ad42961cf89daa14744342bf912aa143024c048929b0c1a499a082c1052142187c30d83a713fa2a54b118a78a1430e9c5434105820a4236065802d05160f6c306908ca12b06dc104508f819a16b483ec75f0b61418e1cf88c49247248c54682a9136d407680e907d05864252082c105019600b41da83a70516423c30590ad10b6432a082ca870c3e186c4fe8a952c4603342d6808f20c6024c0828a5aa137432c305908ea12f03340658664a1171b8c37294e4a11318ec9e05087a3ea50e4411868f23dd18ae31586b31bc74c748fa4ba99752378c2c78ba69753162c2c38ba8a10730042c78f02a10318f42189192a0f70bac0778c70a0bf0f2c13482e4a0b758541f141238692048c1b150538c3a1884696505188861542826c3eb10b508c6115823106c13f6635a8fd92a151a463488360a07b08642ea5039a79a17c2816c4bb09d93fde2ee95209f671ad49294f7d8b4e51c27aec62116a93d56018828a87bf1e943e3950b292e0f7a6a4c61b18351f6e3ed86808e5f03a43974ab9868e0aa41e14a2d8bc6190c310943294074b341f082a329f5258e2ef86d1109e2134a1c841b0b5122be1278c469097007c7be4841964a1644559480584da1ffe31e85fe8fb7137c7ae479f8c721a023bdc2a100fe0eea3b7c62324f11da6031806500d24142190c0e105e208b401f82bd0642511412a4767a85a3ea23a6c51b2d3d1d0e2c48bda8207040c0f495988e7b146c994852700ba3eca399c51b21411bfe994867980ba149a260c61b26b912660ee8ca903bd0fc618482b886cb133c22542fd8ef64b3216cc4210be108d63d987ff06f6083e34985428417174407d85d4840f06ac93f92df0c264bea0d5c1ab24ee182494041ab8c1a182c9704045950e24941278962808707cc37d83dd0b665a2c0e180430baa06ac1038d49046a05041e486e72b6e0b64107804507d21bfc1b2404581b65a2c02181ab040e070c11a814103e6352437d83c90dce1754adb82d9041e01142ec84d107ba16cc1fe83f10cfa10ac17e863f05760264399876d041607a482742fd82e60bf216cc1f30df60f24ad681f30df617642ea84d100ba036c1ee85b307d20a3c1b28499057618ec16982d9041602ec0f48f4f098200ec42044c1a096414c3ed905a85b30b4c15d836501b61da4a0d82d901320bc4179803b211112662fd9463006a10cc999863e85b31dbc387836501b6126211ac0db2d16010c0d5820703e635240b586fb0bb201740e183dd0b6608d415d91fd0982083c16c836d0cf20d940a2802b004a044498c8a2d05de079c190820b0eda1e7a260c0db008a0264399876d0416079c9f58a2c846b08d410381ab0df607cc2ea85d92d161304b4581f30356081c11a8d4908564ccc386c63f07f10bf60bf83e9239108d610381ab03865a2c1ee85b306ca1c3417e81f32d16010c0d582071a9205ac02e81c30df60db40a2803128c610ac2fd8bc9205a2d94373823517420f9c5e691f317a50bf60f9968b008606ac10386fb0bb2175426881c30e7a0bf42278f5486cb0d940bf817323850d961b2904c8e7b113c260c1f31a9213441f842fd8982113c37d83dd0b660bf433c870d8dfe083e107817f14051bfe06d873d10961ccc05d876d04150bf60f98d4902d6017406d83dd26424fac0a28a2d0062079c105876f0e1e0adcb6282fc89832ae40b9836582ea429a17ed05f007605fc3a191bc841f420c0ba9046840f07ccb45902d09821d3417e81f301b65a2c0e1804303560f742d9820f0ed61da4a0d902d098220144579039040e1bec2ec85d509a21d9c7ba93eb0dfe047c99091fd207a0ecc5538aa3154a0d1c1b287a5156e1c541548ff70e1a417e84d909708be427281ec20723fa1bec9908043207201741d9814500620ada51bc03102891d3637d85d901fa1754268965a8dff1bfc07e965a8dff011404c82bb0e7a021455c8a370e9a417c85290a310fe042420386ff2115081e457880509820f742d981c301b6083c3b4941b0ed63dd40d581f300865a2c1034ab9a386413423091c08cf301741b685fb29bd081e37d85d50dca176426886dd2d820ff4a59852500ba40f428086390cf218eca048433006a00bc0198fef0616420483d8207157200ec04c507b86da5ad255cc095225a)))) (q (q (ReplayFast.packedGroup 6 0x43da49ad5e921e124c69fa90e892573e74491c04521f5246e25c935921e50bfe30990e7051e43ac22e866d097603a4872803f00f21cac3fa82ff0b1a13ca48bc91721c64ef4876491783ce07ac87090f921da5a3c48b90e706163da248bd3f90a9243c430990fd061e0f6a485c61321e124269838a6e920b162c75848fb9826162c78548d98c760ccc82f4547a9d6549c46c45458a8a151c11e48d98bba31fa467c17702fa05fc8ac44b181be3dba255c4ab05820af488244aba2020afc8d544a38946464425590f4894712c425190f2918311347af8415882a149a277c0e31eae13ba45dc0e51e911dde5a08589164d05560aa877689df128c277489f851a0f8a44cc0f72b7122566b78591172122360fd961291073a3c2c68e6c90fb33d40d68dc087bf35742c88b8c852b54dc70840d988ce4b8a022c045011a023c4ab813701b1058e3e783e081b303640ee412d825a242a00dc01b005a09f414a816281b3084c1e9404581b201140114245a61a4dcc966412d91b227544e789c713320aa4049808d0122023c04b91372222123c0d089b28047008c046802f003600b44af8887025a24d2022c0d907be011499983d2808b0f7c1af80d9008a1b2c017802b003621f408f8145048a27ac4418589134e26e45174883934226e450242458a36149c122843290fb023404781dd12ad0f7e1ef804490ef29542c48a1e87bf0f7c43e804481b30364022887710fb188452a487781b201141efc5890c42287a06cc0d907a70f4c506858714110f4e2c4858d148d03660f980450186418c10f8877062603640eb945b07ca1f2c42883de81b3023c0619063043e006c06c83d310ee0a544418f45023e0c4c0f9888710fa16244e393471341221e4a78589128d220e04680911f490a5600d802d052921de0619063043e0f4c06c801b005a21dc13e8163879e058a43bd06307a603640f98877023e024404682e30126241443e85891426251c12790a290fb273c4a794ad134d21de048808d05c6030c831821f07a600bc00d808f1e8a1b9416584330a59214e354852887a70f4c19d86390dee033406586650d050f7e44a932907be16249878a0487bf4c3c51743d38c72030c10f86f701b2011436580cd048a13ec50040d98186036410f839b879a050446740d987362312022c0d9008a29e214ac33304f9011606c8045019a00bc015801b005a522c22695190b5a146c293842b14d1041637195aa81b30114066802f2d561d7c226407f86661a0a022c07f073a01fc46280450762276a022c0cb005a0a2c03f9467008a023c1ee83d30762264435f83df075e22ec14a80d9020a2a8214ac07f075e011403980c3011a023c138836d150e186c30f8a9513fa588c11381dd224223ea03fc04500fe5aaa0d5c2a905f9058e046809128e901fe01583a7077205840d590630196030c00d808f07a601fc0a2821f02c6465ca35816f10ed058e047916e80ff032c83183a707a6058c01583b902c206ac046808f00fe077408f908f2ae20a544ca8a3f118205348cb416380560e9c1dc81610356418c039808d011e214c03f81dd023e058a429c88d1272030c015801b011e051410f88d9024a5ae48b343dfa40218348fb41ab8772418c065808d011e06ac03f81dd023e0e9c1e9908f2ae2058c14a899512d2230451f89bf069606b4360814d28bd0a5614a802b02c2221c4b689a51246269a14ac02b02c20a5443e889f110622640d6859f25e21e9214ac295126225ec4bb94ad0b3e05cc8e54295852a253c491894a852b1aec0d694ad0f4a05cc3d7932a82c724e4446896f1332277c1a381ad10a61aec847837b2ae205344e5407fa0c6033406580c3005600b40f982270ebe1bcc0b183a712121b64356828b0cca16c403f8895052a272c4e789df0b3e4bba14ac0cb005a0a2c0398105132a25a45488a3f14c60f7c2f182438a2254820d5d0630186087c00d802b028a06ac14a8073048618c60be96868357006c015814501960ed41d3816107b206aa14ac3a702c1090e065808d011e21dc1d383b507b247b20d5c08d224245ec8af817310ed0416305860d20b605cc8e340d980c6024c04680830122023c93191f7226249b48d8926b248208b406c803b0212118c203876080ff0334065866524f6032c06686650126024408281ab24ea023c304863123f2160c528404580fe0e9c0224105852a182c3049264808b01141218105019a032c5478925122e26ec15486650196024455083d7218d245e1cf807e922318e490b429592224a7a121c07f019a032c048824307460cec1978a8f1376197c54a89250552190c84f929f052a244630692688487011403f83a704860ccc4928a8f14b628942478911055226ea488c0930122426414a90a084870e9c06580c306822a5431e826d0c46181421589fc80ff01fc14f82429213032c1ec407fa14a01fa482cc330b12245a43dd01d10f6406c15e901e90f70afc160907e80ff011403f824381960334332802d0516423484d407f94fe01fc14e808d0122450203fd0c1048601fc082890480ff242448d9467020a030c00d908f122e01fc1dc808080ff01fc3ae887b1222248e0a6859f2395246e4ca891b020a24aa48dca91011a024415492cd22664a2c3de82c3067e490ca85827112d1242606680cb011a024401686e10dc61bcc37882e90b5a) (ReplayFast.packedGroup 6 0x43ec50280450c16183487e90f106060b9a05bc96f016e43f432f8100816f43ec022806b016e43d407b80e3099e03a64db80d481c702dc87a90f101ee43ec022806b0c1a182487390fd061a500205bc101016e437c03d90ed031e3f2205bd0fb031a038c87b80b701d2438c0f490fb01c211c448d82f300ce142a05bc0e921c607a4179806701c243ec04580b721e6104c26a90f708e205d44b68f590fdd038e07490e30b8e43da03cc31321fa136487984df21f2257c203808b00d2038c25b807b046608ec87290e905e201e4a0193ff087e1d8c29e894680f308e403c4039a1d619bc07084dd09aa43f48798039046608ec872941921d100e626a90f309b643e426e90fd01c201ec1458239137211d401c423983e2251a01cc06301160bd425b897b14ce50d401c840b047113be14990f708e6136c0378f5b21d613bc22685490a8a437ca128a0d0e4240343a4890b21c2023c3aa80d489df102c8778041082643cc87b847309de19bc87d4783870e43b23aac07b21d617040b587312849170687680c7051e439406b83871e7a1d9c87444a385e6038403d8f751f2e50ac4e8816b1f8250921ffd0fb008a11ec877901500c601c487383ff26b243cc3ef90fd094643ac7f0872121da43ec0228071094643ac07084cf061e4eec06a90e309fe17047cf90f88b8307aca2144f38c16439a251c0fd13bd02ce871901502e602cc05e80bf09e601bc25190e721d643b442d8371002113ce49184f2894726dc03784a321cd13ce87689b71fa23fbc7cf44a390560dc41ed90ec80f7128c03d90e689472694876447f86160a2a19ec08905ff4e34874407b80f6045e17f90f082030a5c873407b822e437c0808033136611349a4852f094643d423f9015284a01ec05e80b302a64c6c3c1407b806626cc9a484a321ea11fc80a847b21de010408b9425089e113429790df02020cf487c81f102a64d14393807a867b128c87a802500560cf48758fa321d90cf601989b32692128c87a847f202a43ec08b90df01c20cf40f490e321da476c4d344a3806626cc9a4811721be009401584a3202a50943aa80bd03d2438c8768f8b21d6405487b80e3089e43eca15866f0e561fd42e084f28eab00cc4d9844d022e128c80a942501c64d24227852f21be04044e38152894700cc4d9844d21ee4d24227852f022e437c08080e908fa26ec87190ef03d2171c0a987550fea4d64251433d806626cc9a4844f089a14bc08b90df067a040450981530e824d14001897c9427045ca1249b3822e437c19e8101096e136c26a84cf21f243cc87a81f10116038c4d98741137f26fc86f49b3822e437c26d89b321f12836070942a8f0711eca1290fb0f0643ba4e8c9d1000e0a124dfc9bb137d281614990e692170a2c22683710a5e520a08bc117121643f44dbc30f21d9245e17f90e69217045c32f90e70e930c2c8764395a1e2269c87d4117a1da045c0af83da822f0e548788117006611321cac74921fa0e5430990e68e93045c3f890ec822f0e54873811721e2137438bc65f21f9045e1ca90e7121612dc033811721c2021c19e81010c2643f426f84d921f243cc0f78583080e1274a2787170e9206a42c8849292170e5487380e3122e43d448590fc922f009401580d701c6035426990f49217133c48547dfa1ce197e30590fa872b0e347aa433d922e0cf487e82f5136d056632f8158867b245c177810100620cf426984dd09be136487a90f121f243cc145837112be0e5486f853d1462197e3ef8a34872b00c448b82ef072a0a2a19ec2ef004a00ac01880d5057243a417890eb067a197a48bd0e705ee43a4177803105710ffe17d90fd09a60ffa19ac917071243b2049c4bf0992131487a90f121e6024c19a49fd92da43ea251c0e309c243cc25184b909d9277e181940093b7037c0bf807693ab102ca464445a65211124ddc0e91376438a4e7c47321ed272e0108080937705d487b40e381c6039c4dd49c7a63650aa4dfd4252029038607280e11377438c074901493730a5c80a49b7852643aa4d9c53721ed269e038804501aa0c2c4d390e69353137422640e9852e43dc87390fb01d2063630690f081d303a487a847f137103a64db89b321f60114079806b031a43c426e89a921d203544d990e721f60c0c87580e90cde0a7411782f721de4394538804b057a252ca228258937326cc079819701020084a4449b7832e43dc02990fb01e6020439d847d21ea063487849b3a1f6439c30590fc93531374079806b012228724d3c0450c1a182c8788f4b21f925ee3368f72872b0e54876485b87d2216a3b3c2f1057a3d0c3b347638a5e14f44bd407983e207bc0f590df21c2438c3b1807920292696018830b070e0a2a4d0c3871e7926660bf942a932b0a3c87247ef8fe61fbc9f1968c87ff0bcc17b90eb07fe43a24c8c38d21cd26062079406928f0e3486f42ff8c1a43ea03cc95f21d603a401f80790e424f3c17f90fd09be136487c90f3128e28d24bdc16921bd25a60718078831b0114079806b031a101c879897709b225a20c6c18d12ef182487e418d81e6257c25d8977087e183429785390a66439c86f90f9061a063426f93b292ef0114079806b12d24ffc3f9895f0976137c87c85bb12da25be14f90ea92db03a433784f292d30354186860d21cd257e22c90f692970af419149478a66)) (q (ReplayFast.packedGroup 6 0x3e607c82268cff1544087963c8ce70ec461283a71862047c1dc8ac10ce60ed462a4673868a0d8c3d287af22d6319c3af938918d5197e0a6837c830305340c0465d87463152208d51b1ee1062e28d93290a4e0174219803308221034205855103163f240b0865d0026487231ad38106f117ce1a588468b8f093c2e0c81d273a1a442f945bba72249f442c85b910bd152e2b393908a8b093c285d24d272113ce2b1939089df3a7c74785591cf5136608d81dc89ab0cb437c8040898b0c3c26293ad07923fe2269c4df0fe113265898589161d131e0f48208898b026c1eb44bb82f63dfa258c17b281901fe378807e89471bec37983ba812b025425591a9058646ea222c0c7043d02a607680a8887f40cc81a82bd2061105e6e082051b5d104e0f0805503bd08a61148a3487ff030c1124397855256c21cac5a70ba6133c2a643938c6a51cc1de4391a00a09dc070438b879609dcb31438180aa53ca0c0c12503021d5c9bb433d882e1122008c0110c4a188c30f8f30867318ec7de4335a00a1802193c63b04d650ba184c1fb1f650c0eac79545200a109cae542ffaa164deca2042e78df218ec19b868a84730f2cb3142338c02181435386e506dd08360fd947a83e30f3c0ef41af8daa060438d8856831f4fc4339418d89d23aba0b4cbf70b223aba0acc51b0a95055e27085d2804300cc0108144807300e48a1912f057a44ea08bcc1b024a34e2080c5870b16473a07fc61b0bba20f2074c3452335038e32186230ce1038631e8602817b57fc76c40bb879a3ff205bc0e5278d02ce1bd85372715024e966941d055e1d440d4407b869605342b0946880f31a6c9d8407581e2028a020c3c907f900e601c92910582495201cc2c3057e492a008cf410c3a186c74d4005800a439c1498010800b001487682fb21fa0bcc875885b000a43ec02090df016e405403a90e302e600e406b807921ca3ea4390900d21da02ec0648f5b06e20e2c1c081570c1a14bc49a4079800a0bcc14c90ea80eb00e407c8011a1d6001487682f121d20bcc4d090e6800b00e4002801100ea476c25f90fd209a43b203ac005016e01ec01c80ff00ea43cc871807921e2024c1ff93da80eb010486f80b7098a130c03a4093932a010486f80b7202a05cc03d90eb002200e406b80c7012643a43b390ec8127004479e407b8022001401c80c7012643f442d90ec802300141b8878321ce02f402090df0072035c05b9015284a004203cc04121be00e405b84bb0992131c87a91db00eb43f405990f8800b038c02090df000a08e400281590e521c3c39093cf21da01d4873833d00f243ac01c91db01c20e4c1cb810121e201ec87282ff0072035c0c786670cda3f5487e407b8072476c02090df018a030c03d8f5b01d243bc51c90f6820300e48ed804121be07c487c80b709de4052070c039000a010486f81ed21c243b403a90e7067a01e487580d7018e02dc80a807b01c243a43b3899481c306bc10a93f4800b01d4873833d0082437c01c80d7016e40540318fdb000a00fc39f90e506e2040203ac041016e4054a1290ed0082437c01c80d7016e405407083dd00ea1c9c1f5876d21c607a4258858f041901d601c80d7016e405403a81590006045a0acc0390082437c0f490e323b6035c05b9015139e50aa08bc11721d6010486f803901ae032405b901500c61f9481d87210a5e50ac2278439089643c208bd0ed0082437c01c80d7016e405407c90e303d200441b883e900f2022449840798082437c01c80f921c607a407e90f501ae02dc80a80630fca1c8403c4101846600e4063828a81d308cc4c040e3937e010601c80410672038601c82e121d901e687b84731331010687b80b7202a010423b90fa8083010407090f10a9243e487b80b7202a43ac03c90e709461dac3f980e321ea12f42dd89fc81c7010407090f10a9243e487b80b7202a00e406b80fb21c605fc0f585bd041a0f7487683892c55038648b807980f61cc40b590eb007202dc2e09014808301ec0b48991022e01ec0b4803901923d6c1c883852bd100e603c90f10072010426d818d21f101068768079072900e607490f5020201e4878807101c600e487382f3016e405407082e721d20564877804108d2299c04590f309aa5024876415985ce43a4048810100f243c403880e30072439c17980b7202a0384031840b0606500c04590f309aa03541848158860701e48788303088a02dc80a806301c6038401c90e705e601e487884d521e6136c87c94430f3203a487a84dd21fa19b419383dd05ce43a438490ec85cf03a487a810100f243c4071803921ce0bcc05b901501c2018c04494031eea0b9c877840b060652249a490fd01a61cbc1ee867f21d90c0e05b901501c600e4873844f09450b9e020846912d103a60ac807921e201c426790fb008a03a211cc1e921c5056687d90fd007213ca080c03921ce1c5c08090f921da01e4878807112550406876807921e201c425e84cb098643d487e90f3061e4f9203cc91700731d2401c807921e100e601c90f500de133c49180d480f300e487a806f21f6011406a84d312ed00e603780e3062602dc80a90fb008a11d406a803921e2182487e807909be136414590f921e60dc411c89470a7a056451a80050fc21cac080418f85e2252a0c6c33503e2437a071c0e321d5040622e896881c7) (q (ReplayFast.packedGroup 6 0x394a15904f114e418225cc96b125a264c4c7415d82ba54fc087896a82bb2a5c54e8a890c4e48ba088c09d078e0f2ca5c83ba813b0f3c1e5809d02ba057c0889328813b1b1c7e19427265e0272253d03702ee457a21bc17520550276845809c86031b8c2678c3a813b0e9404e420b87c63e04435410fa95a0f8c3e39311274e553a04ec09d038600ec1e783cb074e1b1c371851b0dfe4ca47e1811f028a043c2a7859504160c044c983b7035a52b43d2939d03e607ec0bf817526221f242ec8c1b0dde0f8439d866b20b10ede5a3858b15750c06180830f954a162c56d430186022e149e28b86860307ec2c58d2129c64e9a105c20b04530c3c5c4420ba652047c0d6820b1802086e2c48be884171eb442c858b1e2e3c5435889ac813b0e9c04e41118dfe051204ec3cf11a61b8c04e85d90d8e0f3c1e58fc30e7a4cbca1340f39bd6162c5d8409d879e0f1c07980c5013a087a079c22904360f1c10583cf1f4e165436383cb0dbe1b8c372851b0dfe4ca47e1873d0aa2008420d80f3086a1c840888301076e4f141ebcded0b162eca1dbc3751bf10c067048e050e5637ea114c3cf078e0e9410f420b879e0f1c37183a5041503ceb30921d028a03ccb3641c3878e0f3c0cac195177616245db41958b16164470f41118d320edc28d9453200a043c2a7967b299103ce205874c817301c424389c0813b0574363806f00e2033c2a883d70d5202e201dc09d00761b8ca5c85d881b7350c2c58b8a81af36442c58b9e817f09741358036807702741e783cb078e0aec39e8fc309361b8c3ed85cb265216cc0ca8fe702d614bc01d932f0e9a0f548a380bf114e41548d081b710dd02fe9f193450ed61c9c49a8fad20e900ee7f393eb23e2483488c906701b600ec99790670a5e4824b618228813b0f3c1e583c70dc60c0437f93291f8605140878111013a02fc7f387092232070c8f840bf8bb211141eb9202813b0f1c1e782bb07964ca493085f9088a1b8c21b86ff028a043c38485d10b4e3fa41eb899f00620084015916d01e61cb40438fc30b661b94390809d0cc6521425c409d81ae3f548a3809d017e3f7c96184a710521cd43fa84ed09e211d4325930089734aac86692f725e6018c25f409d933e1c4c25c809c933f07b48e4409da3ba43440f6809c8e27021c04e90d120aa429c86b84a700ca19bc389409d80c600ec04e92c28e134cb450e45f99f861b8c2ec932f26521bfc0a2810f0a36269a04ec4a70972027221bc3010dc610dc2fc858b1bd917e6994811f068e162c3ae8a1f1e2d10de18083cb061f162c6914301879e0f2c1e3830117122ddc187875f170d0c3e3718a0c8417082c10f85d486031b8c51883cf145e165493e93290dc60f3c1e386df079610dc170821f0bb20f5c185830f0602033c06583d50d8e0dc438486e50042146c29386ff2cda1cec7f381450d560b8c087899f0bf211ec1d38683255a2f5c6088629183510de1e786e3078e0f2c50984370bb2146c29386ff26521cec0a2810f146b48ac8588173239110de1e78a310dc61b7c1e38a2f0dca10dc06180c50b964ca408f8a34934f269ca1386c7077528d60f985950dc61b943ae8721146a2ec45d78649037528d61a394ad2b2e2f12518c6e30dbe0f3c372820b086e1752517cbb3068e4ca408f875d183a287e35893a2943b146c998852694272af43af8aa9157628364dc927d140b07ccb5045478d62151a4efc9df079e302208bc11716c127f62c68591180d277e371875c93a308041f149cfa6225102334c669244619ac91c46698cde19a491349c783f652b24dfc6b70c9a416a4ddcd251706080467349b9a0064e424dbd41d1f6e4e2a4d9c3452cf2527c1f1935b06c659a407282f327fa1d4a4d3c6c30e7a15424d2c64d037505260a483b69247248c7228c0503f62d324c9c993274d06d60da83e28d3b1a7435186a92d2114fe288859f0a7d268635a86af1b0913ae35986af1dc50636275818c827304ac09c8036926b079c49a47318d6e1cc2395c61b0e55152e102854a93330f24ac8421d8df608724cac6fb20791dfe19b877e92df05c452f47dd8c7625ba37fc51b0dfd0fbe07d88250fba01141f793e71fc926461e69672897f12fcb0449818d6654924bec6df28a125ee35c936492ef05c4b42496f878e5a224b6c42b208125a631e94f692bf39bc743859b1cf9252e07692a8928f016c9c7493581b64252453c1ed114d24c60ca889881bb016c01b827d0852554204cc0dd27d20262495c6f30ba10cf634c86a70d3e0cf2491c92303fa08145e04923a9862c2248dc13b2651152e1f18f810a95245e31d932492171ecc1bc41af829a06ba42fc14d23b920f60a6883c90b712247af8486907b0d2c2d7482b879e42223f9c139085a14aa3f7c34b22d51f9635c83e129361bb208cc1191f4214a23f0c4250a4d1d9e08f95f48ceb11443b3450d8dd6143433a47df8c921adc39447db8e661e66994851b0d22149a19ac26106691e0e0fd9003261d1d9e2ee861f0c291d8e31e83c7065e53823abc6b106ea106ca75884f0b5221323aac24f1f311d4678b81a118391d26324864d1e6d1cfe79d86431e711cc62f1864d0c2d1cbe1f882e28e5717749cc923b1f211ca6480867081ff192407f47218fb61a2a38bc1d707e6088a255c0891f5d025604a84ab22051a462e895c30ba9) (ReplayFast.packedGroup 6 0x2435886210da22134988909313fd214635889c3018a273431086d110aa1c64038806b090e13844289587151103164e18009018a25e44f996ad295503164e18061018a56f421588a8818b018405c80c500e2224c4e982db044e159c10289d723c5224e004889293af48c4306923c93a701c40359622939b0024038806b13f2286454049c9ad264b324e1d4eb109e20742ee861d0012270c2f8841b12f227b24e1d61f0012278c4bcc07100d612124a9c06f00d648548484061874a01824a1c3cf05c923c69ce88db95f64dda030c00900c2224e4f689e284fb14f48e5406184fa224c030885107720ebc123807100d6121420d88db0d6a2724a1d86211fb2254a46dc961152657ac542427d80320ebc030802710a209f414c880707512146038806b14310186037806b11b621441508061118f18f4215913c90a3214446d897911260ebc1dc806d00d6066408f88f1118e23de47b85911441231e35a86d1109e4e749bb88c70b22250a478c9c311e2164450d49c38c361884542485191b6224c0f9819326960ee44e180b900de01ac4e682a106260f943e588510c4253ac54049cd9f6602e24e4c3751501236e4bc807100d6121c27d88db05b525e64bc964b075125e606880c500e201b403581370332084c284848692e70dd420d9566919b18f4501454d879e18f4a3c43a980e201b41d494a30a99224e466889300d601b44e6489385b6161c4bc48759126164443a48cd919a16444b949c39442162452b49c18c8a27d24d9c63b284525b6038806f2879235632186708173277405c89b2911314f48e440b9911202e433380d1019e01c403786630c924bac943860d2601222605c896d1392222446a8591138525b6a0f8595278a1d7c4ec488981722704036806b13ae25b44ec8561111227361098a7492db1bcc2e884e112da274c260859f1399275e297903e938f177430d85f08173275c4d989c109f602e24d9ca3b05b502e603580b8935b0854b2649a780ba576a4d0c6b30d6a25d24cfc635259d266e2c68dbc92d70d2c1a38cbc926b10ac9ee86d8925b053483b490d83e21232469d38d05c9115637c93710d05036622a80d8916f4b6c974845125f9229e042808b222d21be35989a090530224042808b226d201e31d82ca8a7b201c29e8537256d201e95c8539258d1f6e27d84828ea7207441791f5095245a23a8c6b114591d262c68591239d1cfe2b4855d1671045e5b081171c0a39644e38d388e7b140434347359e4e3c82397c9fd17ca163c75f472d81223fea395d30d26265102393d3271fe656c2389ce650b222f42377cf3b0c363cd2366c52f16223a342ad8b1c8c6b1d2439f425f8d52147428f825f017517e6a7190928adb2c4459d8e790aca3baa26bc5330a6e471a182c4d7060914c6123942085b3187c2ee82d889e716245ff44f18a3e05120ffc6e30dca07fa25cc63507c50f5e1d38b9283ff0ccc0ff868285df1b0c0c541ff879e1b8c372826d07ae44f201dc09d0076277a088c7b92839027601d83c7079e0274a9c40db8a36149c3a681110e65027606d809d068e5264177949901b6027425c84f30b1e06b43d2871520e64e743e49311057614bc278803b0c5a14c42b486cd0ada264ca568a6f07c21bac0f581ff03423e5417884cb14824f1a2b6cd99074a2d42298d49901b6027435893a489e7036ca4c809d097200ec1e784f30c4a4f5c60544f381b6526404e81ad0f5a216425c803b079e13cc2c3908289730f3c25c80d78b1e035a278c1ad0f5a21640a9930c897312e401d83cf09e2162ca298bce89e312e401d94531cf912e601d83cf1806036c04e834729321874177c6b10f4d08a65e781c38b1639f2088c40b2cf5043e28d93290e9a505c09c40db80760f3c1e58b8081af161c2c68bdc813b0f3c5d4803ba932035c0e1809d069600ec3af852f079e0f2c06d954f06c61e949ce93110f5e1c543e492cd283a41cc3a886bb295a1bac9c5967907c2132c17c81752cdd036e06b81c3013a0d2c371803b0ebe044429783cf07960aec35a815309e212e411485310f76507406d81f307c6416c3e587b30c160de206dc045069614bc2ea85d90b2a4c64087949f1ef20bbc072817501b6229a298c6e30f9221941f18a05274d13c635a8fb30da207cc427884d0baa1eec9888595283a4e9c5c481a11a4512e631082bb0a5e00ec0e180d7013a054c1e783cb0dc61b9430e862519f233dc13683332b9e1a0c1ebd38327723f9c39741538d6a0d2ca3283630f4e1e949ce87af0e2a1f24ae2941d07c60f841798845021205d4072815301b71d4c31093fc813b035c371809d0ebe070c1e783cb0576526425c83d72652146c7e186910b2a4e9c86e8865273a036c316862709e2514ca6e8cd289e34ddc66540db8b2a4e9c43687cf10ce1ecc432939d2a7e07cc86e852f01b626cc9998625199512e67048cd902bb24349bb81f30f4a1754988962081b7381c66b88b72715035e0e183cb013a0f3c3af80db01ae12e42ca815d2932264c276cb9d0b16363a25cc6e30baa07cca4c94ad02bb32ec2c58b728223529401d941f0b2a0f1c04e83d500da52c403581c30b6614bc1e783cb077600240b581110332047c7e1856d1006201c806872702ba52d44ff893b1326266a0aec41b0a5e514c999815d097214c454e44b9801201b403584b9293e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c38485791cdd0f161e2852d14362142430c6b50d9e218442787bb283a15e40d78bcc93fb2f642c58e8686df291c4b68a3f13fa29241b78bd51c2e0ebc506436f86de04ec43590dd109e1eeca0e8579179a383c1848b1294af43742da81c32ad90dbe294852d0d52106c35a886b2876213c42c82470f7627bc3e7836f283a3ecc4e483cb03722d92524ca49109e28c24fec3af13f929565ea8a4d83423a0a524c7bb283a2f6470d81b91f65291e4b683de947f27e469f86b51b8628fc6e34a438df608640204a3f8282214c2968a1b848e286a0b1c31b02c528ee43293e09473534473f4a318da221ac35a8d6c90bb35b46b5820b1a9d00fe01f885c945f164472f4a2da8da0ef2507c1af141d1d5e2ee8756944315846df418183fa156c0c04a1f93ea2f5250dc41b287528663868528942707ec8104a0f979a16245e44a0d9d362c6c1848d6893ff2e842c78dc093fb3a4c7098bd1162e0c246b249fb84ea16442c78e6284eb2f3c2c68bc884c70f2c29580c50a3e147413a8263006d27e65d085911b790cc6194833101a927d62c88e6893e739ac2c88bd693df2ed44f6c5911c15279e064821e83c714a428f933703c52646294852d0a3e147499b899093c733ec56b856119e1277e7498b170ac239ca4eece6b0b123a124ecce830b1239a24ebc41b272a403a4e9c5611cbd081e1038e64939b358c2c68d5c9337266c6e049c38f0206b23fec6c10ff92706705858d1c21268610294950fdd25e60a0852910a614b428e89789323269c219498fab6a33d24c4ce6b0b1a3a324c3ccf50b1a33ba247cdc31d263a447098d65091e33da4bcc05f086525d6b4795a292e31474293496d873605044b0c25f0a511266923937d026e084c29685d900b2046c24c47e9a23e3a22004c0090fd11cb6004872c821f002408749478012251a12fc00904bd02fe00480be8273002409c472180121c8206ec00901b905460048150871700241c54239801208e21c8c0090721135600484d492a70024802494980125542181c009060524ee004899091ef0024b2f48e1801259c2454c0092cc5225e004966c884f0024213488f80123ffa43ac0091fdd21c60048f9c85630024158432d80120cb2412c009267d099e004826681ab002406a476f80124c6201bc009006d1c36004930a8d9b162473e466383f60494a56456d86965074a25884507c604240dc81a9002a164a247c6b5068e1e9c41b939b1f66047c0cd831b03e607c463643f9874e30c21d4c3a71a7d0cd6109922885bb0e9c6ae407f8c7601fa16dc48f2305081e2c48e7e835f16442c58e6081d320ecaeb40d1a0425794aeb406f8d9a15b2035c009066901860e4821e80531bdca814027a8ee4eaa004c061076a0022012c5e30edd00260128979001100960048061004e0cbc19d842b104a1c3200cc6fb26dd002603080250012086437d83c9004e209406896c10bb1002601294b500c20f240138029104a006416d83ab07ee0e7c1fc80092b7a24ec4b885670d6a0d149d1811f05ba0792012c061075600640128029028a4ca4035406d8c4e22ba035c02910ea23dc030839f1342009c1fb8019004a00a4454814500d601bc4ba406b80da01ac03788e1129203a4092866280df158403741498802108a038c561035d01be030806d00d60fdc8be4027804e00a61d98060804f01841cf8027131e0ea4038806b029201bc1508247090a10ac54288a913a6225c5494027829222a4038806b090a01bc1508247004e10aca318953005229ec3a28207141e29242478a7c829322a44388061104a01bc035802500320a84123839f001252d449d8971135e223c0a4941f26523f0c0a294b307924cd24adc6f92771254e030882523fa0ea245ec11f0a1e14a2438d4a710e1225eaf5896090e3225ca5a932900c20ecc454888f00c20024ade893b13ce21c41cf897090e321c442687af11630d148b548a98756018244bd5bb00c21bec2ec82191151223e44785690aba225a447c88f0ac2279a454c061004a00644c340c5818a0dba067c141019d214e0a08853017500a606880291ec12146429836e8ffb05341a287fc8cc7233c21b89cc887717ec373437fa9a64d7a07fc6432bad033e05d80c58d5214aa05cc63d2649018606780c501721bc436c86c507b21b0c030800900e201bc036843b13a656f44b889e7029a46c48e3860d239902e606289c100c202e406880cf0cc60dfc4548a8915020e9c1ec85f901fe290a1bfc0c5074e22c445e80c5019e0344331837f076221421bfc06f00da25b41bf89532372184c8f24953819e0f64035817721690dfe038806f00da01ac864817706fd214606783d901a2198c05c80710c362a5c4ad89890d6e0d1425c860b10a122f606280cf01a2198c038806f00da01ac1d388b101fe270c1bf817f20b2183482448b1819e0f64068866300c222c445e861b0c924b3a07fc17502e6254a062c9c1018a2a140358071001227ec24384e1090a106c4eb80ff1539275e54989d313dd2736036806b119e41140b8902e938301c40358a191381270e038806f00da46d48db91d4887710ec9c949c1818a018400480cf296a56f41d883a713fe24ec4b883d9138227e437895190c724ed44f38247125927064ff80d1019e01c403786671382198c449d2cf24ea214630692bc818b270c06289cd10a2) (ReplayFast.packedGroup 6 0x18142ff843112a5089619d895a83770324112404f8c3a1a441cf861d074a1c4c1ce8a5f059e21f44dc84fb0dee17442ca804526661c844d28a6d009e085c9e181f30d6206ec37281e3023e28fc82d899314e319346834a3f9bc2158457c49a59ca22c1c7188e4b0ac226924dcc87d073e0b3c3898a6d14be0e9430e8a3f137129b637b83330c760f3c34594052ccd28fe365862513bd26e61cf861d073a28fc4dc862519ee31b46e1939110b21f3c42787bb0a1649441f04a5f8c3a0e7c167887d0dee011452f84fb0ba24ccc2d381f302a21a143208a690d221abc82d4a699c46162471d4a5f8d8e062a389c3a50c3a0b3c43e839f0cca189438941bb8376543c9c24a578dee1262332c0452666279c0a884fb26661a14222866494ab2ad45938097159526e63128e12859f0e7c43e86670c3a1ac41678f1f1c860e7469283a5169629547728561261e213c42c87bb0f9e37bc28589b907c24c547ca82030c9a3d2252ad3291bde047c0d687a51e324c44a7842cf8c3a54cc16783a50c3a16ec1d6c567075929362c68dd2859f18741cf82ce949300749e14a479682161c5a54a3f8c4a3a52209c51b1f864ca499790568137104c9e1809a9473558c7454a3180b20792510cd0d14371634695404f885a1224027852c941b1b9489c4131828604c24ffc1390a5119e633c852893ef4e841f149f58e760a824e8c5290a4e0084aa449cd8ad239ea403c333100d26465f685911d452626776858d1d5925e63ce832292bf582c692487d8c3a21f24a3c59f274d23163929680910710b4803487d8d9618849aa85891e0d10ce37f84331f8514fe2cf86b326221feca5d86090a7d04c6098803690eb303c2c58f0690c32fe42c48be090bb2fbc2c58eda90a32efc41bc58b1c751fa655a858b16811c7e7c194208e133b6c2c48ea48d233c2c325c5891d9517b6097803689df16349aa43c5928e14aa1d6c58d164d0bde2c68ea4859f163471141578b2a055a14ace670b222f4a13ac34526a108764ac86948387551c99440dd80f627cc03d80dd1311054e12380ba81bb037403d898900f60f144f9407b835e01ea059ca2115e501ee059815303860a541678bd1174209d437c85ed043a2aac03d879917950b3e0a989fc852b054c1ef41c382a602cc1ef89fd0c960b3c4ff8295075a13bc17b8201038513be5e782f70b7a13ba1d6cbd11d1208041d642cfa72249f4167884f10b21eec3e7941d2ada068470789d11cf9192e4f786f70e260bdc0f985d50bdb1654277c61d21b90eb651c811086731bdc2ea42f78c3a082a167cdaf174252bc6e0415382a60f24167833909de17b417b83ad026e26421d6c5670b0e2c4a17bcdc11d120bdc3ab8cf485ef05041d6932905ed17b66b193050ace4dfc57244ef89de3a3a19cc883139a0ce49c8884d262227dc98a864d1d010ce698a864d1d150bde58a807b1ce10b3e0a980dd879202cc46286f9043212644ca85d90a0225e44c8812f11320cec521887110ea4d8cb52830b06720a8408d80dd1096149a0a9c0b30bda054c32583c5059e38447f88e0d26fe2bfc2b38f930b32383a167c34b0d6a1a44167870926fe4df4287871f131e1fa417b90dc8fd3257c2cc859f1ce11c7e9be839b04bd1c260379329023e05043848b1515ae264c2de94ac8e13152c67a946502ea52b2167c34b03664c344dc82cf2896213c0f9816d0a964e743dd887d077e0f340a095f48d233a242a58ff12aa62c5a1e2c3c50165192e05985ed02a636bc3258dc11fe236fc9bf8af3082e5132325cdaf0d6a1bdc24c8af30c9615846df851b270e4ca47e18ccb023e1a441a283630b2a1c7c3d2464b8dee49f42ca93a12851054e6e58e951c36054c747864b09df159c277937f163d192e9869429109e07cc10287bb163e507409b819b03be07c41e68c732a2e33f20a9cdcb06961bdc24c8b1f0c96158473d9387265233f408f946502a605d412787a88c970d2c35a944b285205340b68e7b27464e1c67e42cf86964c347c9872b1372512c427885909961eec3e792cd077e0f8417882ce8bdb02cc6b68d4f078a358c2a58ff115ca4dfc6af43c58dee12641b7c96d077508be15491d6816702cc74280b32c7d07b60a6859f1ef102ce0f680b3045e449c31389f4845f07b438940b383da02cc4fc836f07be27f4518884f0f76507452a8a31109e1eeca0e939d069608bc2c581bd06c633ca1b7cd6519ee28e441b41ed802207b217bd2e70bda4d320f6c1b3016607b41b782f7078a123c4ec822f86961ad4518931721ba213c426864b0f764c443d792cd283a0dec1bc81ef021208bc428448f9cda162474343c59ad235b498b86451acd0bde1e48e951aca33dc41b93d70336047c0ef82190fd107b60d980b3091e28c4427884d273a1eec98887af06de0f1435a834b283a0ef41bd837903360bdc0f68109045e1c2498b90dd0996214467c8e171f664e6c14682cf81ca0b3a428d0dd283a1ad49f0857919e655d404947098d6a33f470d87a7115e3ecc08f8c7303e607c21e2ca31109e1eec6b68d69196a2174aba93d714de07cc618811f033607c21b7ca31109a4c440c3cdc72126372a059d43f148e25b451f836f0e2627f40598bd510d6213c3dd8a4d283902ce43086b514ae1bec1e2834b0d6a21ac86e884f109a16543dd93110f5e17542e8941d0166)) (q (ReplayFast.packedGroup 6 0x161c5ef426b952e341212fc029162d078e08f91d8816f1c34196409d8a4e13c4296402990fa011405b809d079600a40a08263085a109413488a8813b21f405b80450d96013c31d8333013a0b9c8458685064e09ac12e84d3290e1dea04ec87d016e201c31d84ff09ee0274b5286f9280a078c99187f10025078e1d983c703c5027605b83330c7621f402786cb008a02741e783030a8a0c9a04ec87d016e0ccc31d804f0d9601142ff825f0c5e09ac12e870d0fc21b7c04e854b0a524da436496568fc302dc365804f10fa18ec199825f0c5e097427f877b87e2170a317c3270ef63cf418682e30516007c654425f816e21f427f83330c76013c3658045141a0c9c12f826b0c5d1996216805b0a5918be386832d0775134e26988f68a971c341968145006e1094004432d865a14a22a2c25d0e1a14a409780bf09a710944a4432d8fc204e2193c77b1e7a0b92181c3cf01420c9a167c8d30541097e00f825d2d39078e022832d2d4902de43e802903c602da081c0450205078e31c80452d3210ac16786a52b66254a081c271127502de014887d009e1b2c05b964b09a60dba05bc0b70c3a54ca05bc02910fa02dc27d964b0dee4dbc4b68aa4816f00a4027887d0d9602dc12f810317660eec1e6814103c5040e0d986b102d6559c9bf813726fa0c0c30e8103079a0eb608d95dc82072a64aa08a4d1a063bf40818c988607013c33285590b0e35f212fc0b70052013c02283c9042a289c0f1811f0282187402783ad0606349205bc0290cce151405b854b2722213498887af12c22a3205bc04f008a4df412f862f016d15162a2861d11f62a543268ca091f74e4442787bb149a4a9cab48f188a8b013c33283ab0b1a30cc65b8d410a8a35d2269c6f709f608649ea833b0082134c342454b809e18742a54665809e2ed2014c87d17521bdc27d8665277218e40148a0109ba23eca4384df0676087c2e948fb89f64dd2332c6650c3a23ea5dbc21f266519965db8ba910fa4ccc33294b929992ede1d5887d17521bdc27d804f06761a1432085d10b2a137ca5d8865273a16c4994811f0c3a5374a984ba990fa26945d4432d8fe20cb25dac61d1b252ecea43960497531874a9d4a8da882193430595c51a0d2a065468da0865b1be4110832c8607497c77e81ad0f561e9440b871506064a9c1548ab92b42556c7f6857f1b0d078e2968fcb03c525860a0804512c12386216842511c118be9c8884f0f762134357937d0a1e340c77e93151f9a0d1c31783bc816f29345cb80b7150254f466840b7a72221343d786af068a545c82e8c4d120e02dc6214b979a8a16346a04b8b9906163464f4a278792559c09b8211144d2dce5978ead0fde376a26ac29d0909085606380c9042a0f6c26a4abb95762e3c2c68b94969b1654a9f4b4b879618ec46c826906663cf417682a1075e013243ec87d168f189431089d890fb2d2c5a38639114a0b3c022887c968f18945a34b4b8c4a283a43ed54511ed17fe31d833303fe44f4136887d05d9170e2ff82e482070aa41a292cd05fa1ef43dd8319067e1ecc3e481ad23460dec1f185c3020503b607682e8962735742c48d6090a7031c589426782824a3c42985290a3e099a5a3c04f00f510ce9948021086501ee365807a962f2c5c5f2858917f92c5e2c8858b1d692c567138591178503be7e580c701de2c4e1ed8a4295f335e42c88b9a95e716346bc4ae588be42b24d9c9b311b2515c0094ac196f616245bf4abd8b22162c6b84abb8b1e2aea420c5690ac6210255dc5911ae52a960278f88953b35d42c48d888a9735546c98da10a962baa54ccc5d1c96390c7188db7054a3edc95349058b22241254bc5891a3529365268dee952b4c546524a93972e16446ba4a918f4a1ebc9ad40b78e5602dc93e4a8d9e5e32946fe8a898552091205bc655261a21643e7872b099650a41f081eb016d2a160729600950333942c68cde94ff10a447b4a7d93ce174a4b4c1ff12d129ee02b805b03c929e61c382a0947f10c4214853f912e487428d871312a50c0e619858d0b123232027c04f134a14fc181839d0c42189467c423384e208ca4d2c42b008a28fa29fc6210606269453c853f0ac229d675485891dbd14fe1818a75009e10ac53c96312c6a1b4c4268a7b1de614fc7864a7b909e2134988882f0bc65414a9585a90aee37a253cc04f28a629d6181862513b126960278045134a297e2158a3f8a4e142c28e851f127d26e64b88f4c934b0c0c1d286251635264e37d9322927f09cc130803691331c344ff468180264044b4a450bad5a1802119c0450c0208cc2f285e702610fb606380d30a110f9e285925e878b0f9c1f64303809e18e418183c5091713ec01486f7113228021e2c3030dee013c31c83c529ca013c31c8303059e0f1436589f10a0231c419981ff22450e2e098838a878b013c18186f70c72122c34083c51133137c2e843c58dee18e450042cf803a10c41e282ce8917013c18186cb13e218e41ce88a5073e141402295450e1a14a437b84f929da011409c8899127e1fc434183d109164cf249fd6810d230f4499e43c5914a01142fe86a50d3e1a641e243038d22013c0228639060600cc2158fc3127d21f67f3887c927f573c14e8f4c90fb3f8c07792488e271b1c49f4691809e1b2c4f8862513f517fea8082e8865b0cb41fe42cf808a) (q (ReplayFast.packedGroup 6 0x1ac4031433d8bc6193c21e861480c71b3c427881d23d247d4025841b105e3fd42f1844f0a4e14b4287811f0be601241a7834d00c62bdc2c58aa68613178c3288872841f19d42ee86b100521b3c42783750836149c28785f311f5018e36788570e3621343fd814d00e2150c0c182030802018a100cd81115e30d2047c6cb077625b404741bf9a2658dc67f41b793aa1122098cce1004a33aa071c6390d2102ae0e09020811f3e241c8808f0156038c2c88d5081c71ac401486cf10b21f3c42a88151f9e16446ae8ae71ade163c0fd80250bc635cc1f28af913021bdc18986392ac902ae0478b9117322e342f189810c9a2e7a047c39101c61ac4014820f0612088c4fd833d040211e431c850501562294aa2923d22aa06fc0db9195241e023c0984201844600a42c8923d040207ec592433d8d620c244fd80290d9e21343fd862b0612088c107839104e2038c35880290d9e215442e872f24b648f419e92e90872511c5f64309841e0e4407183c3061227b413886b1005211e431c925b2a8a0cf42c88db1056e315c70e82a908724a7223cc0290d9e215440a8591162a009470e43098b2200a41848af515122b0a1e1c20f01c61ac401486cf109e1eec23c8b65254e2e82107c029041e088c1e1420f896616cc10788371c2912ce5e98be3041e16346024479841e1ac423c8bb90bc621d223cc0e30722083c13886b100521b3c31786390a0a496c302833d0156106c42687af10aa1f8c42787bb10c22e8c5d2843908f212cc8a8462f80521b3c3178854841f1ac401486cf109a1fec3d787731c66083c58447738d6200a4367884d0ee616cc41bc6b100521b3c42c87cf109e1eec2c8858b0ada37523b9c7fb0f5e2adc1078bf08c572ef45dc8aa926ce2eea193c32717b90f0e491923c87230e44315807a8723038c3b9807b13660e4441b86b100521b3c427881d2c6e2c04367884f103a47d420d96370bbe1eec6d885f30a1e14ac08f834b18ae387415483c300e126ce01486b10d9e213c42687af072216443dd8861041a2bd243ad5250c9a2f1a1c8c6b100f600a4367884f103a0e4455a963715590e4601486cf109a1fec3d7884f103a21d416c839090eb2f6c107c439041d18be317885d8e32205432180252bae2da2317c0290d9e213c3dd862e8ee71ac401486cf109e20743b98e15166e392a3b9c6b100521b3c3b9884f103a2174014830890bb2c645958b528ee7213c40e8bd3181a0b645f140e38d96038c5a583ba87232ad45f787ef17550e2e31d826906660f2c17686f7267a0f5400989b328290dce5e18205180d038e36583bb01c6050e1368372818b0f2c8bf8391028603121b9c8ed0c7a22949c1860508620e2a071c6cb077601ec35880290d9e215440a837301c636746cd80251b01038e03d86b100521b3c42a8719102a213c40e877323ea58dc0718d788ee7368c6c185dd2aee369a1b9c269079645fc0b2807b0d6200a4367884f103a21748f088750bbe47d420d85270a1e1474423844906e61dcc14b928490eb00a403d86b10d9e2c0c21c837525d2106c20ac4150891217601486750d621b3c42a881510ba009443a4675805230345a983091c95038e321867501c52cde16c8e2496570b645944b03909e207416c8ea68e7b1bdc39e49ad878e26b2133c39b04cd1c5e0c9871695e703ec7dd48a7810e229a3b0c6df0dba2832383c10b0e0d018e0318760846b1b0411a481383de204a1c8c8ed0721009635e8024959b27246fb497598ea25d2552c5891e212a8e2c48b42953313a498449d78daa213c9ce881d0bbe275c8fa4a97970a097c5c44a9588362692546cb7b14eb162c6804a4d9a1232dc12f8d0c8f0715a43c14a278ad2157459b4a1d83f60f8a506c2ed05d60ca415c4a0180522d7c60c8da70612395a4d2cefd23ea150243ec87d17c52666712859117811e0e2ae8b028c572a4c31585910f063542315cb9117322e3c210862a8f07164457387831add23865e385911c55008e061822700450f0e0dc83c2819f0e6c06788e1017525860b791e08437162c10d472b80521cac9848b6d041a2b3247dcbad0b223752469c13126511cae1f0866d0e55083e0a6820f22d522a643e8bfb0b122f8a43ec58b0b223aca3f0c02908362aeca9d86b50fc12186544941d285206e45b487ef15451f86a1c952c8a97031c1ed899883e304dc0f84541aac2555227fd60d2c1d0cb6109854080531884014425f8c8a1caa014c25f0a9600a436584ef09fd097e43e832d2afa097a3bdc6e10dc60b922a5c32d0a964dfc43e832d009e152c10981370a83046486144278c3a3cca196c029065a161c2c68eb4865b0cb4213802909fd13c65798d94884f00a419684f100520cb4365825f12da109c994811f20a64d541a2858906c61e949ce93110f5e1f242a0877b10c21f840a396791e2921862ca938b1e291f8650e85d303e60f8a2a0c9950b2a3c54a958f0c884f00a42138b2b0b122d12213c04f0d96097c4b683bb0052013c12f832d1b56109c2b086c8884f1b4c42687af0ff629d44ca8595029a1504349916a86af193439543558d4e0d541ab84272b0908ce21582328ef7187472646c98c3a3bba317cb9b182a2dbc9538bae89ef188427b454b90fa269412f86270a8b241443044ff8c3a3c6a27bc61d181d13c6027861d1b390cb64d2887c864f) (ReplayFast.packedGroup 6 0x50c2ae807a82871ad409b86cf109e2074296841b23ea29a2091c213079e079405091fb26f9023ea2e821326fa04dc0f281df0a5a4fe421881990e1a4e0c24640238046023c0918aed0ac215a46c18d671f86514c20d83751b35048e047812315462ca2091c1430246008c2b4808f0d6a00a40fa86d110b21f3c10d8a1d17a5086e7e1841b0d6a00a436888590f9e514c1ba8a1d181907d60478e151f86514c10d41438246023c35a80290a3625b42948d07023e5362091c0230ac2023c35a80290d9638cc36888590f9e0dbc50e8bf0811f048c0478ae70b122ba2091c123004615a404781f50286514c1ef41f58246008c047802902863f0c20d86b128722a4a0a1c5611129048e0148023011e15842b4896d0286048ca299329196a35b408f93d71a7d050e011896d0052023c0a19329023e3f0c20d8187197e36849eb8d46830f50e484386af198d050e2b081239ade16246be408f82460e440a18123011e1ad401180290d96099c0c386d1109e21549ce871903ea08a4994811f13e24ddc56f8abf15b22a6456b4229899215745908589166107d6133934b023e4ddc384418784ce1ad456a8345030e2bfc3178782830f18ac9a5414382460e44091802312da00a43bb80170e11048e35a8023005215a409181430cea1b44427939d030e4ca4a29811f26ee283ca29896d1995061e011808f0ac215a4091814300521ad436888590f9e213c9ce86cb030e319c0fa81f9945e2f2a0fac96d19e227c49bb8e7702f640820c3c023011e1584091814300521ad436888590f9e213c9ce934b0856047c29393770d4a52ac0c381f503f207ec2c890211d5107d6642858b16d1061e4b686508287048c01185690ac2023c35a80290286514c62a86d1109e1eec9538dae82871ad4706934b023e38b4368884f273a4ddc670896d0b162ee2091c6b500521b44427881d024625b42598023024625b42b0834c82471ad401486d1109a4c44427939d103a048c7e193290836047c8fa93771a621934a2041238046158432740c599c231648858e30811f048c0a180c5011e164459380c50d6a00a42a1834b0b162bda047c0c5011e1ad40148ab50a860d2c55340c583ea008c2b481230d6a00a411486750da221349888277018a0e2c0c342778d6a00a411486d110b21f3c50e86b5005208a4368884f103a008c33a8561011e12cc5d24229804615a4091808f045203144f7422980521ad404780230ac208a4368884f103a164413b8fc3083647d471142778046158435a80291c62150c1a58db284532ee42528bbe83eb008c2b385690ac2048c047802903ea031411441f58d6a2644252953a818b09dc21580c48247023c01181f5061d005e35a86d1109e4e749bb8fd9008e21343d7834520ba20bc2ef8ff52872092c38d8847024616442c584050e16005c28c87d90aba108a187c30f0d6a00a4368884f103a0d143d3811f265214b420d91f50fd24d2c1a785910e572c842ae8b0e869f2abc2ae8aaa83eb008c2b48561011e1ad401486cb0da2213c9ce81f5069e514c507434f918e278c87f8bca83eb1ad401486d1109e4e7440e81f51f864ca420d811f23ea4ddca9841f58d6a1b44427939d03ea50e420d852d023e4ddc1a7471b808e1b44427882f0bbe3fd4a1c824b108e041c2028f6528191c2656d858915b11a4657a858915ed19d635a86d1109a1ebc1a5837b02ea3eca327c0290c9e194667f85891a1d193e35a83450a861c22317d3290c57047c3d345438da2213c2ef943912b2211a252d54d1f850dae0fd8372841b04fc097895283874e741a295f08047008c047830880c75684abc40238046150c1b584a500c600a435a86cf10b21f3c42a871903861cac6558c1914262d7a0e1c02916b6083460a4063838609a4031803b06d6008c2a180290d6a1b3c42c87cf109a4c4442787bb1f86106c317863d140618aa317c0290d6a1b3c426931106ea3cac8498f2e8c57380c8498dfe8a87008c25280290d6a1b3c426931100c6150c37b87990b2a4e2c5004543804654b4252c063270e070a1b5c0231332070c01182672b5e086eb0f8e4a838700a435a80230d9e213c9ce80630386341a011c36b00521ad401186cf10aa1c642a184a5162e097c10d862a894b008c0148543162a48d4470436b894a050c7c44023894a3e24031827124b61a7c31c954500464ca41b5933c804717941af802311a518ae07f8c968c0b0a34b3c4543894a099c7c444a59f12018c014930d109e207425284b39f86106c8fa854486af0d5ca9a44a5a70e018a23cc31d002510f6a0791f486ab09c4476863d06aa0f0a200c16723c10f0e09e893a867b587cad74063811e018c184cabd2d5d083e3219169094a19c20e2ccd10b1a33320dec58d1a49060e5668ca080c7018c047c6cb06dd018e0478063085626e414e850a80c7023c3588029041e018c03888510d9e213c40e91f5083647a4025882f1fea215440a833d0612113c42b871b0a5a059c08f81bd0306162c58241bdac0e2aa2038cbb90b223872031c029011e083c1a6806302ce0f0c2c88b2702ce05340fd8071234207140de844513ce442453591988787581c55a4391872216442c58b2287232ac42c48aac869f2df42c58d0e869b07e42c8858b1d4107e63a18bea83eb344c5f790ff1669060e0a68071030607d40fc8a6680c7)))) (q (q (ReplayFast.packedGroup 6 0x172400b83d50aad174e0f48f76845f2d7457e8b5716c608bc568459781a60f62284d2cf257a118c85b44659c02382212dd23b2125095e305860924d5001e12b800704b503de07b850888b71aec375890b10cd036606c92d108ca4b6422c92d481b322dc06c92d708b64b4a232c46508a64b922b6d07b05c9155e008899e8aab3cc48498f34884f109c37745438c362d8228cd295254a0afc8a44505802e3022213c621084d12ce76b8591183912965f3858b1d6d0a6e2e4831d05361f9a249c4250882121223ac34b08e30aa4326839288df162c789446b807204d2234c5610ace3a8a233c5971d59108ea96872f181250c4a9a4391ad220b8a1b7d67b06af1e842a7434f83ce07a43f5819d10010cb62ec85d501fa19f42688506864f46544b090d6861f1554019849e85d7160c867422d85d608b423b846b08e242ea10ec21d20b10bc684290a9057a4272175c22d05d611b423290d285d742fc23992d8855b47748e89054845b0ab4116846708d2435a116d0d108de4bf2021c043247908768ef846923a501be116806e83eb08740fa422d962208b2157d23d21ae05cc8f042ada5b64b5c23a90bc8443031c110427798e2031cb48421d9f36087212fc4d10ba909163228728845b08b42b28557167508b65a7855f1dd508a635c951c843b193474e420181a60f6a0face971d31070e4a98897243906fe750858b17b506d67e580a72c22174a0ccc749064e163c2c58eae830f178c326952b0a6618520c1c52729d233543ed41558ad2157459a4135826a1644821413596ce162c63b4123824616440aa41239b9e162c5d1408f826e048a03dc5930fa2124a011ca6f036a06b200bc023002e35dc2c48d8a804701ec00b8023026a0c249bf808e80f7008c1d7807b002e2a7203dc029002e01ec9948fc3023e106c0c3407b826a005c0118029030601ec427881d23ea106c29681370611060e0e18308826b005c031407b8da21acc1008cb8802f066410e807b002e008c45481350305066600b8d07068a00a435a87a7023e087403d80231152060e994808e80f709dc011816b002e06fc03d8d0700523f6435a86d110b21f3c42787bb03061ad401486d1109e1eec42687af068a1e9c7ec804720ba22bc125891f189a5074966939b06f6211417882af0f1617743838fcc80f7005c72580171c4a08a40cc80171c4a06fc011891b00f607d2114c017037e317c01488af1a0d06fe00b88a9004608740df937f011e008a0dfc1bf0046070c10ec0171df906662c68e448263024404682ea802f005c011891b002e0664098821c8333005c0cc86f70d6a00a4368884d2622213c9ce93290f32047c2ca9377271658ba10ec6b500521b444269311109e4e74994811f26ee2c5caec962e83eb16442c48bba837f4dfc0114199802e008c48d86b500521b44427939d0262005c28d88db170104c6011937f002d04b6507855d069901ee1098135079a079403d81de818b3fd4b128fed05f20ab203dc48d2c81005e01183af018a01ec00b8023025a023c0c8412d825a263cabe8b80825b158c2ae8d10818b00a435a86d1109e4e749bb811f068a14a4287804880f7005c011807b018a023c0968130832306fc5604131952e1644526412d802e008c03d888704510316681807b802e17ac35a80c500521b4442c87cf109e1eec9ce802302d63f649bb8247023e04b42d9808f02622c5c03d85910b1615b46e7407b84be01ec5f481558b122e9a098c5290d4a496a096c357002e00a4011816b0bd606cc03d925e825337342c68dde80f73f6435a86d1109e4e749bb8047068a21343d787bb15125074122837b021208b412c81550251005e0628029004604c40cc812d00f615140148023018a04c40cc812d00f61ad4368884f103a21340b5801704360d2c0c841bf8b2229d203dc6b50da2215438c8137065a070c296807b08361574a1c8eef1912575c3228ef0825b00a40b581f50d6a04b20ccc1bf033204c410e825f1501087635a80290da221349888eef1e0e57ec7994199837e06640118545038704dc1968122837f008c09886b500521b44427939d0bbe378c10e841b0a5a04dc58b825f2c5d066601481990a81053e0a7837a83232dd42c58cce8263008c09881c3061e151435a80290da2213c40e816b2872005c20d852d032258e42ae81be861f151435a80290da2213c40e8de313ae106c29681912c7258dc546421da6ee22f480741c382621ad401486d1109e1f84a9d8b810bbe070a0fac1f5002e2e020fad48f0b223aec2ac8ea482631ad4098419993ae340a098c02314ae04b601486d1109e207454a9566818b09dc0148023018a066410e812d0d6a1b44427885513de20540988071068a1574187859103ea389c28794ca861f00945e1412d88564d2cb3b85270256142c28e812d127d087610e8277875e008a114c6392a8a14144528898843b031401481990d6a1b44427939d03ea1a9428e851f24b6091c49f950b127107d69ce852903ea047c2c8937716ed07d6294811f26ee337a0ccc199018a008c09d852d0d6a106c01481f4833303140cc421b8bbe08742f84191a66606449a1419980521ad40cc811f0a5a106c0fad43910a1066635a86d1109e4e749bb8b770b16338a062d55700460314047c08f02871b8c24c40c580460ebc01480232aae04dc1968123018a) (ReplayFast.packedGroup 6 0x213c41788550e3254b4107872e875f109c07180290daa21643e788550e32009c070c42b0a4e1a9407086030dc204d458b83af032919f675680251cd9009e00380490c5e1ac407180268cab305450f951d17e5193e7738a3881c717fc003842724b6066434f80e28c6f3acc9cb8ea68c5f036c259457b8aba15ea2e9cb39158a2a64590457b9c6a48cc70e45578aae15842ae8b1e8aaf273459e45558c020f4c106c6a5041a14aa285c8ef0ede0062282c4310852070a207c40f0ab2158c73d440f881e3a3a279c09b266e2924195409b84320f2404d44ed8df61762268cefd20265562013c027162d1336a5e801289674ca437f851b00421c4c0a24427873e0122207c55d1dd90f0e1f986e683c71cac2b489d28093078c00b840f0d96012403184270785103e024840f00c510be65b858d19790126014842f0092005c3b182a30d6a1b4442787bb259a497a024c42f03c6005c1e48029000e1ad468183450da253644278efd24be047c9ce87bb094a2ae40cd95dd272a0122252d5f32af510be207863d002e47f434f87fe881f078c00b89950032134421786dd04321bec1e4840f03520cb4429850688f331cc2b48ad288eb0cbc18e4471954a3b42207c1e3081e0f2400b446f81c20834a634465a2ba33f2217c21913261a7ca5e8603002625f441f8fca884f4f644f8440f8c724cf434f925a81eb03d417643cb99fa13a468643c3865e18f48fe94bd0b9211e20f1c0171222001c0f181a900520f0c0c88309037e1ad41a2862e8787064418485910b121ad41a2862f078506fe0df855d141d0f0e5e6855d17d5078e58b81a9000e1ac401393290612078c0c84027941e009c43e95bf037d009e2c88589004e190c5fd43b7908227ea1d8c73f1cee158458d43afa042591c984439d8d8e1aac2a8838900250e2e2b68789018e0ae21c0cc831c5603fc7684355881e09da18ac02d005e17a217ec63905950a9e05490170bb109de11b8fc684e30d2c25c4269883e031212ac22b0ba108ce90991af02e6421207bc483090a133407b422f8b123c22115d64510b506a6215850a82c712942c884f2829702941c085d8829322448bc906f02de467209ec72500250446365815513bd040e32495d681e718846ce4007873a040c0798271000e496c34f81491695040e1d583b1000e03cc138801724b61a9c2ed86392a8a573c1ea83af056e040c28286f722c204f40888cb1183a59d476b8097226504461db814b02222e746d281fb137d04460b1834b022211c460b4163987e04445b8414b97621194446413d802e318472a8d5b1cba11d46dd410384e20f0c09e8103011a19f449240f382960eac003838b0dde0eac1d880f31c123cd4658864f1e723b5c3df88170c6e3c5a079c96d07621bbc27681a902c60ec4377800702961bdc2d980f30222305c47a88f916e208cc608411183f60f8c088953f0f9606842ca87b30fde1e6477041a982c61bbc0a585b3075e0ec457e8ad111722bbc45a834b0d7606a40d98b5d045e4a9c15486550ca61ef43dd82fd0f661f2418c837b0ba60f8a0d4c3af07621bbc1db41638296001c1d5838b07560ec43778e4f18c2356c6dd834b1cba39542ef847082970eac1d88017000e0ebc115814b1e5206a415188d92ce9052e11583ab0762005c00383af02c63c8c6f98d9714e63c745a78a770d760d2c1198c9d11b20a8c96682fd23ae1ef43df87c30f76195432987b3102e21b43e4916b06f63fb49c583e3029615dc542423386961aec95382a90f7a1efc3e182fd23ae1ecc40b886d06320c54329916b06f63fb49c5814b0aee58020b1c3ab0762005c0b1422b87560ec400b95a51c9106a67048b631b5a08143dc92cc82c716342c38eb6821304244094015a90e1cf2003c3af07620eac0038271002e005479b8b611cb236a479d86bb1c0a18d4a20905b10ca21b40fd87bb0f9e306c95383cd119a32b200ac3ab002e001c1d883d5002a172431a8233259d052613883cb0c7a0d54b3b8805270610bc3528699141a09dc2b64015800e099c1d583b1002e12cc1d583d50762005c2e48635075e0054849886d0f9e052431192ce802b005c6ad8e190d76188c00a4149963a28745eb40158e5213a4714400787560ec400b8635000e3cdc6d48f3b1c0a178c9e886b7288221942f9857b1e25001e1d583b1002e0f5431a85c9000e109c96740078756005c1d8863507aa17241d78557029209a492c82bb06be08ac0b180170c6a155479686b71bf62d5c6cf800710ca178c9e8905b0ee21eec2f981fb03ee507400a857b021a06a2115c3b10756393c0b1c61b259d052600b844f06be0524237896d183505260a484271c122a7c79a8cb1153639746d685dd063657bc35f82fd07c20a9c3e4881d0f7617cc7b889c7283a101412884af021a1f4a0a4c77702c61adc32490930bba186c8d6886510ce21a4394881d103e1c644e386170c2a575c02584af0456052412a87790fad058e2aa816319451dde7278d5b18c236ec32490930c3646b41a5886510d21eec38c95830779058e0b1886c8a0b0eac1d885048ee71dcc0bf8175209d1dce8388177233d1d260b991cc8aaf0ec41d585568e87137c2d8471b86620a82385cec91e111bbe1d580168cfb520494a46519f8601ba029c0530101193e00b8cb1002e3ce470492a71b590c06180844a8aaf)) (q (ReplayFast.packedGroup 6 0xdcc0fe836b1c8d0eb629483ad0a5905de170801682eb05d40bb907886830d049cc44f387aa004a276c24f1f6110de8be88cf086e25dc0bd9044886f233c21b902e89af1dcc51a427d89ae09f2253c5bd166505f69fb844b06ca29f20b8d189094e05f40b8904e89b3031c7d544d18896112406489ca880f101c22444a586b64daa24ac04f1d81122e027931688e319a491b923f0cda4892237c42b041a17f2235c527085204e2219c6a521021c32076c0ed0b8510be05f82e2884f3df406a41bf8c4606fa160c2c1251901260a1804888471aa41ac835b0cf214a42698144880f00844ea425b84b61cc2201c13f134e14aa1edc67909a50ebe30d8d3887172404aeb438198e6093c67e405780ae01d21a0d413138d0c76120856c8617050ca2e40918122023417443038a4200da061c82710ca030a024d567026e4dfc216804885cf4e743dd812680f7100c03d42e1800e03be01480ee85bf1be448b42958faa589213ac6970dcd049e0d6876714dd03be09380ef1a1a35ec6ed86b512c63b42077c58d01de049c50d8df51b321ad44b18f24824f09d409385670766163456c875715e9049e0938295246a09d42c687571ba90a5609392351a0d049e09382951a121d5c6eb42958b1a09d6077829504ea1d5c6e84275824e03bc14a82df04ea1d5c6f842dfab3a3afa14ac0ef024e4a0c693427590d6215438c884f105e1abc93741c58a36587c29340ef824e07c437d821911de03bc19783b3148607142ea8f9f00320c7427a876f061651bc2d882df13ea3f0a0e2c0ef065e049c0f881c51485085679f872303bd071610083db018e141c00c40ef83e2086437d81270bd618fc99186a10a4e03bc4be412783e21be41d981c5122e0b9c09387e6838b08540e282750d6a288414a88af12c6314a13ac275198d071610a830305c221ac426884f103a1abc0e2956f068a086c62643038d5e10bcab78b9712c630f2170d31710d6213c3dd87571a0e4a9ca8a421583e20ecc19d86f90432290c9998215122e0c0c41f80810fcd08560f888ef042a13ca167d2bb0c2649ca15ac5dd13010a564578caa84eb22bc62041f1800e07c212fd3ed139e206a107c6b504ea01f20f8c029021200a40f8807d048e083c427881d23d2341a107c86b1a1907d61ee801683e31644014810917121abc03e8247005221ac98f884f0bbe20749ce8d07173217dca3e841b0f0101f603e80270a8904b601d83d081c30384506407d800e01f2062c349018901f60c8807d009e0426091810911521ac4a1c410988360d1c358862b0a5901f603e801681e7013c079407d80fa0662061d3990a663e4203ec39f00fa009c06185450c4e2c5a065c0070321030e00380270d620644368884f109a20742a2830911520d1410d407d80520cec03e863b078e1f7440383b3009a0b3a03ec0cb0676030c09a807d0071032e19d8685202e032c9e5846a80d7007c035407980f224d207fd3590929038e032870680d700b403540cb8766032c00380272a6a54ec09a956f1701032e19d80cb01c64cb434240e38df21e6419d9529025a4b22065c33b2a521be4003802707fa1b9434384f9019610cc2d840cb8df21752061d017015213b2059c4cb02110126109838a804f012421580b30aaa009a024c0b3004e109c36589f10dfa032c06186cb0092109c01380b313e217240718b110ca20ad428d86c7085228fcb3e8013063a0b847e240e3816600a426840c38d96109c01380b313e21bf4014937f0d621b4442a88150e32032c0618e2f0c9e129407f80e2819718f405c94bd0279030e36580b30052009c9bf86b10da2215440a89f11dfa038c91a9558816706a4024802704be07c42138029018618f41e7813108de106c06586b10da2213c42a884d105e1f8c40a871926220a54059855703ea083c33e41f59dea3a64b2e8ed0816700a400386b10da2215440a884d26220a54013863d079e04c42378431009210a444b81f511ee0a24ad382a327c2341c5139411016507d601486b1004e0f3c31e81f528620c4c17282a30e4d07d6368884d0ff6215438c81f4852b1ac414a963306821624741951d1dbd0d0677989471e19032e21484310a361b1cb3e8713075d030e013825f03e2109c2d981b30052030c35886d1109e2154426882f102a1c6498880cb01c60d0435886d1109a1fec42a8719102a213c41781f51916191433884bd041e178c8128615080e01ee2bb807a868311c4107838083eb58ec31b81bf8c922632071d635052a16247418edf2a3a3c32065c6b1037e0ec4b2180e303ea575a061c049004e097c0f884270d8e3f0c99486ff085255cc09783af005a030c065948b01020d04a13838d05410ebe214813d038507c6109937f026e4df428f852d086213640da933703e10e2e0da81e4852b3aa476a8ecd2a3a39a2099c1331461097e01386cb0c72122c4f841bf8ad21e0c2ae85d2830f097c2ec40e39c6e15ec70681871c29038602a838a804f066421380e300521ac4368885510b21c643e780e101c6009c0038049075e00a40df86b10da2215438c8815109e20bc14a8591084659244fe802517e9108e1078654852b0a542c8855d17e10ebea29862e804f109c36580e300521b5442a8719075e009c21586032a5a1cbca9c95350846322c322831b0ce216dcb3b8c788c070ebc07180290daa) (q (ReplayFast.packedGroup 6 0xa5c022806b02de001c02083b900f2052401c83a707aa00d4379837f04aa13d40b3813f09a60a1c44784d682df1d74361851b09264ca436d823d110617b201ac00700820ee40358079029200e41d383d51e7a0a4c14b828f006a0f3c17282e312ea1b8436c869b0a52075426b414995ba186c56f4035800e01040358079012a0e9c1dc804500720a5c01a40959a76186c698403580f21724538863f1b72025436c86e3075a04fc2698035047a14947a640958d361b5c29486e718ea1c5c077404180d60a4c14b800700820e9ca8c809509f6340a077c3d509ad02a631d8942812b1a143158486808301ac022803f0072001c6858041012a16445c340958a36001c9bf888307760a242694041800e00fc0358d0b012a13ec0204095852e01ac01c82930d0a0254b3280a90c5613741c1838f2bd102a614b8486812b5154243406b807e001c0358cfb0c46547c69c89f1000e553a035c293051e001c1dc83a7029201ac07780a880d70a3c149803907720e9c0a48297000e341c2e4857d00d60a2c06980c70a0e05bc2d8892a80d73cf40038035270611241ea809500d505be2e48d07051611fc06380d3044e112c03584710c46337456b820519e9052613f80070de2052492d93b90bce4d8426c828a82931bc43ae816f19fa32d456b81f9029a0ddc38e886d029105be378875d0c3e34c456e8cbf1a26157c21c814d046a219c0a4ca71288103be311861b19ed02a669680a38c3e276204ac62319fa30949f78cca80d734ec4ec864d0a1101561d78d2e80831634694403f800e01540358d31007e0e94020403f800e015436580390d620a3c01486d110b21f3c676829707762b8c1c3838d007e001c1f18cec80d70a3c013405580521abc003827f0da2215440a87311a0d00fe0f9820503f608cc8e6803f216901064b981f080730a3c1cf804105c2009c01c4041873e0ed4149828f04fe001c66286bf00d603bc616804100aa3362020c00705260ed41cf806b198a09fc04a828f076a0e7c0de8007052e0a4c1d9806b01de02a402040959a7a290c6948cd9069616dc2cc8d2080eb007c51b405586960de47c78a2c808330b45708f3d07ba01d404a80a302e621ec02a80410b921852051d2211e7a486461682bd242102560a38149012a05cc0b79175064245da04ac147029210fc0b6906d057a41aa03acc2d198a2b8479e823f012a01d414580a304b6052482382bd209501d661686bf04fe007c66c834b06fa1ec441780411a720e5c68340418df20dac020807484b72b8418680a30292096c33584551a71096e8d3817922c9028e063968f02c200747a380a2812b3cf404a968f03ba47b45c3423f985a3cf411f87a1012908fe11f80410dc21be469c83af0c4634bc9d48cfa847f0154ab58145018e3d520dec007076a03bc616806b073e3cf41ee8293052e0a3c1789257254a0c8494a40ef80d60ed4003839f198a1afc79e8293051e09fc17183c705ca1dfc3b186e11a7200e468383fd0bba0ebc32180a50c2e209c40e8795203101ae1da8007073e3cf4147827f08fe01ac61693830072096c69e406b87660e7c23f80311f920fac1da800715c23cf41ee8293052e0a3c035823305e219440de406b873e11fc018823f076a001c14780ef00d6496c69c8623085633ea077c007076a0e7c66286bf04fe00e407783790e3a21b400395c081df001c0778cc506963362328c65102e60bc212dc77f1a0e0ebc12d8d3880730ed40038d2f007234b49418d30837b46fc19091c480730a5c014839f05c23cf41da83b307ba0a4c14780070cce00e432883eb05c2341403e8a43037900e679e827f000e00e435880271a5a2b7465f877f18560bc40b9817f0d9e21343d78654807334e4697895b0efe573cb168039185919561be834b19a5194683c9213244a0c8490f46378d96013c17083ba8c573d4401a89a88c2b42dc85a80290c691316438808d0989180e76993991dad17de09f870c8bc74de40d645d3829a45ac7bc87b30b2a1f2c4fb45b78d760de4b2c938a8b270d149c4457d8a361b0c1b7cfc30a5210a41b7867e8adb538c15241f983f216da2a6c5671fb107e62c98e0d0afa39cc0fc854d17962444123856d1abe542c3d287151b7e50740d08e6e8adb164c2b6454d8b2638340fc857d1ce60ed44f841f99cf639dc32481f918ce39d42f18dbf068e0aa41c941f98ba607e473d8e770c9215f473985f70a9a01462e480508bef39bc2c38e708ba739dc73d92831cf1164e2c98e7a8b7b09b401345939b7e1adc2be8e73068e164c9d786eb048e219443687bb0f9e008c1de83e117960a8c18982bd18ce18f44a145938c9a39d22becdbf0afa093cad48e748afb39ec35b8dbf0b7a15f473b85d318cd15f61a385dd0c36424c2fc87df10ca21b42e2881d273a1eec42380230be206b45378107080a12bc2be87110b25174e4f289e91cf61adc6df85bd0b8639e41d3863b00fe357c32082ff2882091c432886d0f761f3c0118a03079e2f2a2e1c61d04165044457931721ba4e6c07281eb05f21924a7e45bd8bd638341da839f01b903a62e380e88b6f001c678457b809e55ba2b6c39f1c19159e12380268aab00a44184533996a093c618452b83ae0f42011c7cf0f5a1f0c01145218d621b4213cc27904ca00da20cd4ed093610621b9c2f329410dae37c8c7a83fb) (ReplayFast.packedGroup 6 0x254765411180de05e401486b10da221349888153002e05dc47783b3045e044452f8262822326542ca83b3022256542ab415382ae05e401486b10da2213c40e884d074a08bc10d834f23d20d0c0a986d1109e20748f4804b0836213410d85df105e09e42b08d0f1d4228ac457826884f320748f4804b0836177c41784dd0e12226c59182698b520d242548268845f3b742b08b4282af01bc0bc8029045e559c109924706164df428e851f02ae009c13c805882af01bc0bc8029045e295c10986b10da2213498888550e323c147838f0b0c8a56540ab8670845f08bc131cedb0ac22d02117c6b10da2213c9ce802704ce091c117934b023e0d9c68782338ac21c22117c02713d6098413981dd94fe25220bcc17900520d3435986d1035f213c40e84cd115105e61a6855d02f2162c2c881af120a282452f417982f2239c5e68a5f17f105e62c48a0f0a8a237c52f411187620054088406f833201bc0bc81dd2b36158476c858908d10776abe95671dfa1ac420d834f2aa906160d6925e82f316342c385591d4101be0cc86cb00de193c20781370a5a05e42b1845082f31abc20d834f005255540138267048e340c079d64f24bd01ce0038d0280ab0154039822f26a901ce30d962926a90156119800700aa049408f84f7265203cc039862102f2013c1dd821909de3c6a0bcc0070c6d03ce30e862101e605343644073823e08cc027826302f206140398630830b001c31b804f26521ac4822818509fe14642964185846606143ad898482f308cc0038055024a004408f817b02da05e40ee804f07190776008854303ba0e3699485290a5a57841c641dd80220774296838da0aa0a5c29241dd83e60e34294851b298a24340ee45439a9230421c6c38d212214a4305860d0a3a146c86c89a92189149682a91b508fa18348ea451989465602284c51b0cfd1406378863b29c913e6a10925e8737341c01491e882cb0e6c0b243418e16406440d93110c06162478983411e2d13768f48007049e1c22165c2cb09f60a7c11594488777001c1dd44d9802a497a268c04f0da113361d791e8887f18a421f909288131914aec83450d762194436939d105e211c3e793770c66102408383e303823d9a17ec36d05f911fe03c8fc308fe15f2249d51b09d90e1e313867084b703ec12d41b58d620e1a02cc059036910060b58400822f045c60d447f885628fa23cc61b0ea511de311965c829f1b040a74471a9221a4c3c344518ab207e21e8c20716260e9c4ee85bd073e013c22889d90a42213c9ce846f1b9636bc622831b07a111be2b3942088ab159cb274451874e27c400a89fa8897013c43544498fde07e21f8d38300fe0fc44b4443f8bba1924432886710d2207440f8719138e3e44228867087171afc324838a883318e407743db8a360f6a190c51b004e4ca4293812b06410fbe4e3881b2622424a1e8c6490c4256221d7c24700f9033e12380ce8673001c38442f1ad62552210fc6cb043e2b8a159c39f05c1087e1788ae082a310ac9a5814980b60452096c439007100560968015067104b60968015266504b609686390dee5adc1d7412d8c72001c37b875f0b4e27c40a893b90d06140410f887102920acc1cf812c85671d7c4f881630c721bdc0a886832772140410f88710c821d7c4f885ff202e551415985950052005c1d9918d2592146423c421f8ebe087a0a8c75f13e2169c4ab8150875f5844a308824872f2a843268a8e871f21ac1c1c84f273a0d9c0c841ff9a0e193469e4015802a18e437b81ff0b960a64345421f93e2255a0ffc639289210640ff86390dee173c10f83ef20221a0a1b4c01702c50bf602d814483ff1bdc2e884fb05fa00541b483f303fe0e3a17ec63905fa005437b86d909f20e5c3af84fb0b96312c34186c50cb61fc414e85fd2d7a0ee40b3806b12ca0e0c0fc42fd8c721bdc17e9508872f1bdc34c86d8802b18e437b93b500290e4e35b949c870f1adc35e8ef8802b0054013821302c5005631c801507ee001c199925b0d3e0e1c27d85cf071f27c41e843878c721bdc3cf82fda892425c3904015802a18e437b83eb07e61334465421f8c721bdc27c8148802b0bf431c89f1002a087a1c1c38308ee118495d438395ca42d21bec64d18f90ace159959f220d0dde0038cc286d7341c1a7c02928710c86214893e861b19147dc42f1805221ac427884d105e4c44683952b2a0a15dc56d42ad85ce213a02ad05300a909f685a8749245d09c63f7946d254d098e994816684b7172cb35403d807a09564ed8f850f6d08fe4258a18846b0d145489376846708cc7ae8b56846718742a14115828a0454293421d8d7e1924a4e420d855219141de83930f861a3443693e083fb21940f982e6837b1e949bb41738bbe475c347839282df0d3c49041658282098a0a4d6970dcd03be23789f0812b1ae4322957e80d709f44444041800e341a01cc371029a00e201fc44f09a2589c224836500660594156403982d6113c01c84d12c4e11241b2803302ca087201cc16b02ce475201ac04100d600fc01c8297051e09fc003803502de0ee41d38079029202549af875f06fe059c34d8679028a00c40778445051502560a480950d6e05cc6618ceb19ae07f413841738c36339c4dd85f882df001c0d48054806b01040358045007e0a3c003803500aa10ac1068600806b))))) (q (q (q (ReplayFast.packedGroup 6 0x22ca082c2c50f22408207fc3b501d903e685c933681eb139454140ed94b203ae2c48a2281bb4c1c83940db948a162450540d38b1e163446e40bf8c4e044205bc0b72a6a0cf405b9523144102de30e80072ade340a054c5bb0b6a4e9a01fc167007e4752048c1330e1102360c28d0280bf0f4467d403b806200441b4403788165522018c51b0a524dfc01980110776017c28d85270076007c9bf8031080602040978033002226b401b84290816037441085070a06058410c8394806f146c01d8031080604bc83180370a4e007c9c1884a80bf4dfc02f803300220b7c1dd40819cb6020407581e080bf4dfc00f80110a3651fc34b867f061e004c41f87a12b72153c07f8871260500ce01986db0eb900ce7e1937f2652004436183b5270e007c01686f3020a11fc1784031a65204bc99b402d8076007ca5482ee803f007c008802d006200cc1708162803f00b4008803100660b8400f8ec0806700cc0168fc3085634647e1842b0d6200a4019841b021e1b42019cfc30856151400fc03126523f0c212801f0a1623bc00c812f065e02fc1ed873b050e0a82018c02d003e00441dd402d8062004401d851b076a1b0c3af875d0dc200b412e824105ca0c4caab80632ab23bf435f864d293900b601d801f1f8610942168007076a1d7c3ae932900561b0c28d86e1085600c447b80330226034cb2b402b805a00ac019401f9f86017c212851b0fe60234016801f027608e200fd37f0332023402f937f01520244994937f00be146c3f99357031200b4018803b003e08f437081870e3502a69bf808d005a017c018851b012241442a8823d01d9024603e86c302c502369bf805f00fa1094215841b0022146c99489ff123604ac1ae80910119017e008803100be146c3f980a9046e02da054d37f0152056c09584e5023902a6008803100be109405f405f884a10ac20d802d0056017c0489063002d017e28d805e812301143618397144a2a1c52d82db151d017e13b800706b900c60088fc32ae6004c1ea801b84021fc423a40118a3603d405480db00223f0c02f8425012214a424f8013000e097401883db0036011414d4091812203d40548fc30d8e146c1aa4011873e02a407a83a701221b1c28d8fc306aa1b7436d80e105320044345868309365992070c29d0fcd036e06d87330e9a136c9bf80a901ea0244363851b088209dc36d80ff2d0214a42d6814b201102a61d280f501221b1c28d80a9011b00b404683150ec21aaa054c0e101f23f0c212851b11064ca409780370512146c0708fc30152461422180ed88fa1c6a054c0e11f860244363851b01520e642a8844308fa0cc453c40a981c21524054832905620a7c24340a98a3603841cf80f901220e9c07a9329270e3f0c2128883025e00dc36395b7027a090408f8389243a176c2ca841b085e02a43bd809f0b920c442138495068203b41ba956081f34ca428d867901f1043e427881d1349038699486ff01c23f0c07a86c70a3628cc2a840e181ea0244363851b02be3f0c02e80e12bd903e6003803081c303e4206914a803f007c07040f99f92004a07ac8c70dfe024407a921d0bca00ec31e826d026214fa07ad4530122146c29384292ae6146c009869f073a0e2441640ed9a06497c0d687ab0f4a204498885f11e3e54ac78c403180620512069c5e904ee007e00f831c81233f0c363851b0dfe0d641ad8091006e102c1c2855081230d4c1ad86ff012200ec1d294591139024637f835b06b20d4c35186c701223f0c08784230a0a062a048c091019a146c2d680d281231a8c01d80911f86106c37394a90c7603d42ca8045074e21dc076834081eb104c83240eda78a28a2048c51b01221734069c38523d50246370803b01a6225c04883fb01e9034e37083590d4600ec017810f01f20fd406982210d3a03b2069c51b0a521b8435180f907ea1b1c01d851b03aa0ba4b4880d3027216b40ac41398a36505a07cc359005e043c370803b044604e40ea80f882730d64017810f04461b8401d95a3129603e611380f9018e08ba07ad69b07fd013602680f5010100ce01b95ab028900c61cf815f0d8e04e4015801d0062087c363802b14be148c01988c5094904e609c8007096505d6157817502fd04e6018802b006604e2117c69d05d108b62968527292617da10fc44323660c0c2a841e389b64d020eec11b03c105fe82c817f234905e628480212cf6146c1ab41579042589c11640a38c36028a0a9c2e3271a0a82021c0170df601bc014815302ae009c0bc83ab008609cc14e83f3013a1f9c21d404382f21bec13982a7008602720bcc21911de0f2453d826103b9055e00b8157003251844ca4157800e054c0b3817700de00a403e9511053a055c8aa832714a9055e7b682fc82a70ecc00b4043808645520a1c3830da904460038d1c80df01bc0bb83a500de04442c481790052050c2b08ea702a6106c1a786af1d59054e29695af023e33fc6e693d71d59050e0148b2916421acc3689439109e106c9ce852d2b5e047c10f8133835a1a42037c1110b1205e4037815303c6559c109924702860c2c9be813702661c3411f802704ca01620a9c1110b1205e40148153004e099cabe934b048e047c0ab83670f5a216443586d10d663ab20abc23319fd054e088858900de05e40148ea51d8a15843598b270da2295c4268ec72622) (ReplayFast.packedGroup 6 0x7e42cf8cf281db03b407a86f7049e01f407c8757188903e631d8917066653bc009839f052103b60278c47009e001c67e844b01da213a07ac04f000e091c076884f0a4103b640e939d073647a4a108dc481d710cc235852881c3316caf18c8c81bb093c8ad950a81b7157c2b28ed881a7347c64988af1e0d02d65d385911b9d02b65fc85911d61029e680859116fd0216003894f14bd00feaac80851e2e00fc74380791e16001c691808b1b224d7c1bf869b023e149c9bb841b0f5620444e384ed1e2a201c64b408b810a0e9c78b408783e613849144085810a00a401f8e87010e3c2c35886d1109e4e74013914f2695021e0439523192d021e014808b007e3a1c623801f09d61b44427882f103a213412982bb14ba3ae4788806f1bc6086c20f84a9068e031201fc0871e2e0ee401f4087805200fc1d280071a461b2c6c880871fb2159c785408b8b7a3c2a044c3af299d00fe01f8f17000e022435886d3109e4e74691808b1e16009c12394211bd9022e01f8f1701121ac4369884f103a0b6475c403f81160e9c7718439169202246c8814d007d022e3af955d1e0502260448b490ad215942af8f171e061d7c771408981120ee478b408981123c2c531855d06423b8a044c44f0bd602245a485690abe3c5c1778ee281130e941dc808782ee3c5a042c0071a45017e15f82c32489016e35d9028807b047c048402d83fa416a010c00f07660e941b4400f83320db400a8151053a00f42fd8021001e00b201ec36d02910086010836d02a20a7400a85eb0bf6003c01e918f07760dc4027805f0c46045a01ec36d02a20a7401e946102ad00f61b6801502a200845a389f28043016c1b6815101c204542fd829d1f6a091c1368020805b0db414e8fb5048e18bc1dd91fd004301d4010811f093e058c014838f007a0eec01683c502ea0adc3488b4915a62cbc8f98b5e807b00a4259806f028500b61dd84a30785003e3f385c9005218d46dc40038006003c01680030d5e036c01e80030d5e26f201ec0030d5e1acc06e9499147900b601486d10005003e007803d109e001c0168a4b0b12284201ec03d09b226d201ec007109e1eec8398d1d002a213c3dd90731a0500b64178ff50f7600b4683400f800e003c683884f0f7600b683989b0801f000c0448750800703fc016800f000500b6016803d010a001c47f4085807a000c01680ed010e0214045887903f604940e38765067e43fc1d3890281170ee4076403d81da0ee401e80030116163c451408b807a001c681800303f600f40768087010a04940e38765067e43fc2c783a712fd00f607680850116022401e80a7058a0ee43c79311212622fa053c0a7015a0ee408740ad810a022413740a7874e0ee4440403d8116000c0768087010a02240fd8125007a0b1c0e38765067e43fc05383a7002a260a053c3a71315022e003894c8007000c05a8003005a022c05388f3002a20d2053c003010a03fc46b802d11860224162878f0e2a41cc468408b8006034a016c003005a29842c588fc805b00b42c58591140d00b600180a711d200b440580ac805b03b4379800311ca03d4043808b0b0a00b447140ad8f8202b2069c0d311d1036e0038966816b001c46440ad8006021c04483c111a1029e00180d2801f16444e240038006296407580038006003a041c31b043900f604280890209003e47580da800706cc07f80ad001e02d4043808b011216cc3798003079e029c415947901f20b5408991ff039e072c8c0921b01064a842ec844f02f600f410490990ed612043a384b1253103e607c882902271bcc08940f9810a022c07c88a7079e029ca3c82d3059a451408d830727ea1b141c840f9879e021c042935901f2078488a8217271a443c095872d0c264472095c6f329f1044e16494f8814f022c04280891506029c7b180f91ed5029e5418ce927a6029cb4182b90e0a004a053ca83033a022c0448f7b1fa620cc1828fd680071bcc04580850112000c5418d571ec63f4c9e993fb060a175a001c0ff000e000a041c6f3039648a40c38862803b0294b0d40038de6020c0019229066a174410b801d00c2029416488a6803b1b941d640038106044c27e84fb0006084c1bf8061014a04c2001c4fd0de616cc0d985d51f7a00740e7800309024102001c44f00064d64adb84848007000c05a808b010a454c89282552045007627e8fbd0dca0794053801d266d020e08986f3025613d4041907d0ba904c6043808501124444453887f2016443c88e860b2235020e27a808328f21bcc0438085011207640e6888f22220c1c889412ba8f21bcc0438085011248a42e8821703b2073488888a70e5a21fc88e910f0c264d6488a4113822624dc49e88ff12662514043812b12aa0b6440d8715074e5074497412b810a022400a895d09d20b1418d8623276e19da089c75f022604cca3c812b133a265c09887930f2e1e3440c88430f9a04e44da958d101e0b644d541398de60c6c81081f30bb213843118676826302140448a1713560b1400a89b482271bcc24c81130de64ca47e1852b03b607442ec849b114d044e089812b0262268c2af899c8267021c045890f120e41cc3e0880b122a16144944131825626744d18087010a0c0421c914d03a64822095c0dd023b047c1bf4113810a02244458879110a41cc3df878d142e0b14087c8ab002a)) (q (ReplayFast.packedGroup 6 0x332a001c0510356000c04a804b033a2764324909300b6219443680070f761f3c61280ed07c609b450181b9079e2de2025c34b00a206ac35b8095040e012c04981f9000e0ee461284c900fe0534320837b2cb25102049c2070126012e2ee86b713b2028c3249093235a154c3ef805b10ca019c14085f307de1014086804b0295024ea8c809480a306ac04a818900a2063c0ce86f1040e0ee426480930eba07e2049c5dd068a1adc3f781ed029a1ec438e8f79273a1eec2f9886d0b46542c87f8f950a2a510412582f90c9a024a0c7c18900a20d1435b89d921262194433939d0f6606b41bd811f031e0dfc04a418f86e2025499481f9076a0f540db85ab0a7901460d58c45031227e40c789d90c92266c1e78003012a0144a3c418f812a0ee41da807f099236bc32096132abe105c5368ba0831302541d481ab031227640c780950d6e0e9c1dc83b500fe13246a7864120b6510433181f310ca2e341e782e6831f0fe404a4189835602540c78c310cba199c1e880a30311063e32486670006063c0e983cf00a21b9a0e9c08f07bd063e04a86f313f6025437a86f30dc6266c4e0802d8c921adc01641898bba1924a2085f9031e1f7c432886710d203940c485c5103a207c3c290191f221fd4257902c835707540e989d9035602541e88755068e0ea20eac00703a6276432481ab0d6e025465a9617074633720e9c1ab012a001c1d38cb503a60d1c69f41d3812a0e9c00382bb033a081c2998cb50bba1adc0ea83608357074c0d581d9040d052e257814a83b3177400386b7012a0ed466e950d068a07563d587a50d2a2044287940f09d9074e0d58207000e02541dc84c903a651044328867273a1ecca868d030ebe112466541d383aa001c04a81ab040e074c4ec86f10d6e000c320860b0d060c4c1f087c90f964e743d9950d2d4e332a0eac0070356081c2ee80dd14e206ac10385dd01ba001c35b9441293a097c43282bd0f764b3466541d38c360e2a0d5c6b7012a06744ec86492c2e02540ce89d903561c744369092835702541b880ed03561324458857d03f106ae1dc809481db025400383b519b9000e00186e50dba025407690890c7a2764103800719fa341c677815babb211e443240ed81da000c04a8007199630941d38d07196a1d7c1dc81f904e21322076c007130e000e076815b1c36000c1e886e5012a1b7400182072b1a2764076815b1c2a1b84a548c55068a08346d7415b8dca1b7400182070dc252a4634815b0dca1b740018207012a56344ec831b043a0f420adc6e5012a1b7400182072b1a276437094a918e63a6418d815b0356372a0adc3d10007000c2f5815b18e6023c6b6834506be0e0404a8e990bbe34dc20d82ef03f2562c7a9415b82b6399c326815b012a000c632824f05fe0b72016c02d2125056e00185eb012a0e9c2c683b909920bbc0fc815b18d6358c0e8c24f1259056e04a85eb05de07e4076800306fe4d7c08f869b0a4e106c339824f2a8638546b3834502b503a632480e88007000c0e88e630b0e39820e8c0030b1a1b320e7c14d039d000e001808f874e0252001c6e5012a1b7484489d901da023c6ae8e6d1cce278470583450c8a177caec82ff039e2194436825304964e743e7889f0005073eaec96592cf1023e2f581cf011e283a0e7c1cf0b1200fa0e7c5eb0b1235841a2809505de07e426480ed1c1e056e37085d281db0ed404ac9dd000e073c01481d1040e05dc045884f103a056c1cd8cfd1a0e47d4025808b109e20748fa841b109a4c4442a8719105e3f0c0fc809501da27620adc9dd03a2081c0bb808b109a4c4442a8719109e20bc3dd939d103a073c0148c4704a6074c084815b00620f3c0fc80ed073e276404a8e15024e371204ad1f50c8a573404a829482b727740e8820703a61abc0bb8029115e022c427881d109a31bc8fa85df083616a40ad4109805204220e9c2070052311c123807d040e05dc045884f103a00a474c91f50836177c0038c4707024e744268031272a07e43598fcd1b9507464ee81cf03a217ac014854d07a107460038d07002a27640148464839f073c10389dd03a2022c427939d03a6009c298899a83a7001c4c341d1839e081c4ee8029002e0eac589854d1a05073e4ee8007130e1d5c4cd4127841607cc09341cd8d760b9c51d41cba5ea4bfc2c1920e838f06444d78308834f497c3f78ee482ab4ca40aa40f7a6b203da0c5c18b112506760ce86390de20a649da419d8c721bc43418015290e01e4b29419989f2340a0c5c257059d062635b86490c36177440888151ee20dcc30b412d8a5e04b20c2c9c92a1505fe00a819882c30c6c4188d0682bf0054681408b82be3f0c20d9329023e004402784d10d1e1a344358161011632942f888230f5a001c0088363185d022e027886b02c2022c003962f115e192a0b0c04f10d6514c04581610b1239b20b0c04f0daa21ac2b4858b0b122fa49bf8b2e82bf013c03786d482b731140038dc9040e372c2bd8cca8007000c20441598006170a0a5c0030fa505260018f768287000cb0040e38006038a09ec003277d04ee00184be8273000cae941338006069a098c0030e8104ae0018702822f000c24e410f80064f7a082c003280503fe00193c681f3000c19240f580064f22076c04f0a422134988884f103a001c0768cfd1a0e47d4a95841b1f86) (q (ReplayFast.packedGroup 6 0x177c8fa825308363ad49ca8127083e12a40628694810f021c0598de68197125c25a40b3804a00fc3578049002e022c426931127c1021e012803f0d5e012401c8055079e005c04588550e32213c41787bb273a00a40938e3b1c7a49bc70f4055804a012400b8087019601540598c91007e191424540b3804a01240368e3b01663c1202ac0d3007e021c0128049002e022c427939d019650846f380291062009402480170116213c9ce80cb28420d7c0438c4906360152069c5670049032e04380250092001c6718d07185202ce18d8555007d021e04380071a3d021e012802906be034c2b38049004a005c045884f273a021a056c86b10b21f3c4269311109e1eec537941104164e9c1f0848b03de0be407284cb0955021ea108de880ab012467194211b69012602480550a82012402a8de5000e346c012803f00720f2410c8029055a21aa02ac2b30049012602a8025005200e42de85eb000e00fc1e48049002a086468f8c931e1a02d4435884f0f764f5c3b38ab880ab0094014803f000e457468384551bcd01260128029007e009c12380f300e5009676080071a4200e46f58049079e00946c7803f00aa2cb452b82131e2607347874055804a363c6f5803f007201240188ee1079e001c69083471d82023c3d887b305ce1f2c0f9821907c63902012c3a5007e012402a8003010e202401c80311dc20094784861f04523c3a043c0031d6e0094784881b05b1015601c804900623b8435c80071a4237ac1a38ec1004a3c2478785df010e1e940d6811f15f614b428786a1083640e433d8054810f0094784804900723b0478785df00623b8435c80071a4237ac1a38fcd0a1e2bec0d687ab1022086c403861b1e2501260038d211bd60d1c75b858d1d82009478480390366325412780ad000600fc0248b2d06c21e9498887af0e2a02ac0438d8e81571aec9c5808f283a1bac059837a810f02b47608003000e34840128f09192a093c6f580ab0836060c789839f010d02ae0038d21004a02ac78440ad9d6e00947848421000e3484055cc95049e37ac1a38d371e1d009678780ab0c7a00e452d802501de3c4a012c0ab00723adc52d803114be00fc7708003004a57540df40ab992a02ac7898deb007e3c3c0038d21068e0832055c0151d81021e6908e4106361c7a01cc08702c60ee401c405b8f4a4e7498887c900b64e2a01cc039156216445914087800e021c053c1f10116013c427807d048e17040c8408990b21f3c42787bb07c60f8445d83bc810f001c0c880d70d62021c5fc8027002a091c5fe80290da2213c42a939d0fc60d9c08f9329269614b45f580030836157423b8bdc810f2414043807d04ca164401c8b23141203aa043c0d7002a029c03e8247010e022c4278859273a1f3c1b380ed0b2204d40558e1e810f00a42a68abc8073001c0b580390006021c044807d048e05440568bf91a3652dc045408981960424043c163029e045404480a7000e053c6718125010e316c01c800301ae058c0b5824f082238fc27d9519289258445db414f829e02240fd85f9007d053e04481fb02c6053c0b441799b1206746c641698072000c06b803f000e347c1d384fb19762d34a24414f8112058caaf83a7157a02260438163007e035c0038b7f16d602245fe8015074e54645fc8b9303a22faa044c03f0d6e029c5dd86492c2d021e01c800301ae058c01f80a7100e052c0448bfd17f22eec30d86b70c92416c04387de8113001c05380d70072000c403803f0112338c68f81fb0bf1052e379863d04da4ed208ac0390006029c03c8e3a8113029c0ca955f074e2af201cc03902c6045406581250d6215a4044411580722ffc2b4814b17d62ffc312811506e210e406b85b30d621b4c42a8815109e4e7440e800716fe053c5fc85dd23ce0ad42a382fb04620a143fb877c829f035c00a8bfd004a2fea08ac00716fe0454056414b80722ffc35880070ad21b4c427939d16fe113c0b593290966047c9bb8b928073035c3af814b014e113c0b580d717d6157c0be843900722fe40ce8bfd0c464ba201cc14b17d6157c21c861f00720f5a0a5c14b01ae053c0b49329089e06dc0bc4169829e035c0a5844f000e05ac0b4840702f30e9caaf8d7d0abe10e497486230c3e363400a8d8882d31b0c1d38178829f029c0ca414b874e001c0a58d0f0abe05ac06b8cbb029a059c0a780151a36187c8f0414f800e347c003814b1a1e32ec0a6855f0c4610020a5c75f01ad04ce07280fe81db164475a40b59bd200546f240a7814e0ed40b1803f01da013c03e82472c9e02d2086cc910af63c12053c007014d035e06b816881db0ed40b180ad000e04340768002822b15345c9410da69610ac013866507660452076c30901da18b405680070a9a0642056c1f1015903b61da810d01da3c4c0f88f0681db03b4099810d03e23624014820e82671be408680ed076a2ffc7848133078e18ec19b83b3165a37ac09285e3054653d2099c133076a32541278d8f068a3c3c69b841b0306000c2108eb682670ed4604410d82fe2c5a076c007076a347c69081f11a36001c00a8b8081473b6c0ce8ede812b001c673409381ca07ac07f408f8d72212202dca0507c501463d887c910ca4d6c8b5814f07c24e2ca2082fb01ca16840a4404b8a7604ca001c48f00060144003808f1969000e0018051000e) (ReplayFast.packedGroup 6 0x1c6491a83cb11a900e601980290a9a000c00780170052091c024811f0072018a024c367273e1eb42b4885910d62bc201cc3c9043229ec37d96a327860b5c2a54005800a001c0078029048e34746d586d1109e4e74a1080391a9500fe2c48024807300140038d1d00521534019400f804e00ca002c0330b7a005c01980150d9627c41d983b7000e00b44888247044a015c00a86cb1a06473c1f38b511d86327c0928097001e0012019c017076600cc1708003007215a40aa8aeb023e00a4a6d403985c20094325803307660b849c8803923b2047c012884d0ff64ca42c48ea512f62c9a01cc2e1153900ce1d582e104d500b62c38025807200940169556804b020c01286f3005a00e402a8b050092354c01980030ba2021471693f7007d02163af8024810700943af8039005a015458280491aa600cc0018e2d06ca00fe0b395f880730ed40124033804a0e9c012803f007200cc012803f076a00b46a980831c76546471f8c5b000e57dc671408380f2009201fc02500f200fc01680250072020c04283b501462c1419a8f8d2c9613842ca84c11c7d028e0b58025010a0ed40168e2d010600fc1d38d5302ce053405184fb015653fc16540ab815608aa051c02d1c7e192430d85c923c9021601283b5009200fc0168e2d1c72354c02a8b05107a36d2041c02d004a0ed471d402d800e0154012802d0106346c0ce8d1f010a000c0518d0f0e12157c0248cbb0c4604b2051c0250ebe00b46814085805a020c0428d1a8107001c0168083009232ea041c007005a020c68f803f1a02056c68340838106028c003802d004a1d7c68786f1007e174c1a58cce81571d0c86a40a3805a01ca041c02d00aa0ce2016c02d00ab0ee4012402d805a02cc02a8083040a093c45680b5004a0e9c6a140558166020c102803f004a01541a2859307c6524408f87c726524c4484980a280ab02cc0248083040a00b401f802500aa05e4324807901a2021e3118002810700b401f8025010e012404180551b0e05e403c86f3000602ac32486231072034498881f32d424e62041c087005a00fc01280830de6016c08e93768107009477d819d01063bfa055c02502f2188c0814087815600b41278087004a4e4c34d85dd0a52149c08f841b0bea0d9a043c03f005a00943798087009217ac016803f1b1a128407440ab805a02cc01f824f06be009401c81b324be06641a387a526221ebc38a83a70156361a02ac0491b1100b602a8039006200b205ac3450f5100b601283a7005a02d45208ed9007e02cc6c38345029a45ac7bc87b10e3a1ecc0b385a3273a21b43e5937728820f841f1811f027607cc0bd852d086e1cec8ee40b5807e02cc0249593040a166ca9f95a080ab00b401f83dd004a323407080550e9654fc1d38c3680ab00b41ee80e12652047ca568c48805b00fc0168049186e0d1401286f301661d742e98c84805b015402480b5004a201c379875d005a0094379803f0166363405c8ede805b00e41e780c3007e00b401c40c3804a1bcc01f80b31a86377405cc3450ba502d605a802500720f3c1ee80b9211213cca0285008173000c01f80b9018636346b88d8b1afa18a427486b90489030e01286f3007e02cc1a280c30ba63b7a061c43f007d02e61778024816b009401f80b31e0a362405a863b1e0e073c3af8eda816b009401c83cf07ba51e408984f280ab009401c80550de602d405c869f100902d602a80b3009200fc61b8345186e009437980790ba615f464240558166012401f8055186e32341a285932922047c9948c8480ab02cc2f58049004a067401f8039016a0d14018807902ce000c28180552922564a02ac0390062036c02a8ed9031a217a05ac04900c502ce01f80b3158e2d0c05a824f2b521a4205acb4301662b1c012804916822ba40ce9619168902ce15d8b23158e00e41e7802501661bc431d8275272502ce01c8031166200fc012858d167e02cc0a58b4081672d0c5a286450bbe172430d847901864c0202ac0251dfe32341f88efa80930e9c012c03f0092009402a8016810f016ca864055804a02cc02a857b019d015602a8039010e00541e98418810f02cc04380b50552009402780072822346a05ac0550cce02d2059c0550cce031405980b5816a497a059c0c5007202cc1e780250116213c3dd939d009e01240679421048e009c0938e3a819f0314003805502be346a062c007010e0094045884f103a013c02a91f5083603140678d012c6e000c0c18d02819f021c012808b109e207402791f50836177c42686af0b51031604380250116213c40e804f23ea106c02a8dcf2c6e000c0c1925e8167012462d8025009e082c04588590f9e0f840728913109a4c449d381eb00aa199c24582f5010e194c07f40878166021c012810d008102ce02a803914a21062043c0871e0a02cc01280550116213c40e804f018a082c75981f305b24ccc00140c5816600e401880250116213c40e80c5004a00e43578eaf24be29040ac82d90e8a340c0678002818b022c42693110b1a0a9475040b3809238f2043c5bd0049015601280550b7a021c05980071a3502ce012803f0d5e012404380170116215438c884f105e00a405980071a3e49bc68040b38082021e01c8055079e0aec0128049002e022c427882f0f764e7440e884d005200fc35780871c7e294c7868f07188e)))) (q (q (ReplayFast.packedGroup 6 0x135c56740d9a76a0a3c0c540d381a6021c036c015007e01b206bd2dd095a4532069c013000901de22780768113113c0444085889e0212001c4590005034622b8002819f117400140cd88c2000a062c4630005030e23680028183117c00140bf88a6000a05dc473000502e62af8002813710e4001407b8032026a028c7c900a20f8a02fc07b00be44d415e913e80bf017c16040b7a59214e48e640b38906036400140b182ae000a056c347068a009a03dd24522520afc92740398072340a038c071049e01ea002c0050e1502ae0028b2c8153001478040a7800a07fa051c0052c3902860028162813f0014b544097800a34d2047c0051d81022e0028a24811300142b54085800a15c2041c0050add01f60028d1680f700146404071800a342a037c0051d5501b60028ed280b3001466c4055800a3312027c005195901360028cb08087001479d403b800a3b5a018c0051c1100be0028dd8805300146284027800a353200fc0051a79005e0028c2c8027187c00140099d9e001600480170026022c427939d000a001c0c8846f0245006e90392cb0b064b02002c01b0d9600144f88012800b009400985bd00360014045884f273a013c0018589003e11bc6ea827b1bb5007e00480071a3a337c61381611a19006e00d8013804a002400b808b109a4c4442787bb0026001c2c48dd31a0a0154765401b804e10aca298a5f005e033422684d480130e7c00290630012297c37d801b0026007c99486ff0a8a0074195401f8012006c0214009a0c60014003801f004e10ac014826104e6514c437806f0d9e213c004939d001d007e00985408037004c1cf80050b7a007c43783b30036006427f86d3109a4c443d78a47006200ec15295328077004c17b40318026069c6c9401b802616f42a24013807e0acc0098627003607c40d7808a803705dc00986270116213c40e801b0d520d0c1a98031087a341a018c08b109e4e74653401b8062004c313808b009a001c2d9884f105e207400d83cf03661b2c01d806f00b247d4322830d1916589425e807a809b2134988884f105e006c365803b0026189c03780710c8a013464540318062006c1e7800700b100c6045884f103a004c31391e9048e02ec68680130c4e022c427881d23ea106c6ed808b109e4e744e1401380da006c041803100fa004c0148e2b1c3a21ac42693111c4a00942cf93388027004c16f407d80da0acc713406d80fa01b46ed407d8eae01b40038d0c80db0f74014886b109a4c44427881d0d96006c01d806d00e2177c8fa91e90836091c03e816524be1abc2d48d0280e33a9c1528ebc80db0f7400b802910d621643e7884d26221b2c00d803b057601b450a8ea7274e0f8c1f0848b0b461684072807080db00a4435884d2622213c3dd881d003647d48f4841b048e01f40b2806d0306009413d800280db375c02a8d1c80b3022c42787bb273a013c6ea8d071c4a049c768404dac4a15dc012401b8566006ca91804c80ab29bc9d385790049013602a801b009a02da00dc01b007e315a00dc055003601340bb808b10b21f3c42a8719009e01540368caf00b20c7c1f280e70ced016602a81770116213c3dd88590f9e01b46298347011e006c041939d035a0164027881d010a311c129824b124e32bc04488550e3204f404b838709c6320a04bc055195e191c655408f87c6079c1df4089862e0f82042c11f0bc21e542f8405982420164569406d80aa05dc027808b109a4c4442787bb273a006c041806d189e313435793e080db082c09393a703e61b8cb50401b82ee022c4269311109e4e740278055000e01b45c586af24be02a49f08d031232006c0cc406d993602a4657405581060154042802480ab05dc027806d016e171c02a408582ee1624641837d091501b642794ea80ab001c02c87092c5e021402a806d2c3e060a036c6af000610841b540558cce309c4a08ccd29d618743a28375041601b486e931704a209240fb820309f6132c326865900060224087841d06a204aa026c083000e58bc02680551a39021601f8cde80ab1abc045884d26224f84683404d817e01644b68d1d0e120214357804d183e5724659404d8d5e34740268c212b923322026c0bf10d621343d78d1d069601340478c23038a0152042ccdb19da30bc663831b0cea06c2041c007014d01c617a80fe80b34dfc109956700b2491a036c20b25124372026c37103e9006e12580ac80270f2436e86db00e20cbc172801304220e847f583fc802701c436e83c9065e0bb4050801900da013400d86db0dba0fac009957329de03da00dc3c9065e1b6c1fe839f003501b603886dd07920cbc172938d05da028436d82bb07ba323c527806705e601b40b783fd0c22400405880f480db0f741f5894b00261faca0582c90e02111c036407187660a7439b86db0dba0aec1e483dd07d615cc1f4828f042a05bc04f82d1191e03049f990010c22131469980710cce53bc07c84c3198101c606083dd1e9e01b625b80f48033086437d80310baa518400c4063849e124a02bc03f1c39015603882bb00da33841e6814107590126378863b264a1a5c9c940399212497a019c6c10cbd00861278410801f047c0464005801e00cc00286cb007200849944039801e0014003824700de071a002c0330b7a005c1d98003000e00a400280391a0e1c242b486d510aa) (ReplayFast.packedGroup 6 0x42b2048d0af256a0334961408fa162033c95b408b89b6021e00888c0800b0674002402b83c6001200bc0170055021628080048103005caef407f802e06ea030c01700c101e603c800480fb24ac002407b80fe001203bc017088901c600b8af280df005ca60406da4520012031c0172ca9017e813800480b74d4c0024059a8f2001202bc6d900090156379800480a31b14002404f8d860012026c6f10009012600b8e4a808b005c02b4043802e388201fc01707a900f600b8e4c8077005c1ec4037802e394a018c01718b900be1bf800480530ee40024027802e089a010c0770f8a021200fc0112c4e105200ec3a70009005e1da80048013002400b90ad01864ada00bc0bf01a242c2004d2b3215603349584005800e02a4008801d068e00140048020800b023c03680048013005c35c800927c221943dd83bf004a167c2bf952e800b001400bc03b00490016012801d003e005c1a38005002200242ef858900de1ae428892e6804300fc037401f802200a4012401d807e00ba00cc6b901721bb200bc007015100561a286bb0971004600c801700220eec00a808e80334dfc0508017a652005c361801100320ee428480371f8500661dc86c30022146c284875f08861e842d6854e802f0ee403c86c30022146c1b74011874e004400b813f0141005e008801708624d3a008c51b0a52004409780a08023004400b8019003e001c0a2808f1f8610a400e80210385007636d86df266e0074a288081093e1a02010c09f0115007e9bf80a08033514c00bc007074e4ca47e180110836001408f8017007e01c200bc0092a86005c02c8097003e029c0b94015802a26541da8007004216541cf80a10032290c41f807b0336009c00f8055136e0162013c03d12121e9401892f1004d00f605683628053167c2c4806e8043008401486e50dba1bec14c83f703520cb2014c3b50052264c05040298d3e312a010c3b5065e0cec189800700320014043803d08363f0c0da8021003e347403e80430c9221a405c86e880430cbc19d8313000e0ed400c802100861eaca8381ad0051010e408871927da57440514021809a0084021403d800a406440e883b007a539c02695d1009d00f600f95d11a3900661da80a1073e0ecc08f82190792077c00c96a32d1e0ed4055848d086d00ee2c4803a8067436c1759068802b0ed4050400f801e0054047400f802a106c02d80330de2409c0078051008a0124152803510ca4e7400383b9007a14a2024d3930d2e1bc400383b91a06012459285911566544c48b8ac880930d148b588f10f610116007803300b6005420d8045000e340ca898c9f009254d2022c051001e00cc9c98697076a1bc4813805b0836017c00383b919da2c340c08bc7122e14a40228c6280bf014401986f1204e1d7402d8007077214a408f805f26ee02444d08cda80bf1e943d7858d16e5014600780330de21d7402d8015265e106c4c486f10eba0ed402b93930d2e014400383b91a062cccaaf951317da245c64340518de21d741da805706e20f54aa092b70c12183422d834b0251003e01983b50de2409c3ae805b002a003a01ac55b0b3611c2007c19d000e0ee4523895f001e015c7728afb0b25003e02f8345006a390c532955f00a24e74007852880bf394478f89a11bf900d60a683450b5d00ce00a8503002a016c019932f09020ed41b883ed07b200d41dc933b02ce577c03584d71671016e01983a700b60054278405b874e0ed400a83b900b61bc43ae819d00be35546d08d8115d608142b6405f802a106c02d86f1204e4e4c34b8abb000e245c294811f0b1a32dc0318c3280b71bc4813819d0836364c9c98d730d2e001c6818591172a245c2948c39008b047c03140338c3600ca01ac3b926521b0c28440338066005401a842b074e556a01ac667002a140a019c667002a140c00a932f0856186c33383b506e20fb41ec80330cce0fb47ee8371076a0f641a295330c92116c13f818a8067199c7ee8035031500562708015090213ec216842b00be021c1da803300b6186c04a800726be1ab40228d051a621924286803506260c6c1508c2b04ba16442698b8280b713ec088403389f6021c1bf811f076a1bcc3ae805b006639340ae8f3280670dfc08f81bd0de61d749889093006502e62cf802480671ebc1a28ef107722d6405c86070065016e30d837f023e0ed402d80570bba030202dc37f023e1bcc9bb805b1dee177408f80c1a6ee1e9405cc2430049017e00a842b00be0e9c27d8087807e4d5202fc4fb153a186c01f8d78802b034c1dc932f01a60dfc498875f26be1b147d08769023e1a5c3799027076a001c2d9805f002a2744aa581b3105658b404380b900261c241a28b59166a2c1c9bb939d00a102e60098aea810f005404380c10172004c04d80d71ae903060098d80810f021c02b80131a2605747784087817205348ea80c520a9017e06983b50ebe001c1bf935f0d8a3e8408f93610de64cbc043805f03e6172c3a780250b2e036c06080d91615036e0358ef681b3030402b8ceb1ab2144405c859f0ff903060608377295a352a060d53f00b6167c9bb8d1480bf1bcc0c38013010e1d7c7d089310a0e3f54b1580d900be030430480c521b1036626b8b5480bf2014b1680870ebe3e8449886f3265e061c28380c701fa3f54b1580d90bf60a84145823b00be)) (q (ReplayFast.packedGroup 6 0x11492f8d7f1dda340c4b58ee52c0600041c9944120b64ebc034886d00460032009c0110016001c001806d1afe340c00b80051dca177400980dd010a321a00bc0110006001c6818ee91dda35fc022909300520184599400b8022000c00b800b00da02f2005c00b00ba00aa00bc003007e002c00880570d3614a42938fa10036003c240827d2592473485a922f0112037c0f48803004240344a84003807e002c0088003006200d47d08016806b002c02b869b0a4e11ec00780348063000c01f800b0022015c34d85270a52007c0078030806b02dc95d4031a5763e8405b402b80be149a004c9310011005600580112d7a25c40154003802a000c00cc00b0ba2022c01780b300a200ca001c015007e004404a801900ba007c03580032bce009e0cb805280330044296807f0b56021c035401580da01cc036925f007e0d7cb288015004a009c01881a10346069404c859f00324b1c91692c510ca4e740cc808d008e05ec15584ba8063480c9028a6f0b3e14d429b87bd26da3662013c06d0016066c01c811f002f017c2944015802216aa005c011003a005c00580310049002e00e8017001600a400a80270022015401f85ab0b7d00c601f8055009a16ac04c858900b23afc75180430fca4b2c33792c4802f002c00a8029004e004400e816700aa013499d83ed08f61cec007803b02ea01ac965922f094e4b2200ac0550a5a009400a813f020100560038029013a002c00a8489052e149c28e80550dc614b400b829d045a0a8c08f8d030bc6497a00ac52d0dc600a4293851d000e015400b809d002a01341f68081099e035407881dc802b015400e800b009a1214059829707da3f74047400b80aa013400f8503001600a414b801d009a02cc02980c701921984047400b80220154026809080030004326804080030004005860b002a143cac5841b2032208c3d688da802b17741a286b71fee40e43d2841b2b8d002e00083450cb2002c9ad8235002a1ec43d9939d0f96542c1f081c10019002e000800b002617741a286b70022011404d8619104e00d4423400b800217741a2800b0d6e0de43d887b5108e20542878619086a00c402280358a220092018c05b0b2a16da005c0010bba0d1435b83790f624e74423850f06be149c294800f00ba047c036808c80031934000804900021924326800a800319343248031000a00a40009377006e047c5ad8035005e0282000c3450f4a0cfc3d7800126b500de00280111de5000635b86590cae0004033860f050200dcb3c87cb10ce0f8c1f0938b063207ac1a285b9007a4ddc3d286950a7615d40a1403d82da07040a44037868a1ec438e87b3273a211c43687cb2a164ddc083938b07c60f8412681eb063204e409e880d0a26145c2dc85a4806300041a2864d006e4d6c0188df6806f0d1432b86590d6e183c01e87bd0f760cfc3d987c92cf20f8c1468036807b1adc32c86570002019c307803d0052013c34892cd00960af4a4f404f8d6e196432b800100ce183c01e864d00c24e2c6fb804b868a27243e4967f004900f61a28361016a41dc9a68f870f4a07ac18c87150d2a042c29d8131040a050c2c0941d0022378201bc3450f7a1f0c3dd833f0eb221b43e49377020e4e2c1f1804b07c100c63d887b3273a1eec3e581848003193432486410002002c01e807b0061002e002803680030d1432486590d6e013c0328001001602bc82e90770f6609643e5877512f20f82027c6410c92193403a8071009e0d1432b86590d6e018c9ad96790c1e051c03c859500de1f24423850f0a9d01be1f1806f07c101d61a2864d0cae192432c86b70c8201d403b4079aa7e01bca4f4075800a00a403d8acb123a01d203bc02916b62a2c03ac06322d501c6779800500f63222037c1e90265018e38e87b310da1f2c37683e301260f82030c34510ca219c436939d0f661f3c1b188a12cf1017601480278036009c028808100de121a02cc0a92bf9014600d802e804f1094008844d005e018a00dc4250022064c00d844d265e3efc03e80628037064c00d8481052e0074013807d00dd009e00880970b62137c0c5401b804a00cc212801b29da121a00dc033084a01e400d829303261a24053819f00a2023a00dc033084a017403c81930d1203ec007807100c2029c028805909f6009c00d40598326029c02880790102001c2e4819300b201dc03a828b011d01662e480a503ae016431f8153051e023a02ec6db0d2e015a019c05d0022001c0518e5b004a02c412d849b0065028e0c981c9297d00ce00781cb0066033405140a98b32119a053c05700aa020204cc587286d01a614182f508b500362ee80a70496094c07280a9049e0d1435d80ab00ce0034034905d08b61ec43da86490c9a1fb442388150646026430c879b0f461c3c2f7801309221fd42dc85750ff21ce406540ab81ca029c0f5834501fe045c849876d0b7221944338209273a1ecc30240a983d60d1435d84cb0b3a51044328867273a211c3d993772cf205b4071876b098d029e2ee83450d764d349c585b71ef24b9ca9f824b049e094c4328067050607a4072939d26ee0a34071876b0f3a0414104832309ce1302051d2df25da160c90540a18c921cd204fc0550ba9025e10085b080ff018c09b807e812b004408c4027907e009a048c5030161023e01f818a8007024404780bb0006) (q (ReplayFast.packedGroup 2 0x14012852d0a52126c08d8009004e05c40034009a57e4b1c2c19202800f020c401900d000e033495c91c712de461a003d0b3209e25bc81b4005803e00cc0044001801600fc0098001002e027c0178015000d000600280130022002c001803f06ca00040178007801224c400790b52592033495d4001800e) (ReplayFast.packedGroup 0 0x3a00b401f80110006002c00080bd012a007c00c80fb0b96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34523 : (runProg 6 (evenMask 217) (s34523,get4 s34523 0) p34523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h51 h64 h79 h84 h92 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z6648 u116 116),(R u1 Z3 1)⟩,⟨Z774,(R Z4512 u127 127),(R Z7363 u31 31),Z774⟩,⟨(R u1 Z1663 1),(R (R Z5035 u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5582 u93 93) u117 117),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z189,Z3991,Z6799,Z189⟩,⟨(R u51 Z932 51),Z4682,Z7622,(R u51 Z932 51)⟩,⟨Z1857,(R Z5266 u102 102),Z1857,Z1857⟩,⟨(R Z2925 u116 116),(R (R Z5683 u109 109) u117 117),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z387,Z4192,Z6903,Z387⟩,⟨(R u71 Z1163 71),(R Z4827 u102 102),(R (R Z7851 u108 108) u116 116),(R u71 Z1163 71)⟩,⟨Z2076,(R (R Z5365 u102 102) u109 109),Z2076,Z2076⟩,⟨Z3318,(R Z5821 u109 109),Z3318,Z3318⟩⟩,⟨⟨(R Z569 u28 28),Z4344,Z7112,(R Z569 u28 28)⟩,⟨(R u92 Z1368 92),Z4945,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2308,Z5475,Z2308,Z2308⟩,⟨Z3503,(R Z6220 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,Z6724,(R u65 Z23 65)⟩,⟨(R Z806 u79 79),(R Z4546 u102 102),(R Z7435 u31 31),(R Z806 u79 79)⟩,⟨Z1724,(R Z5194 u93 93),Z1724,Z1724⟩,⟨(R u51 Z2671 51),(R Z5601 u102 102),(R u51 Z2671 51),(R u51 Z2671 51)⟩⟩,⟨⟨Z290,Z4022,(R Z6830 u31 31),Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4732 u127 127),(R Z7674 u108 108),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5299 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z5717 u102 102) u109 109),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z443,(R Z4240 u117 117),(R Z6937 u31 31),Z443⟩,⟨(R Z1203 u20 20),(R Z4850 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),(R Z5395 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3351,(R Z5847 u117 117),Z3351,Z3351⟩⟩,⟨⟨Z609,(R (R Z4380 u93 93) u102 102),(R Z7198 u108 108),Z609⟩,⟨(R u92 Z1426 92),(R Z4967 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2418,(R Z5498 u127 127),Z2418,Z2418⟩,⟨Z3550,(R Z6316 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z6746 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4621 u109 109),(R Z7492 u31 31),(R u65 Z854 65)⟩,⟨Z1793,(R Z5221 u127 127),Z1793,Z1793⟩,⟨Z2825,(R Z5630 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4048 u127 127),Z6863,(R u7 Z317 7)⟩,⟨Z1082,Z4772,(R (R Z7785 u31 31) u116 116),Z1082⟩,⟨(R u7 Z1990 7),(R Z5323 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z5736 u102 102),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4269 u102 102),(R Z6988 u108 108),(R u106 Z485 106)⟩,⟨Z1232,(R Z4877 u109 109),Z1232,Z1232⟩,⟨Z2212,(R (R Z5420 u93 93) u102 102),Z2212,Z2212⟩,⟨Z3390,Z5968,Z3390,Z3390⟩⟩,⟨⟨(R u46 Z665 46),Z4422,Z7241,(R u46 Z665 46)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z4987 u117 117),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2465 46),(R Z5525 u93 93),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3595,Z6424,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z6770 u31 31),Z88⟩,⟨(R u84 Z894 84),(R (R Z4647 u109 109) u127 127),(R (R Z7562 u108 108) u116 116),(R u84 Z894 84)⟩,⟨Z1827,Z5245,Z1827,Z1827⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5655 u102 102) u109 109),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4086,Z6885,(R u7 Z340 7)⟩,⟨Z1121,Z4797,Z7822,Z1121⟩,⟨Z2030,Z5343,Z2030,Z2030⟩,⟨(R u126 Z3201 126),(R Z5794 u109 109),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4306,Z7047,(R Z540 u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4901,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2252,(R Z5446 u109 109),Z2252,Z2252⟩,⟨Z3445,Z6052,Z3445,Z3445⟩⟩,⟨⟨(R Z702 u110 110),(R Z4469 u102 102),(R (R Z7288 u108 108) u116 116),(R Z702 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5006 u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 Z2515 57),(R Z5553 u93 93),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,Z6512,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z6672,(R u1 Z7 1)⟩,⟨Z780,(R (R Z4524 u102 102) u109 109),(R Z7379 u108 108),Z780⟩,⟨(R u1 Z1677 1),Z5040,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u51 Z2619 51),(R (R Z5586 u93 93) u127 127),(R u51 Z2619 51),(R u51 Z2619 51)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3998,Z6806,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z4690 u127 127),Z7631,(R u84 Z945 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5279,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2929 u116 116),Z5687,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4200 u93 93),(R Z6913 u108 108),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z4834 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u102 102),(R Z5370 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3322,(R Z5826 u109 109),Z3322,Z3322⟩⟩,⟨⟨Z574,Z4358,(R (R Z7141 u31 31) u108 108),Z574⟩,⟨(R u92 Z1373 92),(R Z4951 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5482 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3519,Z6236,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R Z6729 u116 116),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4552 u102 102) u127 127),(R Z7456 u31 31),Z811⟩,⟨(R u106 Z1746 106),(R Z5200 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2678,(R Z5606 u102 102),Z2678,Z2678⟩⟩,⟨⟨(R Z297 u102 102),Z4026,(R Z6837 u116 116),(R Z297 u102 102)⟩,⟨Z1032,Z4738,(R Z7716 u116 116),Z1032⟩,⟨(R u46 Z1929 46),(R Z5308 u117 117),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2963 121),(R Z5722 u102 102),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4251 u127 127),Z6952,(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),(R (R Z4855 u102 102) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5401,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3357,(R Z5852 u127 127),Z3357,Z3357⟩⟩,⟨⟨Z621,(R Z4396 u93 93),Z7203,Z621⟩,⟨(R u92 Z1430 92),(R Z4972 u93 93),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5506,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3566,(R Z6344 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,Z6751,(R u1 Z44 1)⟩,⟨Z871,(R Z4626 u109 109),(R Z7508 u108 108),Z871⟩,⟨(R Z1815 u115 115),(R (R Z5227 u93 93) u109 109),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u51 Z2830 51),Z5636,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 Z322 71),Z4059,(R Z6867 u116 116),(R u71 Z322 71)⟩,⟨Z1103,Z4777,(R (R (R Z7792 u31 31) u108 108) u116 116),Z1103⟩,⟨(R u7 Z1996 7),(R Z5327 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z5741 u102 102),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z497,Z4278,(R (R Z7007 u31 31) u116 116),Z497⟩,⟨(R u57 Z1245 57),(R (R Z4882 u109 109) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R (R Z5427 u93 93) u117 117),Z2233,Z2233⟩,⟨Z3417,Z5988,Z3417,Z3417⟩⟩,⟨⟨Z679,Z4434,(R (R Z7261 u31 31) u108 108),Z679⟩,⟨(R u126 Z1542 126),(R Z4991 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2488,(R Z5530 u93 93),Z2488,Z2488⟩,⟨Z3615,(R Z6444 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3884,(R Z6777 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z4652,Z7577,(R u84 Z901 84)⟩,⟨Z1831,(R Z5250 u109 109),Z1831,Z1831⟩,⟨Z2884,(R Z5660 u102 102),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),Z4095,Z6889,(R u7 Z344 7)⟩,⟨Z1126,(R Z4805 u109 109),(R (R Z7828 u108 108) u116 116),Z1126⟩,⟨Z2042,(R Z5348 u117 117),Z2042,Z2042⟩,⟨(R (R Z3232 u61 61) u64 64),Z5799,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4312 u127 127),Z7054,(R Z545 u79 79)⟩,⟨(R u92 Z1325 92),Z4928,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2262,Z5451,Z2262,Z2262⟩,⟨Z3470,Z6076,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4479,Z7295,(R u7 Z710 7)⟩,⟨(R u92 Z1637 92),(R (R Z5011 u102 102) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2556 u115 115) u117 117),(R (R Z5563 u93 93) u109 109),(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3665,(R Z6572 u31 31),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,Z6708,(R u1 Z15 1)⟩,⟨Z796,(R Z4531 u102 102),(R Z7402 u31 31),Z796⟩,⟨(R u65 Z1695 65),Z5045,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u51 Z2631 51),Z5591,(R u51 Z2631 51),(R u51 Z2631 51)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4004,(R Z6814 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4720 u117 117) u127 127),(R Z7641 u116 116),(R u84 Z999 84)⟩,⟨Z1885,(R (R Z5288 u109 109) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z5695,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4220,Z6920,(R u65 Z418 65)⟩,⟨Z1177,Z4840,Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z5383,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R (R (R Z5834 u109 109) u117 117) u127 127),Z3327,Z3327⟩⟩,⟨⟨Z583,Z4364,Z7158,Z583⟩,⟨(R u92 Z1377 92),Z4957,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5487 u109 109) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3528,Z6268,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z6734,(R u65 Z31 65)⟩,⟨(R u1 Z825 1),Z4594,(R Z7470 u108 108),(R u1 Z825 1)⟩,⟨(R u106 Z1758 106),Z5210,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2735,Z5619,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z4038,(R (R Z6852 u31 31) u108 108),(R u7 Z304 7)⟩,⟨Z1049,(R Z4743 u109 109),(R Z7769 u31 31),Z1049⟩,⟨Z1937,(R Z5312 u127 127),Z1937,Z1937⟩,⟨(R u57 (R u51 Z3020 51) 57),(R (R Z5726 u102 102) u109 109),(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4256,(R Z6962 u31 31),(R u106 Z476 106)⟩,⟨(R u84 Z1220 84),(R Z4868 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2191,(R Z5407 u127 127),Z2191,Z2191⟩,⟨Z3375,Z5860,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4407 u93 93) u117 117),(R Z7218 u31 31),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z4977 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5510 u93 93) u102 102),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3574,(R Z6368 u31 31),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,Z6757,(R u65 Z64 65)⟩,⟨Z883,(R (R Z4636 u109 109) u117 117),Z7516,Z883⟩,⟨Z1819,(R Z5233 u93 93),Z1819,Z1819⟩,⟨(R u51 Z2838 51),(R Z5642 u127 127),(R u51 Z2838 51),(R u51 Z2838 51)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4067 u93 93),(R Z6874 u108 108),(R u71 Z329 71)⟩,⟨Z1108,Z4782,Z7798,Z1108⟩,⟨(R u71 Z2012 71),(R Z5333 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4286,(R Z7020 u116 116),Z514⟩,⟨(R u57 Z1254 57),(R Z4888 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2239 u108 108),(R Z5432 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3427,Z6012,Z3427,Z3427⟩⟩,⟨⟨Z684,Z4442,(R Z7268 u108 108),Z684⟩,⟨(R Z1547 u93 93),Z4996,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5535 u93 93) u102 102),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3620,Z6468,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R Z6784 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z4664,(R Z7602 u31 31),(R u84 Z905 84)⟩,⟨Z1835,Z5256,Z1835,Z1835⟩,⟨(R (R Z2899 u54 54) u64 64),Z5673,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4110,Z6894,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R Z4812 u127 127),(R Z7832 u116 116),(R u7 Z1132 7)⟩,⟨Z2054,Z5354,Z2054,Z2054⟩,⟨(R u126 Z3301 126),(R Z5806 u127 127),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z550,Z4322,Z7061,Z550⟩,⟨Z1341,Z4935,Z1341,Z1341⟩,⟨(R Z2266 u42 42),(R (R Z5456 u102 102) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3488,Z6100,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),Z4488,(R Z7303 u108 108),(R u7 Z723 7)⟩,⟨(R u92 Z1643 92),(R Z5025 u117 117),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5568 u93 93) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,(R (R Z6588 u31 31) u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z6716,(R u65 Z19 65)⟩,⟨Z800,(R (R Z4540 u102 102) u117 117),(R Z7425 u31 31),Z800⟩,⟨(R u65 Z1704 65),(R (R Z5053 u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u51 Z2637 51),Z5596,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z268,Z4016,Z6823,Z268⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4728 u127 127),Z7661,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),Z5292,(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4225,(R Z6928 u108 108),(R u65 Z428 65)⟩,⟨Z1196,(R Z4845 u117 117),Z1196,Z1196⟩,⟨(R Z2105 u42 42),(R Z5390 u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3335,(R Z5839 u117 117),Z3335,Z3335⟩⟩,⟨⟨(R Z594 u108 108),(R Z4372 u93 93),(R Z7184 u108 108),(R Z594 u108 108)⟩,⟨Z1393,(R Z4962 u117 117),Z1393,Z1393⟩,⟨Z2404,(R Z5493 u127 127),Z2404,Z2404⟩,⟨Z3545,Z6292,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z6741,Z35⟩,⟨(R u65 Z847 65),Z4614,Z7482,(R u65 Z847 65)⟩,⟨(R u51 Z1773 51),Z5215,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u126 Z2809 126),(R Z5625 u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z311 7),Z4043,Z6856,(R u7 Z311 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4748,(R Z7779 u31 31),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5318,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z481 106),Z4264,(R Z6978 u108 108),(R u106 Z481 106)⟩,⟨(R u84 Z1225 84),Z4873,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2198,Z5415,Z2198,Z2198⟩,⟨Z3384,(R (R Z5871 u117 117) u127 127),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z656 46),(R Z4414 u93 93),(R Z7225 u116 116),(R u46 Z656 46)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z4982,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u46 Z2458 46),(R (R Z5517 u93 93) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3589,Z6400,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R Z6762 u116 116),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z4643 u109 109),(R Z7538 u31 31),(R Z887 u20 20)⟩,⟨Z1823,Z5238,Z1823,Z1823⟩,⟨(R u51 Z2843 51),Z5650,(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨(R u7 Z335 7),Z4072,(R Z6880 u108 108),(R u7 Z335 7)⟩,⟨Z1115,(R Z4788 u102 102),(R Z7810 u116 116),Z1115⟩,⟨(R u71 Z2019 71),(R Z5338 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z5789 u109 109),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z519,(R Z4300 u117 117),Z7038,Z519⟩,⟨(R u121 Z1276 121),(R Z4893 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z5440,Z2248,Z2248⟩,⟨Z3437,Z6028,Z3437,Z3437⟩⟩,⟨⟨Z692,Z4462,(R Z7276 u116 116),Z692⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5001 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z5540 u93 93) u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3641,(R Z6488 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3983,(R Z6791 u116 116),(R Z164 u20 20)⟩,⟨Z909,Z4668,(R Z7614 u108 108),Z909⟩,⟨Z1839,(R Z5261 u102 102),Z1839,Z1839⟩,⟨Z2907,Z5678,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z368 71),Z4115,Z6898,(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z4820 u93 93),Z7841,(R u7 Z1145 7)⟩,⟨Z2064,Z5360,Z2064,Z2064⟩,⟨(R u126 Z3305 126),(R Z5816 u127 127),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z557,(R Z4338 u109 109),Z7071,Z557⟩,⟨(R (R Z1363 u28 28) u31 31),Z4940,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u46 Z2299 46),(R Z5461 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3495,Z6184,Z3495,Z3495⟩⟩,⟨⟨Z769,Z4502,Z7325,Z769⟩,⟨(R u92 Z1650 92),(R Z5030 u109 109),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2596,(R Z5574 u93 93),Z2596,Z2596⟩,⟨Z3703,Z6628,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,Z6652,(R u1 Z4 1)⟩,⟨Z775,(R Z4518 u102 102),(R (R Z7366 u31 31) u108 108),Z775⟩,⟨(R u1 Z1666 1),Z5036,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u122 122),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z194,Z3992,(R Z6802 u108 108),Z194⟩,⟨(R u51 Z935 51),Z4684,(R Z7627 u108 108),(R u51 Z935 51)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5267 u102 102) u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2926 u116 116),(R Z5684 u109 109),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4195,Z6905,(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z4829,(R Z7852 u116 116),(R u71 Z1165 71)⟩,⟨(R Z2077 u102 102),(R Z5366 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3319,(R (R Z5822 u109 109) u127 127),Z3319,Z3319⟩⟩,⟨⟨(R Z570 u28 28),Z4347,(R Z7114 u108 108),(R Z570 u28 28)⟩,⟨(R u92 Z1369 92),Z4946,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2310,(R Z5477 u117 117),Z2310,Z2310⟩,⟨Z3505,Z6224,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,Z6725,(R u65 Z24 65)⟩,⟨(R Z807 u79 79),(R Z4547 u102 102),Z7439,(R Z807 u79 79)⟩,⟨(R Z1734 u42 42),Z5195,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u51 Z2672 51),(R Z5602 u102 102),(R u51 Z2672 51),(R u51 Z2672 51)⟩⟩,⟨⟨Z294,Z4023,Z6832,Z294⟩,⟨Z1023,Z4734,(R Z7702 u31 31),Z1023⟩,⟨Z1925,Z5301,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z5718 u102 102),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,Z4244,Z6939,Z446⟩,⟨(R Z1205 u20 20),(R (R Z4851 u102 102) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),(R (R Z5396 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3352,(R Z5848 u117 117),Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z4387 u93 93),Z7199,Z615⟩,⟨(R u92 Z1427 92),(R (R Z4968 u93 93) u102 102),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2420,(R Z5503 u117 117),Z2420,Z2420⟩,⟨Z3551,Z6328,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,Z6748,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),(R Z4622 u109 109),(R Z7503 u31 31),(R u65 Z856 65)⟩,⟨Z1796,(R Z5222 u93 93),Z1796,Z1796⟩,⟨(R u51 Z2826 51),Z5632,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 Z318 71),Z4055,Z6864,(R u71 Z318 71)⟩,⟨Z1088,(R Z4773 u102 102),(R (R Z7787 u31 31) u108 108),Z1088⟩,⟨(R u7 Z1992 7),Z5324,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R (R Z5737 u102 102) u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4270 u102 102),(R Z6990 u116 116),(R u106 Z486 106)⟩,⟨Z1235,(R (R Z4879 u109 109) u117 117),Z1235,Z1235⟩,⟨Z2213,(R (R Z5423 u93 93) u109 109),Z2213,Z2213⟩,⟨Z3412,Z5972,Z3412,Z3412⟩⟩,⟨⟨(R u46 Z667 46),(R Z4426 u102 102),(R Z7244 u108 108),(R u46 Z667 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4988,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),(R Z5526 u93 93),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3596,Z6428,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,Z6772,(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,(R (R Z4648 u109 109) u127 127),(R Z7569 u31 31),Z895⟩,⟨Z1828,(R Z5246 u127 127),Z1828,Z1828⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z5656 u102 102),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4087,Z6886,(R u7 Z341 7)⟩,⟨Z1123,(R Z4798 u127 127),(R Z7823 u108 108),Z1123⟩,⟨Z2033,(R Z5344 u109 109),Z2033,Z2033⟩,⟨(R u126 Z3203 126),(R (R Z5795 u109 109) u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4308,(R Z7049 u108 108),(R Z541 u79 79)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4903 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2259,Z5447,Z2259,Z2259⟩,⟨Z3446,Z6056,Z3446,Z3446⟩⟩,⟨⟨(R Z703 u110 110),(R Z4470 u102 102),(R Z7290 u116 116),(R Z703 u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5008 u102 102) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u57 (R u51 Z2518 51) 57),(R (R Z5559 u93 93) u109 109),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3656,Z6516,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z6688,(R u1 Z10 1)⟩,⟨Z782,(R Z4527 u102 102),(R Z7381 u116 116),Z782⟩,⟨(R u65 Z1689 65),(R Z5041 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u51 Z2620 51),(R Z5587 u102 102),(R u51 Z2620 51),(R u51 Z2620 51)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3999,Z6807,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z969 u115 115),(R Z4709 u117 117),(R Z7634 u31 31),(R Z969 u115 115)⟩,⟨Z1871,Z5282,Z1871,Z1871⟩,⟨(R Z2930 u116 116),(R Z5689 u117 117),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4204,Z6917,(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),Z4835,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,(R Z5371 u102 102),Z2081,Z2081⟩,⟨Z3323,(R (R Z5827 u109 109) u127 127),Z3323,Z3323⟩⟩,⟨⟨(R u92 Z575 92),Z4359,Z7152,(R u92 Z575 92)⟩,⟨(R u92 Z1374 92),(R Z4952 u93 93),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5484 u109 109) u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3521,Z6244,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z6731,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4589 u109 109),(R (R Z7457 u31 31) u108 108),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),Z5202,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2680,(R (R Z5607 u102 102) u127 127),Z2680,Z2680⟩⟩,⟨⟨(R Z298 u102 102),Z4027,(R Z6848 u31 31),(R Z298 u102 102)⟩,⟨Z1038,Z4739,(R Z7719 u108 108),Z1038⟩,⟨Z1931,(R (R Z5309 u117 117) u127 127),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5723 u102 102),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4252 u127 127),Z6953,(R u106 Z470 106)⟩,⟨(R u84 Z1215 84),(R Z4856 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5402 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3359,(R Z5857 u117 117),Z3359,Z3359⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4399 u93 93),Z7204,(R (R Z647 u79 79) u109 109)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z4973 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5507 u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3568,Z6348,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z6752,(R u1 Z45 1)⟩,⟨Z873,(R Z4627 u109 109),(R Z7510 u116 116),Z873⟩,⟨(R Z1816 u115 115),(R Z5229 u93 93),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2834,(R Z5639 u117 117),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z325 71),Z4060,Z6868,(R u71 Z325 71)⟩,⟨Z1105,Z4778,(R (R Z7794 u31 31) u116 116),Z1105⟩,⟨(R u7 Z1997 7),(R Z5328 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R (R Z5742 u102 102) u127 127),Z3071,Z3071⟩⟩,⟨⟨Z499,Z4280,Z7009,Z499⟩,⟨(R u57 Z1248 57),Z4883,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u108 108),(R Z5428 u93 93),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3422,(R Z5996 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z680,Z4436,(R Z7262 u31 31),Z680⟩,⟨(R u126 Z1544 126),Z4993,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2489,(R (R Z5531 u93 93) u127 127),Z2489,Z2489⟩,⟨Z3616,Z6448,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3885,Z6779,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4658 u117 117),(R Z7598 u31 31),(R u84 Z902 84)⟩,⟨Z1832,Z5251,Z1832,Z1832⟩,⟨Z2885,(R Z5661 u102 102),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),Z4099,Z6890,(R u71 Z361 71)⟩,⟨Z1127,Z4807,(R Z7829 u108 108),Z1127⟩,⟨Z2047,Z5349,Z2047,Z2047⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z5800,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4314 u93 93),Z7056,Z546⟩,⟨(R u92 Z1326 92),(R Z4929 u109 109),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2263 u42 42),Z5452,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3471,Z6080,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),Z4480,Z7296,(R u7 Z714 7)⟩,⟨(R u92 Z1638 92),(R Z5021 u109 109),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2560,(R (R Z5564 u93 93) u109 109),Z2560,Z2560⟩,⟨Z3670,(R Z6576 u31 31),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z6712 u116 116),(R u1 Z16 1)⟩,⟨Z797,(R Z4532 u102 102),(R Z7409 u116 116),Z797⟩,⟨(R u65 Z1698 65),(R Z5046 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u51 Z2632 51),Z5592,(R u51 Z2632 51),(R u51 Z2632 51)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4006 u102 102),(R Z6816 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4722,(R Z7654 u31 31),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1893,(R Z5289 u109 109),Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z5696,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4221 u109 109),(R Z6923 u31 31),(R u65 Z421 65)⟩,⟨Z1182,(R Z4841 u109 109),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z5384,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3328,(R Z5835 u109 109),Z3328,Z3328⟩⟩,⟨⟨(R u92 Z584 92),(R Z4366 u127 127),(R Z7167 u108 108),(R u92 Z584 92)⟩,⟨Z1378,(R Z4958 u109 109),Z1378,Z1378⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5488,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3530,Z6272,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z6736,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4595,Z7471,(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),(R Z5211 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5621 u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4039,(R Z6853 u31 31),(R u7 Z306 7)⟩,⟨(R Z1072 u117 117),Z4744,(R (R Z7772 u31 31) u108 108),(R Z1072 u117 117)⟩,⟨(R u46 Z1939 46),Z5314,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3021 57),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z477,(R Z4259 u93 93),(R Z6973 u31 31),Z477⟩,⟨(R u84 Z1221 84),Z4869,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2194,(R Z5412 u117 117),Z2194,Z2194⟩,⟨Z3376,(R Z5861 u127 127),Z3376,Z3376⟩⟩,⟨⟨Z652,(R (R Z4408 u93 93) u117 117),Z7220,Z652⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z4978 u93 93) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2454,(R Z5512 u93 93),Z2454,Z2454⟩,⟨Z3575,Z6376,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z6758,(R u65 Z65 65)⟩,⟨Z884,(R Z4637 u109 109),(R Z7518 u108 108),Z884⟩,⟨Z1820,(R (R Z5234 u93 93) u127 127),Z1820,Z1820⟩,⟨Z2839,(R Z5647 u117 117),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z332 71),(R Z4068 u93 93),(R Z6876 u116 116),(R u71 Z332 71)⟩,⟨Z1109,(R Z4783 u127 127),(R Z7799 u108 108),Z1109⟩,⟨(R u71 Z2013 71),(R Z5334 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5750 u102 102),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4290,(R Z7023 u108 108),Z515⟩,⟨(R u121 Z1265 121),(R Z4890 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2240 u108 108),(R Z5435 u109 109),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3428,(R Z6016 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z686,Z4446,(R Z7270 u116 116),Z686⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z4998 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5536 u93 93) u102 102),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3632,Z6472,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R Z3971 u127 127),Z6786,Z141⟩,⟨(R u84 Z906 84),Z4665,(R (R Z7603 u31 31) u116 116),(R u84 Z906 84)⟩,⟨Z1836,(R Z5257 u127 127),Z1836,Z1836⟩,⟨(R (R Z2900 u54 54) u64 64),Z5674,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4111,Z6895,(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z4814 u93 93),(R Z7833 u108 108),(R u7 Z1135 7)⟩,⟨Z2055,(R Z5355 u109 109),Z2055,Z2055⟩,⟨(R u126 Z3302 126),(R Z5811 u117 117),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z551,(R Z4326 u102 102),(R Z7064 u108 108),Z551⟩,⟨Z1355,Z4937,Z1355,Z1355⟩,⟨(R Z2268 u42 42),(R Z5457 u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3489,(R Z6136 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z758,Z4490,Z7308,Z758⟩,⟨(R u92 Z1644 92),Z5026,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5570 u93 93),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R Z6592 u31 31),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z6717,(R u65 Z20 65)⟩,⟨Z802,(R Z4542 u102 102),Z7428,Z802⟩,⟨Z1712,Z5054,Z1712,Z1712⟩,⟨(R u51 Z2667 51),(R Z5597 u127 127),(R u51 Z2667 51),(R u51 Z2667 51)⟩⟩,⟨⟨Z269,(R Z4017 u109 109),(R Z6825 u108 108),Z269⟩,⟨(R u84 Z1008 84),(R Z4729 u127 127),Z7667,(R u84 Z1008 84)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5295,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2956 121),Z5705,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4228,(R Z6930 u116 116),(R u65 Z431 65)⟩,⟨Z1197,Z4846,Z1197,Z1197⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5391 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3337,Z5840,Z3337,Z3337⟩⟩,⟨⟨Z599,(R Z4374 u93 93),Z7190,Z599⟩,⟨(R u92 Z1421 92),Z4963,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2407,(R Z5495 u117 117),Z2407,Z2407⟩,⟨Z3546,Z6300,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,Z6743,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z4618 u127 127),(R Z7483 u108 108),(R u65 Z849 65)⟩,⟨(R u51 Z1779 51),Z5216,(R u51 Z1779 51),(R u51 Z1779 51)⟩,⟨(R u126 Z2813 126),(R Z5626 u109 109),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4044,Z6858,(R u7 Z314 7)⟩,⟨Z1076,Z4749,(R (R Z7780 u31 31) u116 116),Z1076⟩,⟨(R u7 Z1984 7),(R Z5319 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R Z5732 u102 102),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4266,(R Z6980 u116 116),(R u106 Z482 106)⟩,⟨(R u84 Z1226 84),Z4874,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2202,(R Z5416 u127 127),Z2202,Z2202⟩,⟨Z3385,(R Z5872 u127 127),Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4416 u93 93),Z7227,Z657⟩,⟨(R u92 Z1443 92),(R Z4983 u109 109),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2459,(R Z5519 u93 93),Z2459,Z2459⟩,⟨Z3591,Z6404,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z6763,(R u65 Z69 65)⟩,⟨(R Z890 u20 20),(R Z4644 u109 109),(R Z7548 u108 108),(R Z890 u20 20)⟩,⟨Z1824,(R Z5239 u109 109),Z1824,Z1824⟩,⟨(R (R (R Z2872 u115 115) u117 117) u127 127),(R Z5651 u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R (R Z2872 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4078 u102 102),(R Z6881 u116 116),(R u7 Z336 7)⟩,⟨Z1116,(R Z4791 u109 109),(R (R Z7813 u108 108) u116 116),Z1116⟩,⟨(R u71 Z2021 71),(R (R Z5339 u93 93) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3195 126),(R Z5790 u109 109),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z523,Z4302,Z7041,Z523⟩,⟨(R u121 Z1277 121),(R Z4898 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,Z5441,Z2249,Z2249⟩,⟨Z3439,Z6032,Z3439,Z3439⟩⟩,⟨⟨Z695,Z4464,Z7277,Z695⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5003 u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2507,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2507,Z2507⟩,⟨Z3642,Z6492,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3984,Z6793,(R Z165 u20 20)⟩,⟨Z910,(R Z4670 u127 127),Z7615,Z910⟩,⟨Z1845,(R Z5262 u102 102),Z1845,Z1845⟩,⟨Z2914,(R Z5679 u127 127),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z369 71),Z4116,(R Z6899 u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z4822 u93 93) u117 117),(R Z7842 u116 116),(R u7 Z1148 7)⟩,⟨Z2073,Z5361,Z2073,Z2073⟩,⟨(R u126 Z3306 126),(R Z5817 u109 109),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z559,(R Z4340 u109 109),(R Z7073 u31 31),Z559⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4941 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2300 46),(R (R Z5463 u102 102) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3498,Z6188,Z3498,Z3498⟩⟩,⟨⟨Z770,Z4506,Z7332,Z770⟩,⟨Z1652,(R (R Z5032 u109 109) u117 117),Z1652,Z1652⟩,⟨Z2605,(R Z5575 u93 93),Z2605,Z2605⟩,⟨Z3716,Z6632,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z6664,(R u1 Z5 1)⟩,⟨Z777,(R Z4520 u102 102),(R Z7367 u31 31),Z777⟩,⟨(R u1 Z1668 1),(R Z5038 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5584 u93 93),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3995 u93 93),(R Z6804 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),Z4686,(R (R Z7628 u108 108) u116 116),(R Z938 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5277 u109 109),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2927 u116 116),(R Z5685 u109 109),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4196,Z6906,(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z4830 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u102 102),(R Z5367 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3320,(R (R Z5824 u109 109) u117 117),Z3320,Z3320⟩⟩,⟨⟨(R Z571 u28 28),Z4348,(R Z7119 u31 31),(R Z571 u28 28)⟩,⟨(R u92 Z1370 92),Z4949,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2321 u61 61),(R Z5480 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,(R Z6228 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,Z6726,(R u65 Z25 65)⟩,⟨(R Z808 u79 79),(R Z4548 u102 102),(R Z7442 u116 116),(R Z808 u79 79)⟩,⟨(R u106 Z1740 106),Z5196,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u51 Z2674 51),(R (R Z5604 u102 102) u117 117),(R u51 Z2674 51),(R u51 Z2674 51)⟩⟩,⟨⟨(R Z295 u102 102),Z4024,Z6833,(R Z295 u102 102)⟩,⟨Z1025,Z4735,(R (R Z7703 u31 31) u116 116),Z1025⟩,⟨(R u46 Z1926 46),(R Z5302 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),(R Z5719 u102 102),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z452,Z4248,Z6940,Z452⟩,⟨Z1206,(R Z4852 u102 102),Z1206,Z1206⟩,⟨(R u106 Z2171 106),Z5397,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3353,(R (R Z5849 u117 117) u127 127),Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z4388 u93 93),(R Z7200 u116 116),Z618⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z4970 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2423,(R Z5504 u117 117),Z2423,Z2423⟩,⟨Z3563,Z6332,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z6749,(R u1 Z41 1)⟩,⟨Z859,(R Z4623 u109 109),Z7505,Z859⟩,⟨Z1813,(R Z5223 u93 93),Z1813,Z1813⟩,⟨Z2827,(R Z5634 u117 117),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z4056,(R Z6865 u108 108),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4775,(R Z7788 u31 31),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5325,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R (R Z5739 u102 102) u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z487,(R Z4271 u102 102),(R Z7003 u31 31),Z487⟩,⟨(R u57 Z1239 57),(R Z4880 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,(R Z5424 u93 93),Z2226,Z2226⟩,⟨Z3413,Z5980,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z670 46),(R Z4427 u102 102),(R Z7246 u116 116),(R u46 Z670 46)⟩,⟨(R u126 Z1539 126),Z4989,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2469 46),(R (R Z5528 u93 93) u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3613,Z6432,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,Z6774,(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4649,Z7571,Z897⟩,⟨Z1829,(R Z5247 u102 102),Z1829,Z1829⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z5657 u102 102),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4091 u109 109),Z6887,(R u7 Z342 7)⟩,⟨Z1124,Z4801,(R Z7825 u116 116),Z1124⟩,⟨Z2036,Z5345,Z2036,Z2036⟩,⟨(R u126 Z3208 126),Z5796,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z543,(R Z4310 u127 127),Z7052,Z543⟩,⟨(R (R Z1312 u28 28) u58 58),Z4925,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2260,Z5448,Z2260,Z2260⟩,⟨Z3454,Z6060,Z3454,Z3454⟩⟩,⟨⟨(R Z704 u110 110),Z4477,(R Z7292 u116 116),(R Z704 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5009 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5560 u93 93) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z6528 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3742,(R Z6700 u108 108),(R u1 Z11 1)⟩,⟨Z783,(R Z4528 u102 102),(R Z7384 u108 108),Z783⟩,⟨(R u65 Z1692 65),(R Z5043 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u51 Z2623 51),Z5589,(R u51 Z2623 51),(R u51 Z2623 51)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4000,(R Z6809 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R Z4712 u117 117),Z7636,(R u84 Z997 84)⟩,⟨Z1876,(R Z5285 u109 109),Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z5691,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4211 u102 102),Z6918,(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),(R Z4837 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2082 u102 102),(R (R Z5372 u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3324,(R (R Z5832 u109 109) u117 117),Z3324,Z3324⟩⟩,⟨⟨Z577,Z4360,(R Z7154 u108 108),Z577⟩,⟨(R u92 Z1375 92),Z4954,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5485 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3522,Z6248,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z6732,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4590 u109 109),(R Z7458 u31 31),(R u1 Z817 1)⟩,⟨(R u106 Z1753 106),Z5206,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2683,(R Z5617 u109 109),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z302 7),(R Z4036 u117 117),(R Z6849 u31 31),(R u7 Z302 7)⟩,⟨Z1044,(R Z4740 u102 102),(R (R Z7728 u108 108) u116 116),Z1044⟩,⟨(R u46 Z1933 46),Z5310,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3018,(R (R Z5724 u102 102) u127 127),Z3018,Z3018⟩⟩,⟨⟨Z472,Z4254,(R Z6955 u108 108),Z472⟩,⟨Z1217,(R Z4857 u102 102),Z1217,Z1217⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5405,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3372,(R Z5858 u117 117),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z4400 u93 93),(R Z7211 u108 108),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u92 Z1432 92),(R (R Z4975 u93 93) u117 117),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5508 u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3570,Z6352,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z6753,(R u65 Z62 65)⟩,⟨Z881,(R Z4628 u109 109),(R Z7513 u31 31),Z881⟩,⟨(R Z1817 u115 115),(R (R Z5231 u93 93) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u51 Z2836 51),Z5640,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨(R u71 Z326 71),Z4062,(R Z6870 u108 108),(R u71 Z326 71)⟩,⟨Z1106,(R Z4780 u117 117),(R Z7795 u31 31),Z1106⟩,⟨(R u71 Z2007 71),(R (R Z5329 u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3079,(R (R Z5747 u102 102) u117 117),Z3079,Z3079⟩⟩,⟨⟨Z503,(R Z4283 u109 109),(R Z7018 u108 108),Z503⟩,⟨(R u57 Z1250 57),(R Z4885 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2237 u108 108),(R Z5429 u93 93),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3424,Z6004,Z3424,Z3424⟩⟩,⟨⟨Z681,(R Z4438 u109 109),(R (R Z7263 u31 31) u116 116),Z681⟩,⟨(R u126 Z1545 126),(R Z4994 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2490,(R (R Z5533 u93 93) u102 102),Z2490,Z2490⟩,⟨Z3617,Z6452,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,Z6781,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),(R Z4660 u117 117),(R Z7599 u31 31),(R u84 Z903 84)⟩,⟨Z1833,Z5252,Z1833,Z1833⟩,⟨Z2888,(R (R Z5662 u102 102) u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),(R Z4107 u117 117),(R Z6892 u31 31),(R u71 Z362 71)⟩,⟨Z1128,(R Z4809 u117 117),(R Z7830 u116 116),Z1128⟩,⟨Z2052,(R Z5351 u127 127),Z2052,Z2052⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z5801 u127 127),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z547,(R Z4316 u93 93),Z7057,Z547⟩,⟨(R u92 Z1328 92),(R Z4933 u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2264 u42 42),(R Z5453 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3472,Z6084,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4482 u109 109),(R Z7298 u31 31),(R u7 Z716 7)⟩,⟨(R u92 Z1639 92),Z5022,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2564,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2564,Z2564⟩,⟨Z3672,(R Z6580 u31 31),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z6713,(R u1 Z17 1)⟩,⟨Z798,(R (R Z4537 u102 102) u117 117),(R Z7419 u108 108),Z798⟩,⟨(R u65 Z1700 65),(R Z5051 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u51 Z2634 51),(R Z5594 u117 117),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z247,(R Z4008 u102 102),Z6818,Z247⟩,⟨(R u84 Z1002 84),Z4724,(R (R Z7658 u31 31) u116 116),(R u84 Z1002 84)⟩,⟨Z1895,(R Z5290 u109 109),Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5697 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4223 u109 109),Z6925,(R u65 Z422 65)⟩,⟨Z1184,Z4842,Z1184,Z1184⟩,⟨(R u57 Z2099 57),Z5387,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3331,(R (R Z5836 u109 109) u127 127),Z3331,Z3331⟩⟩,⟨⟨(R u92 Z586 92),(R Z4368 u127 127),(R (R Z7168 u108 108) u116 116),(R u92 Z586 92)⟩,⟨Z1384,Z4959,Z1384,Z1384⟩,⟨Z2401,Z5491,Z2401,Z2401⟩,⟨Z3531,Z6276,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,Z6737,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4598,(R Z7472 u116 116),(R u65 Z843 65)⟩,⟨Z1765,Z5213,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z5622,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4041,(R (R Z6854 u31 31) u116 116),(R u7 Z308 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4745,(R Z7777 u31 31),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1947 u54 54),Z5315,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3022 57),(R (R Z5729 u102 102) u109 109),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z478,(R Z4260 u93 93),Z6975,Z478⟩,⟨Z1222,Z4870,Z1222,Z1222⟩,⟨Z2195,(R Z5413 u117 117),Z2195,Z2195⟩,⟨Z3380,(R Z5862 u127 127),Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4411 u93 93),(R Z7223 u108 108),Z653⟩,⟨(R u92 (R u84 Z1438 84) 92),Z4979,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2455 46),(R (R Z5513 u93 93) u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3577,Z6380,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R Z6760 u108 108),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z4640 u109 109),(R Z7520 u116 116),(R Z885 u20 20)⟩,⟨Z1821,Z5235,Z1821,Z1821⟩,⟨Z2840,(R Z5648 u117 117),Z2840,Z2840⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4070,(R Z6878 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨Z1112,Z4786,(R Z7801 u116 116),Z1112⟩,⟨(R u71 Z2016 71),(R (R Z5336 u93 93) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5751 u102 102) u127 127),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z517,Z4291,(R (R Z7032 u108 108) u116 116),Z517⟩,⟨(R u121 Z1270 121),Z4891,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z5437,Z2241,Z2241⟩,⟨Z3430,Z6020,Z3430,Z3430⟩⟩,⟨⟨Z689,(R Z4456 u117 117),(R Z7274 u108 108),Z689⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z4999,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3635,Z6476,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3974,(R Z6789 u108 108),(R Z162 u20 20)⟩,⟨Z907,Z4666,(R Z7604 u31 31),Z907⟩,⟨Z1837,(R Z5259 u102 102),Z1837,Z1837⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5676 u117 117),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4113,Z6896,(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z4815 u93 93) u102 102),(R (R Z7838 u108 108) u116 116),(R u7 Z1139 7)⟩,⟨Z2061,Z5356,Z2061,Z2061⟩,⟨(R u126 Z3303 126),(R (R Z5813 u117 117) u127 127),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z553,Z4334,Z7068,Z553⟩,⟨Z1361,(R Z4938 u93 93),Z1361,Z1361⟩,⟨(R u46 Z2296 46),(R Z5458 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3491,Z6168,Z3491,Z3491⟩⟩,⟨⟨Z759,(R Z4498 u117 117),Z7309,Z759⟩,⟨Z1646,(R Z5028 u127 127),Z1646,Z1646⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5571 u93 93) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,(R (R Z6596 u31 31) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z6719,(R u65 Z21 65)⟩,⟨Z803,(R Z4543 u102 102),(R Z7430 u108 108),Z803⟩,⟨Z1715,(R Z5056 u127 127),Z1715,Z1715⟩,⟨(R u51 Z2668 51),(R Z5599 u102 102),(R u51 Z2668 51),(R u51 Z2668 51)⟩⟩,⟨⟨Z270,(R Z4018 u109 109),(R Z6827 u116 116),Z270⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4730 u127 127),(R Z7671 u116 116),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5296,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z5706 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4229,Z6931,Z436⟩,⟨Z1198,Z4847,Z1198,Z1198⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5393 u109 109) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3339,Z5841,Z3339,Z3339⟩⟩,⟨⟨Z602,(R Z4375 u93 93),Z7191,Z602⟩,⟨(R u92 (R u84 Z1422 84) 92),Z4964,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2409,Z5496,Z2409,Z2409⟩,⟨Z3547,Z6304,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R Z6744 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z4619 u127 127),(R (R Z7484 u108 108) u116 116),(R u65 Z851 65)⟩,⟨(R u51 Z1782 51),(R Z5218 u117 117),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u126 Z2816 126),(R (R Z5628 u109 109) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4046 u127 127),(R Z6859 u108 108),(R u7 Z315 7)⟩,⟨Z1077,(R Z4750 u127 127),(R Z7781 u31 31),Z1077⟩,⟨(R u7 Z1986 7),Z5320,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u51 Z3032 51) 57),(R (R Z5734 u102 102) u117 117),(R u57 (R u51 Z3032 51) 57),(R u57 (R u51 Z3032 51) 57)⟩⟩,⟨⟨Z483,Z4267,(R Z6983 u31 31),Z483⟩,⟨(R u84 Z1227 84),(R Z4875 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R Z5417 u127 127),Z2207,Z2207⟩,⟨Z3386,Z5956,Z3386,Z3386⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4419 u93 93) u127 127),(R Z7234 u108 108),(R u46 Z659 46)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z4984,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2461,(R (R Z5521 u93 93) u102 102),Z2461,Z2461⟩,⟨Z3593,Z6408,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z6764,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R Z4645 u109 109) u127 127),(R Z7550 u116 116),(R u84 Z891 84)⟩,⟨Z1825,Z5241,Z1825,Z1825⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),(R Z5652 u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4079 u102 102),(R Z6883 u116 116),(R u7 Z337 7)⟩,⟨Z1118,Z4793,(R Z7819 u108 108),Z1118⟩,⟨(R u71 Z2022 71),Z5340,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),(R (R Z5792 u109 109) u117 117),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z529,Z4303,Z7042,Z529⟩,⟨(R Z1282 u93 93),(R Z4899 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2250,(R Z5443 u102 102),Z2250,Z2250⟩,⟨Z3441,Z6044,Z3441,Z3441⟩⟩,⟨⟨(R Z700 u110 110),(R Z4466 u127 127),(R Z7283 u108 108),(R Z700 u110 110)⟩,⟨Z1606,(R (R Z5004 u102 102) u109 109),Z1606,Z1606⟩,⟨(R u57 (R u51 Z2509 51) 57),(R (R Z5551 u93 93) u109 109),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3645,(R Z6500 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3988,Z6794,(R Z166 u20 20)⟩,⟨Z915,(R Z4678 u117 117),(R Z7616 u116 116),Z915⟩,⟨Z1848,(R (R Z5264 u102 102) u117 117),Z1848,Z1848⟩,⟨Z2920,(R Z5680 u109 109),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z370 71),(R Z4119 u127 127),Z6900,(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z4824 u93 93),(R (R Z7844 u108 108) u116 116),(R u71 Z1158 71)⟩,⟨Z2074,(R Z5362 u127 127),Z2074,Z2074⟩,⟨(R Z3315 u127 127),(R (R Z5819 u109 109) u117 117),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z561,Z4342,(R Z7078 u108 108),Z561⟩,⟨(R Z1365 u28 28),Z4943,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2302 46),(R Z5473 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3500,(R Z6200 u31 31),Z3500,Z3500⟩⟩,⟨⟨Z771,Z4508,(R Z7334 u31 31),Z771⟩,⟨Z1656,(R Z5033 u109 109),Z1656,Z1656⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5576 u93 93) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3718,Z6636,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R Z6668 u116 116),(R u1 Z6 1)⟩,⟨Z779,(R (R Z4523 u102 102) u109 109),(R (R Z7368 u31 31) u116 116),Z779⟩,⟨(R u1 Z1672 1),Z5039,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u51 Z2617 51),(R (R Z5585 u93 93) u127 127),(R u51 Z2617 51),(R u51 Z2617 51)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3996 u93 93),Z6805,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),Z4688,(R Z7629 u108 108),(R u84 Z944 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5278,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2928,(R (R Z5686 u109 109) u127 127),Z2928,Z2928⟩⟩,⟨⟨(R u1 Z396 1),(R Z4199 u93 93),Z6910,(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),Z4832,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2079 u102 102),(R (R Z5369 u102 102) u117 117),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3321,(R Z5825 u109 109),Z3321,Z3321⟩⟩,⟨⟨Z573,(R Z4356 u117 117),(R Z7138 u31 31),Z573⟩,⟨(R u92 Z1372 92),Z4950,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5481 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3517,Z6232,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R Z6727 u108 108),(R u65 Z26 65)⟩,⟨(R Z809 u79 79),(R (R Z4550 u102 102) u127 127),Z7443,(R Z809 u79 79)⟩,⟨Z1741,(R Z5197 u102 102),Z1741,Z1741⟩,⟨Z2677,(R Z5605 u102 102),Z2677,Z2677⟩⟩,⟨⟨(R Z296 u102 102),Z4025,(R Z6835 u108 108),(R Z296 u102 102)⟩,⟨Z1028,(R Z4737 u93 93),(R Z7714 u108 108),Z1028⟩,⟨Z1928,(R Z5307 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R (R Z5721 u102 102) u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,(R Z4249 u127 127),(R Z6950 u31 31),Z461⟩,⟨(R Z1207 u20 20),(R Z4853 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5400,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3355,(R Z5851 u127 127),Z3355,Z3355⟩⟩,⟨⟨Z620,(R (R Z4392 u93 93) u109 109),Z7201,Z620⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z4971 u93 93) u109 109),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2432,(R (R Z5505 u117 117) u127 127),Z2432,Z2432⟩,⟨Z3564,(R Z6336 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z6750,(R u1 Z43 1)⟩,⟨Z864,(R Z4624 u109 109),Z7506,Z864⟩,⟨(R Z1814 u115 115),(R (R Z5224 u93 93) u102 102),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2828,Z5635,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z321 71),Z4058,Z6866,(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4776 u109 109),(R (R Z7791 u31 31) u108 108),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5326 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),(R Z5740 u102 102),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,(R Z4272 u102 102),(R (R Z7005 u31 31) u108 108),Z493⟩,⟨(R u57 Z1242 57),(R Z4881 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z5425 u93 93),Z2232,Z2232⟩,⟨Z3415,Z5984,Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R Z4428 u102 102),(R Z7258 u31 31),(R Z673 u30 30)⟩,⟨(R u126 Z1541 126),(R Z4990 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2472,(R Z5529 u93 93),Z2472,Z2472⟩,⟨Z3614,(R Z6436 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R Z6775 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4650,Z7572,Z899⟩,⟨Z1830,Z5249,Z1830,Z1830⟩,⟨Z2878,(R (R Z5659 u102 102) u117 117),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),(R Z4092 u109 109),Z6888,(R u7 Z343 7)⟩,⟨Z1125,(R Z4802 u102 102),(R Z7827 u108 108),Z1125⟩,⟨Z2038,Z5346,Z2038,Z2038⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5798 u117 117),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4311 u127 127),Z7053,(R Z544 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4926 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2261,(R Z5450 u117 117),Z2261,Z2261⟩,⟨Z3469,(R Z6068 u31 31),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4478,Z7293,(R u7 Z707 7)⟩,⟨(R u92 Z1633 92),(R Z5010 u102 102),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2542 121),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,Z6532,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3743,(R Z6704 u116 116),(R u1 Z12 1)⟩,⟨Z784,(R Z4530 u102 102),(R (R Z7393 u108 108) u116 116),Z784⟩,⟨(R u65 Z1694 65),Z5044,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u51 Z2626 51),(R Z5590 u109 109),(R u51 Z2626 51),(R u51 Z2626 51)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4002,Z6811,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4716 u117 117),(R Z7639 u108 108),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1879,(R Z5286 u109 109),Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z5692 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4219,Z6919,(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z4838 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5382 u109 109),Z2083,Z2083⟩,⟨Z3326,(R (R Z5833 u109 109) u117 117),Z3326,Z3326⟩⟩,⟨⟨(R u92 Z580 92),Z4362,(R Z7156 u116 116),(R u92 Z580 92)⟩,⟨(R u92 Z1376 92),(R Z4955 u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5486 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3527,(R Z6260 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,Z6733,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4592 u109 109),(R (R Z7459 u31 31) u116 116),(R u1 Z823 1)⟩,⟨Z1754,(R Z5207 u127 127),Z1754,Z1754⟩,⟨Z2732,Z5618,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z303 7),Z4037,(R Z6851 u31 31),(R u7 Z303 7)⟩,⟨Z1046,Z4742,Z7731,Z1046⟩,⟨(R u46 Z1935 46),(R Z5311 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3019 57),(R (R Z5725 u102 102) u109 109),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4255,(R Z6957 u116 116),(R u106 Z473 106)⟩,⟨(R u84 Z1219 84),(R (R Z4858 u102 102) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2189,Z5406,Z2189,Z2189⟩,⟨Z3373,(R (R Z5859 u117 117) u127 127),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4405 u93 93) u117 117),(R Z7213 u116 116),(R (R Z650 u93 93) u109 109)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z4976 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5509 u93 93),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3572,Z6356,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z6755 u31 31),(R u65 Z63 65)⟩,⟨Z882,(R (R Z4634 u109 109) u117 117),Z7515,Z882⟩,⟨Z1818,(R Z5232 u93 93),Z1818,Z1818⟩,⟨(R u51 Z2837 51),Z5641,(R u51 Z2837 51),(R u51 Z2837 51)⟩⟩,⟨⟨(R u71 Z328 71),Z4064,(R Z6872 u116 116),(R u71 Z328 71)⟩,⟨Z1107,Z4781,(R (R Z7796 u31 31) u116 116),Z1107⟩,⟨(R u71 Z2010 71),(R (R Z5332 u93 93) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z5748 u102 102) u117 117),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4284 u109 109),Z7019,Z512⟩,⟨(R u57 Z1251 57),Z4887,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2238 u108 108),Z5431,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3425,Z6008,Z3425,Z3425⟩⟩,⟨⟨Z683,(R Z4440 u109 109),(R Z7264 u31 31),Z683⟩,⟨(R u126 Z1546 126),Z4995,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2500,(R (R (R Z5534 u93 93) u102 102) u109 109),Z2500,Z2500⟩,⟨Z3619,(R Z6460 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z6782,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4662,(R (R Z7601 u31 31) u108 108),(R u84 Z904 84)⟩,⟨Z1834,(R Z5254 u117 117),Z1834,Z1834⟩,⟨Z2897,(R Z5672 u109 109),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),(R Z4108 u117 117),Z6893,(R u71 Z363 71)⟩,⟨Z1129,Z4811,Z7831,Z1129⟩,⟨Z2053,(R Z5352 u102 102),Z2053,Z2053⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z5804,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4320,(R Z7059 u31 31),Z548⟩,⟨(R Z1339 u122 122),Z4934,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2265 u42 42),(R Z5455 u102 102),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3473,(R Z6096 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z720 7),Z4486,Z7300,(R u7 Z720 7)⟩,⟨Z1640,Z5023,Z1640,Z1640⟩,⟨Z2576,(R Z5566 u93 93),Z2576,Z2576⟩,⟨Z3689,(R Z6584 u31 31),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z6715,(R u1 Z18 1)⟩,⟨Z799,(R (R Z4539 u102 102) u117 117),Z7420,Z799⟩,⟨(R u65 Z1701 65),(R Z5052 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u51 Z2635 51),Z5595,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z267,Z4014,Z6822,Z267⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4726 u127 127),(R Z7659 u31 31),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1897,(R (R Z5291 u109 109) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z5702 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4224 u109 109),Z6926,(R u65 Z424 65)⟩,⟨Z1191,Z4843,Z1191,Z1191⟩,⟨(R u57 Z2100 57),Z5388,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R (R Z5837 u109 109) u127 127),Z3333,Z3333⟩⟩,⟨⟨(R u92 Z589 92),(R Z4371 u93 93),(R Z7179 u31 31),(R u92 Z589 92)⟩,⟨Z1385,Z4960,Z1385,Z1385⟩,⟨Z2402,Z5492,Z2402,Z2402⟩,⟨Z3534,(R Z6288 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z6739 u31 31),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4610,(R Z7481 u116 116),(R u65 Z845 65)⟩,⟨(R u51 Z1771 51),(R Z5214 u109 109),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5624 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4042,(R Z6855 u31 31),(R u7 Z310 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4747 u117 117),(R (R Z7778 u31 31) u108 108),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R Z5316 u102 102),Z1977,Z1977⟩,⟨(R u57 (R u51 Z3029 51) 57),(R (R Z5730 u102 102) u109 109),(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u106 Z479 106),Z4263,Z6976,(R u106 Z479 106)⟩,⟨Z1223,(R Z4872 u117 117),Z1223,Z1223⟩,⟨Z2196,(R (R Z5414 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3382,(R Z5869 u117 117),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4412 u93 93),Z7224,Z654⟩,⟨(R u92 Z1439 92),(R Z4980 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u46 Z2456 46),(R Z5515 u93 93),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3579,(R Z6396 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z6761,(R u65 Z67 65)⟩,⟨(R Z886 u20 20),(R Z4642 u109 109),(R (R Z7537 u31 31) u116 116),(R Z886 u20 20)⟩,⟨Z1822,(R Z5236 u102 102),Z1822,Z1822⟩,⟨(R u51 Z2842 51),(R (R Z5649 u117 117) u127 127),(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨Z334,Z4071,(R (R Z6879 u108 108) u116 116),Z334⟩,⟨Z1114,Z4787,(R Z7808 u108 108),Z1114⟩,⟨(R u71 Z2018 71),(R Z5337 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u92 Z3104 92),(R (R Z5752 u102 102) u127 127),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z518,Z4292,Z7037,Z518⟩,⟨(R u121 Z1271 121),Z4892,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,(R Z5439 u117 117),Z2247,Z2247⟩,⟨Z3433,(R Z6024 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z690,Z4458,Z7275,Z690⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5000,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2504 u110 110),(R (R Z5539 u93 93) u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3639,Z6484,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z163,Z3976,Z6790,Z163⟩,⟨Z908,Z4667,Z7612,Z908⟩,⟨Z1838,(R (R Z5260 u102 102) u109 109),Z1838,Z1838⟩,⟨(R (R Z2904 u54 54) u64 64),Z5677,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4114,(R Z6897 u108 108),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z4818 u93 93) u109 109),(R Z7839 u108 108),(R u7 Z1141 7)⟩,⟨Z2062,Z5357,Z2062,Z2062⟩,⟨(R u126 Z3304 126),(R Z5815 u127 127),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z555,Z4336,Z7070,Z555⟩,⟨(R (R Z1362 u28 28) u31 31),Z4939,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u46 Z2297 46),(R (R Z5460 u102 102) u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3493,Z6176,Z3493,Z3493⟩⟩,⟨⟨Z764,(R Z4500 u117 117),(R Z7323 u31 31),Z764⟩,⟨(R u92 Z1649 92),(R Z5029 u109 109),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5573 u93 93) u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3697,(R Z6600 u31 31),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z6720,(R u65 Z22 65)⟩,⟨(R Z805 u79 79),(R Z4544 u102 102),(R Z7432 u116 116),(R Z805 u79 79)⟩,⟨Z1718,Z5193,Z1718,Z1718⟩,⟨(R u51 Z2669 51),(R (R Z5600 u102 102) u109 109),(R u51 Z2669 51),(R u51 Z2669 51)⟩⟩,⟨⟨Z287,(R Z4020 u109 109),Z6828,Z287⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4731 u127 127),Z7672,(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5297 u127 127),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z5707 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z440,(R Z4239 u117 117),Z6934,Z440⟩,⟨Z1202,(R Z4848 u127 127),Z1202,Z1202⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5394 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,(R Z5842 u127 127),Z3341,Z3341⟩⟩,⟨⟨Z606,(R Z4376 u93 93),(R Z7193 u31 31),Z606⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4965 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2413,Z5497,Z2413,Z2413⟩,⟨Z3548,Z6308,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,Z6745,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4620 u127 127),(R Z7488 u116 116),(R u65 Z853 65)⟩,⟨Z1787,Z5220,Z1787,Z1787⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5629 u109 109),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4047 u127 127),(R Z6861 u116 116),(R u7 Z316 7)⟩,⟨Z1079,Z4768,(R (R Z7783 u31 31) u108 108),Z1079⟩,⟨(R u7 Z1987 7),Z5321,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z5735 u102 102),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4268,Z6985,(R u106 Z484 106)⟩,⟨Z1228,(R Z4876 u109 109),Z1228,Z1228⟩,⟨Z2210,(R Z5419 u93 93),Z2210,Z2210⟩,⟨Z3388,Z5964,Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4420 u93 93) u127 127),(R Z7236 u116 116),Z663⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z4985,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2463,(R Z5523 u93 93),Z2463,Z2463⟩,⟨Z3594,(R Z6416 u31 31),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z6768,(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R Z4646 u109 109) u127 127),(R Z7553 u108 108),(R u84 Z892 84)⟩,⟨Z1826,(R Z5243 u117 117),Z1826,Z1826⟩,⟨(R (R Z2874 u115 115) u117 117),(R Z5654 u102 102),(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4080 u102 102),Z6884,(R u7 Z339 7)⟩,⟨Z1119,Z4796,(R Z7821 u116 116),Z1119⟩,⟨(R u71 Z2023 71),(R Z5341 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3199 126),(R Z5793 u109 109),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z535,Z4304,(R Z7044 u31 31),Z535⟩,⟨Z1288,(R (R Z4900 u117 117) u127 127),Z1288,Z1288⟩,⟨Z2251,Z5445,Z2251,Z2251⟩,⟨Z3443,Z6048,Z3443,Z3443⟩⟩,⟨⟨(R Z701 u110 110),(R Z4468 u127 127),(R Z7285 u116 116),(R Z701 u110 110)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z5005 u102 102),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R u57 Z2512 57),(R Z5552 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3647,Z6508,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3990,Z6795,(R u84 Z187 84)⟩,⟨Z917,(R Z4680 u117 117),(R Z7621 u116 116),Z917⟩,⟨Z1851,(R Z5265 u102 102),Z1851,Z1851⟩,⟨Z2924,(R Z5681 u109 109),Z2924,Z2924⟩⟩,⟨⟨Z386,Z4191,Z6901,Z386⟩,⟨(R u71 Z1161 71),Z4826,(R (R Z7849 u108 108) u116 116),(R u71 Z1161 71)⟩,⟨Z2075,(R Z5364 u102 102),Z2075,Z2075⟩,⟨Z3317,(R Z5820 u109 109),Z3317,Z3317⟩⟩,⟨⟨Z564,Z4343,(R Z7109 u31 31),Z564⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z4944 u109 109),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u46 Z2304 46),Z5474,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3501,Z6212,Z3501,Z3501⟩⟩,⟨⟨Z772,(R Z4510 u127 127),Z7337,Z772⟩,⟨Z1659,(R Z5034 u109 109),Z1659,Z1659⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5581 u93 93) u117 117),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3719,Z6644,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34523 ok34523)
