import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24005 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 7896107289032050409536) (lf 11879637157) (lf 11879637157)) (node (lf 103367511432038939215052822) (lf 8781415867995595816972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490073)) (node (node (lf 11611119757) (lf 9150593952646429409308) (lf 11611119757) (lf 11611119757)) (node (lf 3691421747) (lf 131948912394330) (lf 3691421747) (lf 3691421747)) (node (lf 1603336999258325028) (lf 96768029491236) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277139)) (node (node (lf 48930482233365) (lf 117659824472116) (lf 48930482233365) (lf 48930482233365)) (node (lf 1153027620231151776) (lf 1130496975293464602) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 61030076833871) (lf 882809985938522174) (lf 61030076833871) (lf 61030076833871)) (lf 1035926877187244039)) (node (node (lf 10805813401) (lf 8265105215404137693238) (lf 10805813401) (lf 10805813401)) (node (lf 12101460473106039095364) (lf 2056280) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 17181909224) (lf 8264952076524132401176))) (node (node (node (lf 106663500726404) (lf 8412526031313100505116) (lf 106663500726404) (lf 106663500726404)) (node (lf 10994736874783114616842) (lf 1080969471202115648) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 66526963769369) (lf 9932832788) (lf 66526963769369) (lf 66526963769369)) (lf 3227943)) (node (node (lf 1812111379) (lf 7084369473998944649260) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 1130500272620437512) (lf 169328347742228) (lf 169328347742228)) (node (lf 131407143297191) (lf 1044939578295173158) (lf 131407143297191) (lf 131407143297191)) (lf 3424615)) (node (node (lf 1270030489893355530) (lf 7896107282434980642868) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 14161633475) (lf 1130507970812559392) (lf 14161633475) (lf 14161633475)) (node (lf 9445818464107210014896) (lf 122052099637328) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 737291)) (node (node (lf 6644129827) (lf 1035927976967716918) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 138001997561926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17248952545) (lf 117657945423896))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 963880278534307912) (lf 97318390243469) (lf 97318390243469)) (node (lf 12913153249393756520526) (lf 8191210135125922136086) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3424565)) (node (node (lf 10182836931262867980292) (lf 136350985551916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 1130496974353940492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 132506789388489) (lf 7453340386469849055280) (lf 132506789388489) (lf 132506789388489)) (lf 3408249)) (node (node (lf 86322065875085) (lf 1116991671688183860) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571875973) (lf 1130525563267301412) (lf 125907571875973) (lf 125907571875973)) (lf 2056403) (lf 125351037190151)) (node (node (lf 55528357404677) (lf 125357748158536) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731143) (lf 82472499068936) (lf 7449731143) (lf 7449731143)) (lf 3482023) (lf 7896107267041817853976))) (node (node (node (lf 9740205138888510980100) (lf 900805694495195164) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 1080981565830021206) (lf 7449600047) (lf 7449600047)) (node (lf 140752589668512) (lf 91270202834976) (lf 140752589668512) (lf 140752589668512)) (lf 3227973)) (node (node (lf 84023517546404981246148614) (lf 1008900881645305900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592303) (lf 1130494776001740822) (lf 4362592303) (lf 4362592303)) (node (lf 16175177957) (lf 15570878534) (lf 16175177957) (lf 16175177957)) (lf 83568923705351)) (node (node (lf 1826971) (lf 7379562420672666271798) (lf 1826971) (lf 1826971)) (node (lf 117661167575234) (lf 1130514568553513002) (lf 117661167575234) (lf 117661167575234)) (lf 7986667575) (lf 6715389545532692463640)) (node (node (lf 125906229502117) (lf 16643981402) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134467) (lf 882780299124572168) (lf 14430134467) (lf 14430134467)) (lf 3162383) (lf 1035911484024766488)))) (node (node (node (node (lf 155659) (lf 774704903854850076) (lf 155659) (lf 155659)) (node (lf 15637815463) (lf 900825485704495168) (lf 15637815463) (lf 15637815463)) (node (lf 1108007568553951382) (lf 9395896332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773)) (node (node (lf 1140957193) (lf 1035913683316555804) (lf 1140957193) (lf 1140957193)) (node (lf 3691405331) (lf 8855473108646722584676) (lf 3691405331) (lf 3691405331)) (node (lf 1062977070778040484) (lf 11006574628) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277145)) (node (node (lf 10330573011789929414664) (lf 126455917625396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1597507) (lf 1130511268944838682) (lf 1597507) (lf 1597507)) (node (lf 16108085478) (lf 1044943977952362558) (lf 16108085478) (lf 16108085478)) (lf 864791188308672523)) (node (node (lf 15101075617) (lf 8855401025763917086774) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147913) (lf 1130511271360757822) (lf 128106595147913) (lf 128106595147913)) (lf 2105581) (lf 100065759117336))) (node (node (node (lf 2483101701) (lf 7379517370382741323804) (lf 2483101701) (lf 2483101701)) (node (lf 11544125602) (lf 8855446067257749012544) (lf 11544125602) (lf 11544125602)) (node (lf 6107521051) (lf 87970996813846) (lf 6107521051) (lf 6107521051)) (lf 3195179)) (node (node (lf 10134659219) (lf 8486322023603420708908) (lf 10134659219) (lf 10134659219)) (node (lf 103366241173652) (lf 1130512367248523272) (lf 103366241173652) (lf 103366241173652)) (node (lf 9076843046387410583718) (lf 111062083518506) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457387)) (node (node (lf 10470252690) (lf 8486403092794760036404) (lf 10470252690) (lf 10470252690)) (node (lf 55530236715013) (lf 137999447359520) (lf 55530236715013) (lf 55530236715013)) (node (lf 1153054011597586608) (lf 1071984269562069086) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 15435874315)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 13557596300) (lf 1130525565817438282) (lf 13557596300) (lf 13557596300)) (lf 3162371) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 7379562406379015110684) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 1117002666804461640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510338137) (lf 91269800181786) (lf 6510338137) (lf 6510338137)) (lf 3424567)) (node (node (lf 10537345173) (lf 864785693569187884) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220062870) (lf 1130514566540247052) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638241481) (lf 12751339582) (lf 15638241481) (lf 15638241481)) (lf 3506553)) (node (node (lf 103914654638221) (lf 8855473082258443518004) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 16845684774) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 6641530511643681980440)) (node (node (lf 10773348927598900822020) (lf 136352864600136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12396644407632502259728) (lf 91268592222216) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178761) (lf 8486403077401597247512))) (node (node (node (lf 109961364447364) (lf 8486466129995403804700) (lf 109961364447364) (lf 109961364447364)) (node (lf 62126769446957) (lf 8855446079352376918102) (lf 62126769446957) (lf 62126769446957)) (node (lf 6778806339) (lf 10738139168) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 118209782161559) (lf 9150666019036560490540) (lf 118209782161559) (lf 118209782161559)) (node (lf 12886466742) (lf 1130507970141470742) (lf 12886466742) (lf 12886466742)) (node (lf 15906676909) (lf 15570911306) (lf 15906676909) (lf 15906676909)) (lf 774704900767711243)) (node (node (lf 999903581619568790) (lf 8486367065097252634678) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 126458200121538) (lf 1130534359763107882) (lf 126458200121538) (lf 126458200121538)) (lf 16577781975) (lf 7895981166252251250712)) (node (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (node (lf 1720468) (lf 74772696924168) (lf 1720468) (lf 1720468)) (lf 3293455) (lf 8412724187497681911832)))) (node (node (node (node (lf 548883) (lf 774704904928591900) (lf 548883) (lf 548883)) (node (lf 15637815433) (lf 8412679173491640680512) (lf 15637815433) (lf 15637815433)) (node (lf 53332287348809) (lf 7453340366678639755276) (lf 53332287348809) (lf 53332287348809)) (lf 3244321)) (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1117024657037197418) (lf 12282388643) (lf 12282388643)) (node (lf 61029808136231) (lf 107763280150566) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 84122774184073) (lf 7379562419573154644020) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 1130525562596212762) (lf 5033746499) (lf 5033746499)) (node (lf 1958118) (lf 127556100227134) (lf 1958118) (lf 1958118)) (lf 1026920777309929479)) (node (node (lf 123708011454617) (lf 100062672404534) (lf 123708011454617) (lf 123708011454617)) (node (lf 1044945627757707400) (lf 138001460691006) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986864191) (lf 819738701105381400))) (node (node (node (lf 4630618117) (lf 819740901202378780) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 8855464081656258527296) (lf 26941055131661) (lf 26941055131661)) (node (lf 794653) (lf 104463671476246) (lf 794653) (lf 794653)) (lf 3457325)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1130525561388253192) (lf 1499191) (lf 1499191)) (node (lf 136904835916005) (lf 130853293113386) (lf 136904835916005) (lf 136904835916005)) (lf 3408241)) (node (node (lf 2214830107) (lf 8265105214304626065460) (lf 2214830107) (lf 2214830107)) (node (lf 125907571876035) (lf 1130534359092019232) (lf 125907571876035) (lf 125907571876035)) (lf 811059) (lf 105559156588555)) (node (node (lf 12013887651) (lf 125357211287616) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 16846225488) (lf 5436465227) (lf 5436465227)) (lf 3227907) (lf 7896071238244798824472))) (node (node (node (lf 188423) (lf 8412580074508629049372) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 9150611991234194735176) (lf 3288719399) (lf 3288719399)) (node (lf 53332690018337) (lf 8191120065332397817882) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 12147990677) (lf 8265105209906579554348) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 1130493676355878932) (lf 12953559197) (lf 12953559197)) (node (lf 16712016073) (lf 130854635290686) (lf 16712016073) (lf 16712016073)) (lf 3416479)) (node (node (lf 846763051944411276) (lf 117659958689846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687883331) (lf 137999850012710) (lf 56630687883331) (lf 56630687883331)) (lf 8121147495) (lf 7379400274593406222360)) (node (node (lf 125905692565667) (lf 126458199326806) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 108860778528776) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 963853889181499416))) (node (node (node (lf 614411) (lf 1035913683048022044) (lf 614411) (lf 614411)) (node (lf 11216124826914795126800) (lf 8855464093750886432854) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15369789635) (lf 855771896036704288) (lf 15369789635) (lf 15369789635)) (lf 3457353)) (node (node (lf 1253401) (lf 7896026217641687826484) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 137998776270870) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584211051) (lf 15972810832) (lf 7584211051) (lf 7584211051)) (lf 85769020735495)) (node (node (lf 53328528777241) (lf 900819987072614454) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 1130514568956166192) (lf 40136939708425) (lf 40136939708425)) (lf 206716307161176) (lf 774702705905336344)) (node (node (lf 10847144912192639614982) (lf 131956697071716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761367) (lf 127552476348424) (lf 1761367) (lf 1761367)) (lf 3227925) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597573) (lf 7379508363183486566428) (lf 1597573) (lf 1597573)) (node (lf 127555161342088) (lf 1008911876090445888) (lf 127555161342088) (lf 127555161342088)) (node (lf 48934106505241) (lf 91269397528596) (lf 48934106505241) (lf 48934106505241)) (lf 3195173)) (node (node (lf 5436088337) (lf 8412526040109193527340) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 1130491476527284232) (lf 29140480991253) (lf 29140480991253)) (node (lf 128108608643239) (lf 11140792358) (lf 128108608643239) (lf 128108608643239)) (lf 3457381)) (node (node (lf 87971199107220) (lf 8412580087702768582708) (lf 87971199107220) (lf 87971199107220)) (node (lf 15235326147) (lf 1130494776672829472) (lf 15235326147) (lf 15235326147)) (node (lf 202317723713584) (lf 127556637032518) (lf 202317723713584) (lf 202317723713584)) (lf 13422362631)) (node (node (lf 2885984291) (lf 9150593966940080570422) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130525565414785092) (lf 58829979639883) (lf 58829979639883)) (lf 210014640521278) (lf 819738702179123224))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 963880277460566088) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510338139) (lf 122055857782806) (lf 6510338139) (lf 6510338139)) (lf 3244337)) (node (node (lf 29139004465171) (lf 125355869110316) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 1130488178260787212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16175145191) (lf 11811815472) (lf 16175145191) (lf 16175145191)) (lf 3359091)) (node (node (lf 2214830101) (lf 1008905279020679220) (lf 2214830101) (lf 2214830101)) (node (lf 1646789) (lf 1130507971080994852) (lf 1646789) (lf 1646789)) (lf 2023651) (lf 105560230330379)) (node (node (lf 29140078338083) (lf 136352327729216) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302214727) (lf 138004682096728) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 8486367048604578218008))) (node (node (node (lf 40133852209157) (lf 9150449837458353291292) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243499) (lf 1008923970718351446) (lf 4228243499) (lf 4228243499)) (node (lf 53332287299617) (lf 10335485978) (lf 53332287299617) (lf 53332287299617)) (lf 3522881)) (node (node (lf 47830433718291) (lf 1035922479141044268) (lf 47830433718291) (lf 47830433718291)) (node (lf 864795044384964764) (lf 1130534358286712852) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1630363545429098538) (lf 15570862148) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441023)) (node (node (lf 1564833) (lf 126456051843126) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 1130500274902138922) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974935) (lf 8486204919017992585240)) (node (node (lf 15369347237) (lf 15301640282) (lf 15369347237) (lf 15369347237)) (node (lf 12470404365078690807826) (lf 7231979435594699227144) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3244301) (lf 963853890255241240))) (node (node (node (lf 9887652990688889487364) (lf 8412724189696705167388) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607917) (lf 1080987063388209242) (lf 132504104607917) (lf 132504104607917)) (node (lf 1035953273856082082) (lf 127554086961184) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211601)) (node (node (lf 18143619768329) (lf 8486322028001467220020) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557105825) (lf 1130534358420930582) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856897103) (lf 15571075166) (lf 62129856897103) (lf 62129856897103)) (lf 11543085067)) (node (node (lf 53330676293657) (lf 900819988146356278) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852101) (lf 16845881406) (lf 48933703852101) (lf 48933703852101)) (lf 140754200477928) (lf 7084360455804573614104)) (node (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (node (lf 52232641372183) (lf 91268860657676) (lf 52232641372183) (lf 52232641372183)) (lf 3277079) (lf 1035911484293300248))))) (node (node (node (node (node (lf 286725) (lf 7084324429206577840156) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 8265042170506912530496) (lf 11208532105) (lf 11208532105)) (node (lf 122609976533143) (lf 96766418878476) (lf 122609976533143) (lf 122609976533143)) (lf 3195163)) (node (node (lf 94568470126724) (lf 8486529180390187106332) (lf 94568470126724) (lf 94568470126724)) (node (lf 3557187619) (lf 8486529217773582450784) (lf 3557187619) (lf 3557187619)) (node (lf 1603336999258325028) (lf 104464611000356) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359063)) (node (node (lf 48929945329673) (lf 12080332852) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595480224) (lf 1130500273828397082) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61030076833839) (lf 891817185193279550) (lf 61030076833839) (lf 61030076833839)) (lf 1080962874132037639)) (node (node (lf 12953329821) (lf 8412679167994082541622) (lf 12953329821) (lf 12953329821)) (node (lf 12101460469257547055112) (lf 16846143582) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2105595) (lf 8412526029114077249560))) (node (node (node (lf 1089541) (lf 8486313007608072929308) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 8412724209487914467392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426767385) (lf 15570468884) (lf 66526426767385) (lf 66526426767385)) (lf 3260711)) (node (node (lf 3422724115) (lf 7379517379178834346028) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 16845438984) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076870068535266394310) (lf 1044957170481479718) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383)) (node (node (lf 10404368996933625331722) (lf 900818887560986676) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15235375299) (lf 1130511269347491872) (lf 15235375299) (lf 15235375299)) (node (lf 1085498367919587504) (lf 15569977424) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 15033171975)) (node (node (lf 11208532131) (lf 8855473083357955145782) (lf 11208532131) (lf 11208532131)) (node (lf 1663170) (lf 1130525565549002822) (lf 1663170) (lf 1663170)) (lf 17248952513) (lf 10201284632))) (node (node (node (lf 11074117765) (lf 10469851164) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 9150548940839411433544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101321431) (lf 891795195497594902) (lf 15101321431) (lf 15101321431)) (lf 3473717)) (node (node (lf 10268876947) (lf 7379562415175108132908) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161190) (lf 1130500272888872972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16175145189) (lf 107764890763326) (lf 16175145189) (lf 16175145189)) (lf 3424633)) (node (node (lf 103914386186381) (lf 8412724202890844700724) (lf 103914386186381) (lf 103914386186381)) (node (lf 1876165) (lf 1130534359360454692) (lf 1876165) (lf 1876165)) (lf 2056371) (lf 125351037190155)) (node (node (lf 55528894275589) (lf 126457259802696) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (lf 3514795) (lf 900803494398197784))) (node (node (node (lf 9740205143287027277830) (lf 963856088204754972) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 1117010363385856086) (lf 1450033) (lf 1450033)) (node (lf 17181712544) (lf 104464342564896) (lf 17181712544) (lf 17181712544)) (lf 3260741)) (node (node (lf 10256777044238889312262) (lf 9150593961442522431532) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228309039) (lf 1130496975025029142) (lf 4228309039) (lf 4228309039)) (node (lf 1974509) (lf 130855172161606) (lf 1974509) (lf 1974509)) (lf 83569997447175)) (node (node (lf 1564823) (lf 7896071254737473241142) (lf 1564823) (lf 1564823)) (node (lf 126457260597442) (lf 138000118448170) (lf 126457260597442) (lf 126457260597442)) (lf 16712130791) (lf 94568200896536)) (node (node (lf 125906229436549) (lf 125359358771296) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430134419) (lf 882780299661443080) (lf 14430134419) (lf 14430134419)) (lf 3211535) (lf 83569997987864)))) (node (node (node (node (lf 286731) (lf 8264916049926136627228) (lf 286731) (lf 286731)) (node (lf 15637733513) (lf 8855337980866691924032) (lf 15637733513) (lf 15637733513)) (node (lf 1108003719927611542) (lf 9395961868) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440925)) (node (node (lf 2214731789) (lf 8855473069064303984668) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 1080989262411546724) (lf 12282405043) (lf 12282405043)) (node (lf 1062975421309026468) (lf 15570599972) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342681)) (node (node (lf 10330573015638421454856) (lf 12080463924) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4765294659) (lf 1130512368456482842) (lf 4765294659) (lf 4765294659)) (node (lf 16108085478) (lf 104459510874174) (lf 16108085478) (lf 16108085478)) (lf 900819985864507399)) (node (node (lf 106113677893785) (lf 1008906378532306998) (lf 106113677893785) (lf 106113677893785)) (node (lf 128106595131529) (lf 1130512370872401982) (lf 128106595131529) (lf 128106595131529)) (lf 2105533) (lf 7084369463003828371480))) (node (node (node (lf 4630585349) (lf 7896026204447548293148) (lf 4630585349) (lf 4630585349)) (node (lf 1400994) (lf 9150593972437638709312) (lf 1400994) (lf 1400994)) (node (lf 52232909840411) (lf 720658409657204758) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 10403094675) (lf 819749697295401004) (lf 10403094675) (lf 10403094675)) (node (lf 99517749035156) (lf 1130514566271811592) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076870068535266164902) (lf 11409227818) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539307)) (node (node (lf 1286173) (lf 8855337974269622157364) (lf 1286173) (lf 1286173)) (node (lf 1459205866317692932) (lf 137999447425056) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 974947) (lf 868363)) (node (node (lf 11476983971) (lf 117660629778496) (lf 11476983971) (lf 11476983971)) (node (lf 15839346828) (lf 138004280197194) (lf 15839346828) (lf 15839346828)) (lf 3187075) (lf 10201415704))) (node (node (node (lf 13221798021) (lf 7896071240443822080028) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 8412724213885960978504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510338129) (lf 93468823470106) (lf 6510338129) (lf 6510338129)) (lf 3522871)) (node (node (lf 10268876933) (lf 7896107278036934131756) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 1130534357749841932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136905372803273) (lf 12751405118) (lf 136905372803273) (lf 136905372803273)) (lf 3539321)) (node (node (lf 103914386137229) (lf 9150666023434607001652) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655337027) (lf 1130507971215212582) (lf 47833655337027) (lf 47833655337027)) (lf 1126035161941164210) (lf 6715317487938654404632)) (node (node (lf 11611185315) (lf 14362034262) (lf 11611185315) (lf 11611185315)) (node (lf 12396716465226540187664) (lf 96766150443016) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211529) (lf 900803495471939608))) (node (node (node (lf 106507) (lf 963856089278496796) (lf 106507) (lf 106507)) (node (lf 62125695672337) (lf 9150593984532266614870) (lf 62125695672337) (lf 62125695672337)) (node (lf 7181492323) (lf 122056528871456) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 1130511268676403222) (lf 1581121) (lf 1581121)) (node (lf 1941677) (lf 720976) (lf 1941677) (lf 1941677)) (lf 10469212167)) (node (node (lf 1318945) (lf 864791191127326774) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 16845766704) (lf 1646665) (lf 1646665)) (lf 16577781943) (lf 8264916047727113371672)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (node (lf 14094467220) (lf 999873890375827464) (lf 14094467220) (lf 14094467220)) (lf 3326223) (lf 8486511163792654336024)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715425576528734748700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 8486466149786613104704) (lf 96768164659336) (lf 96768164659336)) (node (lf 66526963769431) (lf 891789697939456012) (lf 66526963769431) (lf 66526963769431)) (lf 3277089)) (node (node (lf 3288473609) (lf 7379508371979579588652) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1130480481410842632) (lf 12282388627) (lf 12282388627)) (node (lf 13208400242012121219142) (lf 108862791794726) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375461)) (node (node (lf 88520954929289) (lf 7896071253637961613364) (lf 88520954929289) (lf 88520954929289)) (node (lf 13356277955) (lf 138004279803930) (lf 13356277955) (lf 13356277955)) (node (lf 1974385) (lf 1071984267414585406) (lf 1974385) (lf 1974385)) (lf 1026920777309929483)) (node (node (lf 1008911880453062808) (lf 1080963973643976758) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127556839325832) (lf 1130525565012131902) (lf 127556839325832) (lf 127556839325832)) (lf 7449862207) (lf 8264961083723387158552))) (node (node (node (lf 2483200005) (lf 8855256896282189807644) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1035933474525855808) (lf 24741897609229) (lf 24741897609229)) (node (lf 191321466421276) (lf 108861718052886) (lf 191321466421276) (lf 191321466421276)) (lf 3522861)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 138004279656456) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108608659657) (lf 104465416306736) (lf 128108608659657) (lf 128108608659657)) (lf 3441009)) (node (node (lf 1946378261) (lf 8412679166894570913844) (lf 1946378261) (lf 1946378261)) (node (lf 1614019) (lf 1130494776941264932) (lf 1614019) (lf 1614019)) (lf 679987) (lf 1008911876090232843)) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 138004682096720) (lf 5436465223) (lf 5436465223)) (lf 3252619) (lf 864774697379168280))) (node (node (node (lf 319495) (lf 8486367050803601473564) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1035937872572366920) (lf 4228259887) (lf 4228259887)) (node (lf 53332689952801) (lf 104463939911706) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 12147925125) (lf 8412679162496524402732) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 1130494775867523092) (lf 12685058221) (lf 12685058221)) (node (lf 9150666052579048063176) (lf 108864805060676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359103)) (node (node (lf 846764701413179532) (lf 12214550582) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56630687948871) (lf 1130525563401519142) (lf 56630687948871) (lf 56630687948871)) (lf 8121147479) (lf 7895909108658213191704)) (node (node (lf 125906229436579) (lf 14362165334) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107619411) (lf 9127460872) (lf 6107619411) (lf 6107619411)) (lf 3326217) (lf 8265105198911463276568))) (node (node (node (lf 1155085) (lf 85769021243420) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 1026943867054456922) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15369789603) (lf 8191210140623480274976) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 18143619768341) (lf 819754094268170292) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 137998776336406) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856929871) (lf 14898937944) (lf 62129856929871) (lf 62129856929871)) (lf 85769020735499)) (node (node (lf 35736342732817) (lf 8265042165009354391606) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852103) (lf 138000521101360) (lf 48933703852103) (lf 48933703852103)) (lf 25233924214) (lf 8855211858086892765208)) (node (node (lf 10847144912193109417990) (lf 136354743648356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232775721031) (lf 675616915825278988) (lf 52232775721031) (lf 52232775721031)) (lf 3277077) (lf 8486529178191163850776)))) (node (node (node (node (lf 1335443) (lf 7896017197248293535772) (lf 1335443) (lf 1335443)) (node (lf 127555161325704) (lf 1026926274868363328) (lf 127555161325704) (lf 127555161325704)) (node (lf 66526426882073) (lf 93468420816916) (lf 66526426882073) (lf 66526426882073)) (lf 3227941)) (node (node (lf 5436219409) (lf 8486313016404165951532) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856932) (lf 1130493675550572552) (lf 169328347856932) (lf 169328347856932)) (node (lf 131407277777095) (lf 122056931524646) (lf 131407277777095) (lf 131407277777095)) (lf 3539301)) (node (node (lf 84122707067016) (lf 8486367063997741006900) (lf 84122707067016) (lf 84122707067016)) (node (lf 13624729795) (lf 1130496975696117792) (lf 13624729795) (lf 13624729795)) (node (lf 202317723467824) (lf 999907975236354118) (lf 202317723467824) (lf 202317723467824)) (lf 13422362635)) (node (node (lf 3422855203) (lf 8486529194683838267446) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 1130534361507938372) (lf 58829979607107) (lf 58829979607107)) (lf 17249018097) (lf 8855256894083166552088))) (node (node (node (lf 10000343173) (lf 10469720092) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 8265105225299742343240) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510338135) (lf 15570485270) (lf 6510338135) (lf 6510338135)) (lf 3309873)) (node (node (lf 29139004497941) (lf 126455380754476) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 1130491476795719692) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904835915977) (lf 11811881008) (lf 136904835915977) (lf 136904835915977)) (lf 3391859)) (node (node (lf 1946329101) (lf 1026919677798596660) (lf 1946329101) (lf 1946329101)) (node (lf 15369576645) (lf 1130511269615927332) (lf 15369576645) (lf 15369576645)) (lf 2023635) (lf 1008916274136809483)) (node (node (lf 55528357404707) (lf 117661166649416) (lf 55528357404707) (lf 55528357404707)) (node (lf 6375989323) (lf 1130534363252768862) (lf 6375989323) (lf 6375989323)) (lf 3326211) (lf 864774698452910104))) (node (node (node (lf 40133852274697) (lf 7896107269240841109532) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468971) (lf 1026938369496268886) (lf 7449468971) (lf 7449468971)) (node (lf 17181712606) (lf 15570518042) (lf 17181712606) (lf 17181712606)) (lf 3547567)) (node (node (lf 47832447000599) (lf 94565114265644) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1130488178931875862) (lf 1564735) (lf 1564735)) (node (lf 1630363545428901930) (lf 111063962566726) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3473791)) (node (node (lf 1826977) (lf 12214681654) (lf 1826977) (lf 1826977)) (node (lf 127007083520195) (lf 16845717546) (lf 127007083520195) (lf 127007083520195)) (lf 974903) (lf 702645111867277336)) (node (node (lf 12148056197) (lf 15435874394) (lf 12148056197) (lf 12148056197)) (node (lf 1761491) (lf 7305766411889671651336) (lf 1761491) (lf 1761491)) (lf 3260685) (lf 9150548914451132366872))) (node (node (node (lf 95118293049477) (lf 8486511165991677591580) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817457) (lf 1117015860944044122) (lf 16174817457) (lf 16174817457)) (node (lf 1876069) (lf 1044957170078826528) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 48930482233367) (lf 8855256909476329340980) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197630113) (lf 1130491477735243802) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856897071) (lf 130856782774366) (lf 62129856897071) (lf 62129856897071)) (lf 819754091852234759)) (node (node (lf 10625612834976674545680) (lf 8855337975369133785142) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 44535120437257) (lf 16845946950) (lf 44535120437257) (lf 44535120437257)) (lf 140754200477928) (lf 7379508360984463310872)) (node (node (lf 15503646887) (lf 16107044970) (lf 15503646887) (lf 15503646887)) (node (lf 103367511432038939215151174) (lf 93467883945996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 8855473066865280729112))))) (node (node (node (node (node (lf 548869) (lf 7379472334386467536924) (lf 548869) (lf 548869)) (node (lf 15637733541) (lf 8412616123096857378880) (lf 15637733541) (lf 15637733541)) (node (lf 1108007568553951430) (lf 104463000387596) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244315)) (node (node (lf 385035) (lf 1026906484061798428) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 8855464099248444571744) (lf 3557187603) (lf 3557187603)) (node (lf 195719848296484) (lf 108862657576996) (lf 195719848296484) (lf 195719848296484)) (lf 3178841)) (node (node (lf 48930482233353) (lf 123157382692916) (lf 48930482233353) (lf 48930482233353)) (node (lf 1153027620231053472) (lf 16845586458) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449960495) (lf 891817185730150462) (lf 7449960495) (lf 7449960495)) (lf 1080962874132037643)) (node (node (lf 15100813469) (lf 8486466144289054965814) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147973) (lf 2056424) (lf 128106595147973) (lf 128106595147973)) (lf 2056429) (lf 8486313005409049673752))) (node (node (node (lf 872488965) (lf 8855247889082935050268) (lf 872488965) (lf 872488965)) (node (lf 11544125602) (lf 8486511185782886891584) (lf 11544125602) (lf 11544125602)) (node (lf 12691792317210438467608) (lf 891794095985967124) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3309863)) (node (node (lf 5570207763) (lf 7896026213243641315372) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 1130507969201946632) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076870068535266394278) (lf 96768432144426) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391851)) (node (node (lf 1270064574820999178) (lf 8265042163909842763828) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1613893) (lf 1130512368859136032) (lf 1613893) (lf 1613893)) (node (lf 1153054011731837104) (lf 127558247759952) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 15033171979)) (node (node (lf 11476967587) (lf 1080963973644107830) (lf 11476967587) (lf 11476967587)) (node (lf 13624713357) (lf 138004280164422) (lf 13624713357) (lf 13624713357)) (lf 17248821441) (lf 123155503644696))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 1008916274136957000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034212566) (lf 1044943975268007958) (lf 15034212566) (lf 15034212566)) (lf 3522869)) (node (node (lf 10537312403) (lf 7896071249239915102252) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 16845471756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904835899593) (lf 108864402407486) (lf 136904835899593) (lf 136904835899593)) (lf 3449251)) (node (node (lf 88521223348365) (lf 8486529193584326639668) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613957) (lf 1130496976098770982) (lf 1613957) (lf 1613957)) (lf 1859795) (lf 125351439925259)) (node (node (lf 10773132750418740527108) (lf 13422641224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62127843434569) (lf 6125012661583527231496) (lf 62127843434569) (lf 62127843434569)) (lf 3547567) (lf 8265042148516679974936))) (node (node (node (lf 13490004101) (lf 8265105201110486532124) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446959) (lf 8412724221582542372950) (lf 62126769446959) (lf 62126769446959)) (node (lf 6913040483) (lf 108862389141536) (lf 6913040483) (lf 6913040483)) (lf 3293509)) (node (node (lf 10256777044238822162438) (lf 1026915280154820652) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1432179870104207406) (lf 1130500273559961622) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 16175177901) (lf 13556645962) (lf 16175177901) (lf 16175177901)) (lf 83569997447179)) (node (node (lf 1826967) (lf 8265006136212335362102) (lf 1826967) (lf 1826967)) (node (lf 1035945575462789314) (lf 1130525563669954602) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16712130775) (lf 7084324427007554584600)) (node (node (lf 8412526040113556504708) (lf 126458870415456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584277) (lf 8191246156226359771144) (lf 14161584277) (lf 14161584277)) (lf 3244303) (lf 1080947480969560088)))) (node (node (node (node (lf 548875) (lf 8412490002516081475612) (lf 548875) (lf 548875)) (node (lf 11879620745) (lf 963875879414054976) (lf 11879620745) (lf 11879620745)) (node (lf 1108007568553853078) (lf 15570403340) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178785)) (node (node (lf 3288473613) (lf 1080949679992946716) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1117019159479009382) (lf 12148170915) (lf 12148170915)) (node (lf 1062977070777794724) (lf 96768163708966) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3178845)) (node (node (lf 10330573015638421438472) (lf 131953475846196) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 1130514567479771162) (lf 5033730115) (lf 5033730115)) (node (lf 1966319) (lf 999903577189777470) (lf 1966319) (lf 1966319)) (lf 900819985864507403)) (node (node (lf 123705863938201) (lf 1026920777310224438) (lf 123705863938201) (lf 123705863938201)) (node (lf 127556839325892) (lf 1130514569895690302) (lf 127556839325892) (lf 127556839325892)) (lf 1941693) (lf 7379517368183718068248))) (node (node (node (lf 1409392645) (lf 8412535038512355262492) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8486529200181396406336) (lf 1417261) (lf 1417261)) (node (lf 794715) (lf 738672808166719510) (lf 794715) (lf 794715)) (lf 3309867)) (node (node (lf 12013707411) (lf 8855256905078282829868) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 137997836746760) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076870067985174806694) (lf 122057199960106) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 18143888236565) (lf 9150485879449511854132) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495683) (lf 1130525562998865952) (lf 13490495683) (lf 13490495683)) (lf 974899) (lf 16107044875)) (node (node (lf 12013854883) (lf 12885639232) (lf 12013854883) (lf 12013854883)) (node (lf 129755929673868) (lf 1130534361910591562) (lf 129755929673868) (lf 129755929673868)) (lf 3195139) (lf 131951596797976))) (node (node (node (lf 7231862348606289805445) (lf 864776896402423836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 9150593976835685220424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510338081) (lf 765696604417376282) (lf 6510338081) (lf 6510338081)) (lf 3244351)) (node (node (lf 12147957909) (lf 8486403088396713525292) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 1130485979774369812) (lf 12953559221) (lf 12953559221)) (node (lf 16712081641) (lf 122058542137406) (lf 16712081641) (lf 16712081641)) (lf 3187075)) (node (node (lf 846764701413228692) (lf 105565330604086) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 56630151028807) (lf 1130512369261789222) (lf 56630151028807) (lf 56630151028807)) (lf 2023543) (lf 85772107743256)) (node (node (lf 12148056227) (lf 123159664394326) (lf 12148056227) (lf 12148056227)) (node (lf 12396716473473078771728) (lf 104462731952136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227913) (lf 8855337958876459368472))) (node (node (node (lf 221195) (lf 1008892084881145884) (lf 221195) (lf 221195)) (node (lf 62126769446929) (lf 8486529212276024311894) (lf 62126769446929) (lf 62126769446929)) (node (lf 7181459523) (lf 15570567200) (lf 7181459523) (lf 7181459523)) (lf 3260743)) (node (node (lf 14429905047) (lf 7084369478396991160372) (lf 14429905047) (lf 14429905047)) (node (lf 35738356162593) (lf 1130512368188047382) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 14898937936) (lf 1957999) (lf 1957999)) (lf 10469212171)) (node (node (lf 18143888220177) (lf 8855301946572114755638) (lf 18143888220177) (lf 18143888220177)) (node (lf 44535120453701) (lf 1130507971886301232) (lf 44535120453701) (lf 44535120453701)) (lf 16577650871) (lf 8412490000317058220056)) (node (node (lf 10846928735012479320070) (lf 126459138850916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14094467220) (lf 127552476282888) (lf 14094467220) (lf 14094467220)) (lf 3178773) (lf 1008889886529028120)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (node (lf 127555161342116) (lf 963875880487796800) (lf 127555161342116) (lf 127555161342116)) (node (lf 53332287348761) (lf 82473304375316) (lf 53332287348761) (lf 53332287348761)) (lf 3326241)) (node (node (lf 5435957257) (lf 7896017206044386557996) (lf 5435957257) (lf 5435957257)) (node (lf 819754100241744018) (lf 1130485978969063432) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 13208400242012121219110) (lf 111061815083046) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391845)) (node (node (lf 88520954912905) (lf 864790090541957172) (lf 88520954912905) (lf 88520954912905)) (node (lf 13624713411) (lf 1130534358689366042) (lf 13624713411) (lf 13624713411)) (node (lf 62129856716849) (lf 107758045757508) (lf 62129856716849) (lf 62129856716849)) (lf 1080963973643681803)) (node (node (lf 1335331) (lf 8412724203990356328502) (lf 1335331) (lf 1335331)) (node (lf 127556839309448) (lf 138004280098878) (lf 127556839309448) (lf 127556839309448)) (lf 210014640652382) (lf 8412535036313332006936))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 8855473088855513284672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826911) (lf 10066984982) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 1220629) (lf 11543461932) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1130534357481406472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15638257893) (lf 107763951239216) (lf 15638257893) (lf 15638257893)) (lf 3457393)) (node (node (lf 1946378253) (lf 8486466143189543338036) (lf 1946378253) (lf 1946378253)) (node (lf 15369543875) (lf 1130500274499485732) (lf 15369543875) (lf 15369543875)) (lf 1666396739890462770) (lf 1026926274868150283)) (node (node (lf 8338730055520019054755) (lf 12885770304) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 138003608223832) (lf 6376005711) (lf 6376005711)) (lf 3260675) (lf 8265006119719660945432))) (node (node (node (lf 581639) (lf 864776897476165660) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8855473093253559795784) (lf 7449485359) (lf 7449485359)) (node (lf 6510288929) (lf 111061009776666) (lf 6510288929) (lf 6510288929)) (lf 3440961)) (node (node (lf 6641530511650192507012) (lf 8486466138791496826924) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685058205) (lf 1130507970007253012) (lf 12685058205) (lf 12685058205)) (node (lf 61030076604459) (lf 13153992772) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 1319067) (lf 123157516910646) (lf 1319067) (lf 1319067)) (node (lf 98530627489893313900199942) (lf 138004279902246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147447) (lf 8264843990133075312664)) (node (node (lf 12148121765) (lf 136353804124246) (lf 12148121765) (lf 12148121765)) (node (lf 5839151171) (lf 9127526408) (lf 5839151171) (lf 5839151171)) (lf 3178765) (lf 8412679151501408124952))) (node (node (node (lf 80999653353768227677749252) (lf 1080949679992815644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 1035951066443415642) (lf 12953460909) (lf 12953460909)) (node (lf 15504007363) (lf 1044939577892519968) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 13745439023113) (lf 8264961099116549947444) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421857) (lf 1130525562327777302) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856929839) (lf 1900632) (lf 62129856929839) (lf 62129856929839)) (lf 819749693805658119)) (node (node (lf 53330676293661) (lf 8412616117599299239990) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 1130525564072607792) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161176) (lf 6715425574329711493144)) (node (node (lf 88859811120685952352403462) (lf 15435907174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 52232775720983) (lf 6272586616372495335436) (lf 52232775720983) (lf 52232775720983)) (lf 3162391) (lf 1026904285038542872)))) (node (node (node (node (lf 1597587) (lf 810733700873879580) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1035933474257322048) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 108861583835156) (lf 66526963769417) (lf 66526963769417)) (lf 3162407)) (node (node (lf 1204243) (lf 8855247897879028072492) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 1130494775062216712) (lf 169328347856916) (lf 169328347856916)) (node (lf 131407277777063) (lf 15570616358) (lf 131407277777063) (lf 131407277777063)) (lf 3359079)) (node (node (lf 87971199107208) (lf 864790091615698996) (lf 87971199107208) (lf 87971199107208)) (node (lf 14161600707) (lf 1130500274231050272) (lf 14161600707) (lf 14161600707)) (node (lf 132507192074417) (lf 127556637098054) (lf 132507192074417) (lf 132507192074417)) (lf 14362001419)) (node (node (lf 2886000675) (lf 1026920777712959542) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 1130514570432561222) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17249018081) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 8412679177889687191624) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376087639) (lf 7305766419586253045782) (lf 6376087639) (lf 6376087639)) (lf 3375413)) (node (node (lf 29138736029701) (lf 11543593004) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015642742935) (lf 1130493675819008012) (lf 105015642742935) (lf 105015642742935)) (node (lf 16712016103) (lf 15570698288) (lf 16712016103) (lf 16712016103)) (lf 3252619)) (node (node (lf 10477894764999764770828) (lf 1035926877187555380) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369576645) (lf 1130512369127571492) (lf 15369576645) (lf 15369576645)) (lf 2023603) (lf 1008923970718318603)) (node (node (lf 55528894275619) (lf 13422510152) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731147) (lf 138004683096174) (lf 7449731147) (lf 7449731147)) (lf 3350935) (lf 8855301930079440338968))) (node (node (node (lf 9739988966106397196292) (lf 900805693421453340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 1035945568885227606) (lf 4228243495) (lf 4228243495)) (node (lf 15101313184) (lf 7453340374375221149722) (lf 15101313184) (lf 15101313184)) (lf 3178821)) (node (node (lf 10256632912558071889926) (lf 1080958476085837868) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356211759) (lf 1130491477466808342) (lf 35738356211759) (lf 35738356211759)) (node (lf 1630361895557480490) (lf 13288210502) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539327)) (node (node (lf 1269911) (lf 131953610063926) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 1130507971483648042) (lf 127008023060679) (lf 127008023060679)) (lf 7986798679) (lf 8855139800492854706200)) (node (node (lf 15369412773) (lf 868442) (lf 15369412773) (lf 15369412773)) (node (lf 1728707) (lf 855758701360300040) (lf 1728707) (lf 1728707)) (lf 3293453) (lf 1008889885857890328))) (node (node (node (lf 10537246853) (lf 1008892085552283676) (lf 10537246853) (lf 10537246853)) (node (lf 131954281685164) (lf 125351439925338) (lf 131954281685164) (lf 131954281685164)) (node (lf 195719848542276) (lf 91270471270436) (lf 195719848542276) (lf 195719848542276)) (lf 3260753)) (node (node (lf 48929945346057) (lf 105565196386356) (lf 48929945346057) (lf 48929945346057)) (node (lf 869299194305052832) (lf 1130493676758532122) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7584211023) (lf 15973810286) (lf 7584211023) (lf 7584211023)) (lf 12080021515)) (node (node (lf 10625756950164750401552) (lf 9150485880549023481910) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48933166948361) (lf 16845979722) (lf 48933166948361) (lf 48933166948361)) (lf 17181909238) (lf 7896017195049270280216)) (node (node (lf 127005875298467) (lf 16643981418) (lf 127005875298467) (lf 127005875298467)) (node (lf 103367511432038939215151126) (lf 7010528436916257636364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326231) (lf 1080947480969691160))))) (node (node (node (node (node (lf 155655) (lf 7895981168451274506268) (lf 155655) (lf 155655)) (node (lf 11879637129) (lf 8486403099391829803072) (lf 11879637129) (lf 11879637129)) (node (lf 999917328870719638) (lf 108861046964236) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277083)) (node (node (lf 9961593105863934033926) (lf 8855464061865049227292) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3691405347) (lf 1035953265735155812) (lf 3691405347) (lf 3691405347)) (node (lf 1062977070778040516) (lf 11006509092) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3227993)) (node (node (lf 10330573015638421454868) (lf 125356405981236) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620096835744) (lf 1130507970409906202) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16108085478) (lf 8191246185913173721150) (lf 16108085478) (lf 16108085478)) (lf 12214255627)) (node (node (lf 15100813465) (lf 963870382929657910) (lf 15100813465) (lf 15100813465)) (node (lf 110514274869385) (lf 16846274670) (lf 110514274869385) (lf 110514274869385)) (lf 2056381) (lf 8855247886883911794712))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 1409195) (lf 1008911876761583680) (lf 1409195) (lf 1409195)) (node (lf 6376087627) (lf 693636811892932630) (lf 6376087627) (lf 6376087627)) (lf 3326247)) (node (node (lf 1812127763) (lf 8412535047308448284716) (lf 1812127763) (lf 1812127763)) (node (lf 103366241173668) (lf 1130511267736879112) (lf 103366241173668) (lf 103366241173668)) (node (lf 8781695141208057757862) (lf 107763548586026) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441003)) (node (node (lf 1270064574753816586) (lf 8412616116499787612212) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 55530236715075) (lf 1130514567882424352) (lf 55530236715075) (lf 55530236715075)) (node (lf 1153054011731804336) (lf 127558247759960) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 15301640203)) (node (node (lf 12013838499) (lf 9150666024534118629430) (lf 12013838499) (lf 12013838499)) (node (lf 15839346884) (lf 1130534361642156102) (lf 15839346884) (lf 15839346884)) (lf 1157561459784024256) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 136349911810076) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 109958277054536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843297) (lf 127553415872534) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 12147925139) (lf 8265006130714777223212) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 1130507969470382092) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16712016101) (lf 111063425695806) (lf 16712016101) (lf 16712016101)) (lf 3473785)) (node (node (lf 103914654638229) (lf 8855464075059188760628) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543813) (lf 1130500274633703462) (lf 15369543813) (lf 15369543813)) (lf 1859763) (lf 1080989262411497483)) (node (node (lf 10773348923200854310916) (lf 131954818023496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192777) (lf 87970057289736) (lf 62128917192777) (lf 62128917192777)) (lf 3383707) (lf 8412616101106624823320))) (node (node (node (lf 13490135177) (lf 8412679153700431380508) (lf 13490135177) (lf 13490135177)) (node (lf 35737416605713) (lf 8486511197877514797142) (lf 35737416605713) (lf 35737416605713)) (node (lf 7181475939) (lf 10738073632) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 14429659287) (lf 1035922479409578028) (lf 14429659287) (lf 14429659287)) (node (lf 12953575607) (lf 16845553686) (lf 12953575607) (lf 12953575607)) (node (lf 1941733) (lf 13556711498) (lf 1941733) (lf 1941733)) (lf 1080947480969019403)) (node (node (lf 1827007) (lf 8412580088802280210486) (lf 1827007) (lf 1827007)) (node (lf 126458200129735) (lf 138004279935018) (lf 126458200129735) (lf 126458200129735)) (lf 16712130743) (lf 7379472332187444281368)) (node (node (lf 1368103) (lf 15033253984) (lf 1368103) (lf 1368103)) (node (lf 1720516) (lf 1044943974328483848) (lf 1720516) (lf 1720516)) (lf 3260687) (lf 1116976278525394968)))) (node (node (node (node (lf 286739) (lf 8486276978811053899804) (lf 286739) (lf 286739)) (node (lf 15637717129) (lf 8265105220901695832128) (lf 15637717129) (lf 15637717129)) (node (lf 9076798001593970114710) (lf 130851279847436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211553)) (node (node (lf 5435957261) (lf 6715425585324827770924) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 9150666050922397696102) (lf 12148170899) (lf 12148170899)) (node (lf 1892455) (lf 104464745218086) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 88520954929301) (lf 136351522422836) (lf 88520954929301) (lf 88520954929301)) (node (lf 5570601027) (lf 137999044706330) (lf 5570601027) (lf 5570601027)) (node (lf 16108085478) (lf 999903577189843006) (lf 16108085478) (lf 16108085478)) (lf 963870381587218443)) (node (node (lf 123708011454621) (lf 1035927976699183158) (lf 123708011454621) (lf 123708011454621)) (node (lf 110514207752328) (lf 138001460625470) (lf 110514207752328) (lf 110514207752328)) (lf 140754267504828) (lf 7896026202248525037592))) (node (node (node (lf 2483134469) (lf 8486322014807327686684) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1026926275271098432) (lf 26941055131685) (lf 26941055131685)) (node (lf 745501) (lf 91269531746326) (lf 745501) (lf 745501)) (lf 3391789)) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (node (lf 103366241058964) (lf 137997836812296) (lf 103366241058964) (lf 103366241058964)) (node (lf 132506789404901) (lf 15570649130) (lf 132506789404901) (lf 132506789404901)) (lf 3375473)) (node (node (lf 18143888236557) (lf 963869282344288308) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495683) (lf 138004279853088) (lf 13490495683) (lf 13490495683)) (lf 811091) (lf 16643981323)) (node (node (lf 15235080355) (lf 123158187999296) (lf 15235080355) (lf 15235080355)) (node (lf 15839297676) (lf 138003608223824) (lf 15839297676) (lf 15839297676)) (lf 3219847) (lf 136349643374616))) (node (node (node (lf 73735) (lf 8265006121918684200988) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 1026930673317609544) (lf 3288719403) (lf 3288719403)) (node (lf 53332690018385) (lf 765696604954247194) (lf 53332690018385) (lf 53332690018385)) (lf 3277119)) (node (node (lf 10537312389) (lf 900814490588217388) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 1130491477332590612) (lf 12953559213) (lf 12953559213)) (node (lf 16175145161) (lf 15570812990) (lf 16175145161) (lf 16175145161)) (lf 3219847)) (node (node (lf 846764701413228684) (lf 109963377180726) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 56630687899719) (lf 1130514568285077542) (lf 56630687899719) (lf 56630687899719)) (lf 991351) (lf 7084252369413516525592)) (node (node (lf 15369281699) (lf 125358687682646) (lf 15369281699) (lf 15369281699)) (node (lf 101553901350691461298454544) (lf 107761266884616) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260681) (lf 9150485864056349065240))) (node (node (node (lf 352267) (lf 1026906483659063324) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 1026938369899003990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15504023779) (lf 855771895499833376) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 963870386017198226) (lf 7379517383576880857140) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 175926223028272) (lf 1130514567211335702) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856929895) (lf 1900624) (lf 62129856929895) (lf 62129856929895)) (lf 1026906483658555403)) (node (node (lf 35736342732825) (lf 7896107283534492270646) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 1130512369932877872) (lf 48933166964805) (lf 48933166964805)) (lf 2039929) (lf 8486276976612030644248)) (node (node (lf 10847144907794593103878) (lf 15301689444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1605780) (lf 999873890375893000) (lf 1605780) (lf 1605780)) (lf 3195157) (lf 8855446045267516456984)))) (node (node (node (node (lf 1335429) (lf 7084360458003596869660) (lf 1335429) (lf 1335429)) (node (lf 127554490237064) (lf 8855401031261475225664) (lf 127554490237064) (lf 127554490237064)) (node (lf 66526426882121) (lf 87970862596116) (lf 66526426882121) (lf 66526426882121)) (lf 3178789)) (node (node (lf 3288604689) (lf 810742496966901804) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1130488177992351752) (lf 1482805) (lf 1482805)) (node (lf 13208400238163494748198) (lf 11140726822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424613)) (node (node (lf 720660063086346376) (lf 8265006135112823734324) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 1130493677161185312) (lf 14161584323) (lf 14161584323)) (node (lf 202317723713616) (lf 999907975236288582) (lf 202317723713616) (lf 202317723713616)) (lf 12885426187)) (node (node (lf 2617548835) (lf 8486511180285328752694) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1130534361105285182) (lf 1663051) (lf 1663051)) (lf 210014640652350) (lf 8486322012608304431128))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458380) (lf 1080969471202246720) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53332690034775) (lf 10067050518) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 29138736029715) (lf 123156845821996) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512784544503578646) (lf 1130485979237498892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136905372803303) (lf 108863462883376) (lf 136905372803303) (lf 136905372803303)) (lf 3482023)) (node (node (lf 18143888187405) (lf 8855401024664405458996) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 16845668388) (lf 15369543875) (lf 15369543875)) (lf 2056439) (lf 105560230330375)) (node (node (lf 1351717) (lf 131954281152576) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 16846225496) (lf 7449747535) (lf 7449747535)) (lf 3293443) (lf 8412580072309605793816))) (node (node (node (lf 1122313) (lf 8855301932278463594524) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 1080973869248757832) (lf 3154468903) (lf 3154468903)) (node (lf 6510223393) (lf 10335420442) (lf 6510223393) (lf 6510223393)) (lf 3473729)) (node (node (lf 1237015) (lf 1008900880974168108) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 137998642053140) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098570) (lf 13154058308) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408255)) (node (node (lf 1319063) (lf 125356540198966) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 1130534359494672422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974951) (lf 8412417942723020161048)) (node (node (lf 11611185285) (lf 15033172058) (lf 11611185285) (lf 11611185285)) (node (lf 5839151123) (lf 15570370568) (lf 5839151123) (lf 5839151123)) (lf 3195149) (lf 8486466127796380549144))) (node (node (node (lf 9887580933094851559428) (lf 1116978477548650524) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16174686381) (lf 123152416637018) (lf 16174686381) (lf 16174686381)) (node (lf 15504007331) (lf 127554086895648) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 48929945346069) (lf 8412535051706494795828) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197744801) (lf 138004279771158) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584211047) (lf 15972810840) (lf 7584211047) (lf 7584211047)) (lf 11543085063)) (node (node (lf 35736342700049) (lf 8486403093894271664182) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166964745) (lf 138004279984176) (lf 48933166964745) (lf 48933166964745)) (lf 25233924184) (lf 98966247473176)) (node (node (lf 12282290339) (lf 131956831289446) (lf 12282290339) (lf 12282290339)) (node (lf 48934106488855) (lf 90169349013516) (lf 48934106488855) (lf 48934106488855)) (lf 3227927) (lf 8855464059666025971736)))) (node (node (node (node (lf 1597603) (lf 8264952078723155656732) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 105560230543424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53332287234073) (lf 9932767252) (lf 53332287234073) (lf 53332287234073)) (lf 3211559)) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 1130496974085505032) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 131407143526599) (lf 130853024677926) (lf 131407143526599) (lf 131407143526599)) (lf 3408231)) (node (node (lf 1269787) (lf 8855301945472603127860) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 16845635616) (lf 15235342531) (lf 15235342531)) (node (lf 1153054011731837160) (lf 1044957172628963398) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 737287)) (node (node (lf 3422871587) (lf 8855464076158700388406) (lf 3422871587) (lf 3422871587)) (node (lf 12175328519692063694858) (lf 138001997496390) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 17249018049) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 8486466154184659615816) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376054863) (lf 855766398478565398) (lf 6376054863) (lf 6376054863)) (lf 3391797)) (node (node (lf 10182728842672787832836) (lf 131952938975276) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802505322663) (lf 1130494775330652172) (lf 135802505322663) (lf 135802505322663)) (node (lf 15638257865) (lf 130853695766576) (lf 15638257865) (lf 15638257865)) (lf 3375481)) (node (node (lf 88521223397525) (lf 1080962874132348980) (lf 88521223397525) (lf 88521223397525)) (node (lf 13490495621) (lf 1130514568150859812) (lf 13490495621) (lf 13490495621)) (lf 2056419) (lf 1026938369496236043)) (node (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 81372987424776) (lf 6375989319) (lf 6375989319)) (lf 3449251) (lf 9150449835259330035736))) (node (node (node (lf 79791760533807327459983364) (lf 8265042150715703230492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 117654858448982) (lf 7449468967) (lf 7449468967)) (node (lf 140752589668512) (lf 891797394520850458) (lf 140752589668512) (lf 140752589668512)) (lf 3195205)) (node (node (lf 10256777027746147745798) (lf 8486511174787770613804) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362592311) (lf 1130493676490096662) (lf 4362592311) (lf 4362592311)) (node (lf 13355938164155175485482) (lf 13288276038) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 10200743947)) (node (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 127008023044291) (lf 1130512369530224682) (lf 127008023044291) (lf 127008023044291)) (lf 7986798647) (lf 9150287705672744402968)) (node (node (lf 15369281669) (lf 16107044954) (lf 15369281669) (lf 15369281669)) (node (lf 1728659) (lf 855758701897170952) (lf 1728659) (lf 1728659)) (lf 3326221) (lf 1026904284635807768))) (node (node (node (lf 11610988677) (lf 8855446047466539712540) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 1080989262411497562) (lf 1466419) (lf 1466419)) (node (lf 195719848542244) (lf 93469494558756) (lf 195719848542244) (lf 195719848542244)) (lf 3342673)) (node (node (lf 18143619751945) (lf 109963242962996) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151792) (lf 1130494776270176282) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449960551) (lf 7305793463174249873470) (lf 7449960551) (lf 7449960551)) (lf 963869282075574279)) (node (node (lf 10625756967207516209176) (lf 963870381855916086) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 48933703852041) (lf 2056272) (lf 48933703852041) (lf 48933703852041)) (lf 16712122600) (lf 810731501850624024)) (node (node (lf 126456052375714) (lf 136355548954736) (lf 126456052375714) (lf 126456052375714)) (node (lf 103367511405016791359471638) (lf 8191120057635816423436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3408153) (lf 6715389547731715719196))))))
set_option maxRecDepth 524288 in
private def p24005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172c36686cf0bc217d42eb8ad5010a094412b8b6d16ba089c732822b045a2b1c00d8075025604a256ac15f02aa2c8407c809102c22e4c0278e6915aa027c06f83f91716355c5c680710776021a734c15f02aa2c8404881611726013c6ca8ac700d6021c71dc3bb076a0efc71d4e6796da0acc5724dc3824239646f186049b7f004c0438dbf0b5918b6348862c966b2cd46e18b588453069411446618d7a1982337c6510cdd399611e82269cc7388c5ab8e618a3a1432704ce09010d397e04881551631389e050809f15fe05745704ac59c9a0bca11dc12b025e09045624229847608a2706c0f51c192bce713817a955f2bcc5574e5d809e022403a805f1cb738942ec4e59814e037272bc06f043d39562f480871ca70ed41dd83bf173e2c9a728c04f012205ec06e8de30c21383607f8adc848309047064e4f8322118a726c6c30ca916f62de867e965705740b0850d15ea164c57c4af395e62b740828a9495e703f407d8a98955f2bcc59580f9155d1b0e36286c29c9717a40434e49960e05745744e4784562d72720c0531b5607b46fb8b009c7f38fc7208b049c8b0b7c4ad4e418a8614dc0ae82c512b6391472089b49c8b161c2c181550601390e6c7829a9c830b7c5bc4e3f82be2c1271ec5590876166271dcb9f171938e604c80869c6f00940138ac715aa3656055814102511b4e36a86d31b2938d658084d5161935266a48a969c6714a42864e3182c60b1a717c24f04a22d12710c3bf07763882716c0f900b938ae5b08d5716bd38a635e86209c4f1844712c6bd0b99388e1de83c11c432d3c6ab8b4c9c3f01440438ddf01c92e962488ba49c3b0c541d74e1b80d608d403c4b9f9aae2e7a70cc09701262a626f0ca3309ee378270bcd8f0ae537ce2d5816302b237ca6a6c03b1a9936466c88572973b2d3c2488b9c9c2b1b3c2eb4da79b4e09c2709caff161a12446ab8b0a8b8f171c36985989c2334d43494db38a6a36cc3494e0f864a0f9a706c0430105382e36786289bbb37743104e098bc21b342ea4e078072020a702c4f113e9380e2c38e0300d2044c088814c9c07161c700c039007605426ffc3bd07822e722dec0870b7a17aa6fec5e5010d37ee35e866a9bf3014c02a8b4c9bef06541154df5833a07ba1cfc4d508560e7a6f9c5870b06150c29b82c7060e0ba21acc31107f20d626f8c49106ad37be6ab8ba29bdb17dc06e4deb9616355c5864de980ba000406e4de78bae373e36786368b5716ac6e48b870b0e160c0b3816302be056418382e90562080c5738dcf16d537966ef80869b9f37646e7463b8c76021a6f1c6bd0bed378651b84ff1469377e2fb8ddd8d7a17926e7caa300a209540498b1f160a373c07c80a70c77179c0d480dc8b7316e431d4ddb8a2a13544fd4dd980da01bc5804335866a121a6eacdd5166d375e0a28da29bab08bc5ad4dd38d9a17d22d5c5ab166d2b46095812d0106010456845ab8b562daa6e8c0510052024407c8dcd80ba2b660438ad90b9116ae5c38dc916b605640b18167045e16ac04b809b165116ae12d806f1b9a18d42d585e11b9f2b9c5c180510786021a6e6c25b04e214545bf46078d5a181a6e5c159060d2cee59d8a9b06e22cf26e4c1ab0455371e24783589b8b1b3430e4dc3834a08aa6e0c6cd0cd116ce1d98055010e17842f285ab0b6619dc33583c9086e0d526dfc6cf0bc536f6306817c8b5f029c02885ae9b7716ac2e4805c8b5f17842f185e50b5616bc2d9860d0c0617dc0be8123086e037a6dcc5f90d5a188a6dbc0dd00ba36d62fa86cd0b9117be36785ee9b671b5435c4db18b7218926d7c18f08c11a9636886a49b5b189404385b90bd136ae0ce81ec9b5309bc6d3c0871b4b18d456cc6cd0bc11ad604d826f0c6a16ac2f0808707620ecc35a4acb825604b40978ad91596368e02080829b430efc1dd86b5974e355c5d645c18b821ad26c6c54f1b1a165a6cfc343090d367619e83e69a73153c69c464b8a9e15ca2e2c27b0a5106be2e2864a835b06b40d7854a9b3712ec2bc4d8d9b1a1b4a6ccc0e9058d365e19283ae9b2b153c2cc4d938aea364614e8d8f8d8218fe368863e8b7f1b0c2df865505dd36362e386bf0ae9362e2ae834f07f5362619c83e69b0f02d414e4d85816a0fa26c1c5670c0136062cd8d7f899a15ea25bc59b096d35f62a785749af713442bf4d79834e00826bac3db1ae935de2ad85989aeb03441f446478daa191a6b9c3db1ae303241f446418c820bc42df86549adf1b4c36a863c9adb0a0414e4d6b81b60ada300c59f0af9170e2e18600896f12dc2bc4d69899615e26b3c18f08c51a0e36a86829acb35842a5460b8c16358e36286409ac3006c00e84789abf158420a8d5d81b60ff26adc26d02ee0bca6acc59d0af11abe2ca85170da61b543574d5786360e8a6aac0a901a9354e2ce85809aa31874366863497cf0dcc5f34d4f86c615a41b04d4d822a01a20d4c6ad0bf1069e0d381a90a95352e2cf8580881b158c2bf4407881a14ec2034d49955610ac5584d4783c6074c0104d458a82350e168858e9a8315cc23f8d3f8d821a5636886949a7b150469dc4eb0b1d34e62b985971a6f1afc69ac6d50da534ce2a9841b0ae934c62ce857c9a5f15542ba4d2d87ba0f7c010451b84d2146a695c1ab03fd280e6958413082e280a695ca01083a283a1c0c34f0701) (q (ReplayFast.packedGroup 6 0x2cee15882e905662e4422c8b8e966b03e4561c0911577013c03144a18c0a180c35e86cf0bee183c06f817d07e2111c222420185d6008c15882e905be2d2a011c0f90122035c042804f0402000c57f806d1cb217d42fc86cd0d5a17242f384a1010e008c59985d180520172011c091009e01740118025157e09040418b47047e38ba251c025166912862a1853f0a6e388c7108b5716a614440b382cb1696254c1768e4507322d1c5a78e631aae12a2001c0f90122021439e80031606128457e822909462c02250c0f9012202140278197001e174412f8691162a189459d40038e7a128407c8091009e39642fa86cd0b92000c561802500b91cf607c809104a2003a001c04f01f239642fc86ad0c4617d436685c901221cf4007805d04be000c0148abb167707c42478510966b04bc03a4abb96d208a45a1473d81f20244251c257001d0806100858702d602140a784a1809e03e42508e590bea1b342e485f90d5a188c07c8091009e003c02e825104ae097c0018029166a07c4732848f0a222da2250c0f901220214007825104ae2c0c7328b008403021409580f9009e2bfc03680a71b8502162a1853702ba057c0b08155010a2aec10084a10596397c5a58b531632128c59d8b45044e08ac116801b003e04a41d1812b169e01c439e82ed12a62d1c7368e650d5a2afc2ed80748e7b03e42518e5f02f639443098e270d5a2b4c2ed8d9500ea2afa250cabb02aa05840ae8dc9167a1cf41ac84a08e7b14dc2c1854100de01c458d8b611c56355c1fc840f08c22d8c229873c89432cf46e48201157605540b0815f02ba013c6e38b5d1636024407c84a1010e17946dd86bd000237b2250cdc9163614dc2c1854104c22da428884a108c22d8c2078dcd16bd36ee55d81551b922c6c07c80911b75371e55d81551b8e03e458f4dc79b8e080455d815f009e37440008e3701ba09646f24df784b2093c5b64dd1967a2aec0aa816102be057402785370b0615046e38dbb010e096412d8b21172e14442508461171e103c5c58dcd88a60fe44e64dbb809e36ea6e3c15516f7024459fc09516512cf60b08b82840305841008b828baf12842884201957602140aa815f009e080472f8b4b163203e471084a316762d14113822b045a006c00f8129074604ac5a78071167a1b3c2eb8075157e39945a382ed04a636a259ec5e30c1e021c16e817a967702142518e211576055458c80f902be2d2c72f804f00de09646e644a3804a009c55f8d9515a50806100835987860efc6d08b7b0a21080655d815502be013c1ac86690d9a1724100802909462cec59044a3840200a41ac86690d9a17246e48abb02aa013c2518b1b1677024471644a386b219ac35e85e502aa01bc59d420186b219ac35e85e51b9205540af8b5b040201bc59d8b38840337245ad82b1023e38fc2c18585034607fc100820509462df426a8e33170d2cee0278259163e02440434af785da09ca251c53f0a6e160c2c28d571c66128a1accabb06b22bdc59d820517092cee0278057167e355c1d18b3d06120c541fc8b3b06a92bde55d804f02be0ac41ac8b2b1b922bdc5ad4b2b971a355c1d18b8b003e0c241fc8dc703fd2bde0378abb02aa09646e88b1e86b3372408f8e3f06b213545ad435985622aec0278af71656123c1ac8b8716f712845bd4b2b83fe14440d18b4295ef01c46e48abb02aa057c595851100e23724027848f06b212845c58b2515ee2d7a595cb9716622da457bc2591ba12b361b8835695770574573470995ee127624e8510810b05540b0815f02ba013c0428abb15ba2ba457a809104ba2b543848e6b010e179435e86211b5607b46fb8ae28e1305740af8abb15d209740aa8add012202142a1853703ce0b2c02785870b060c0c57282ed0e122caa55dc15500ae39c455d80911c322c7255dc08502aa05840ae804f159a09740078e0d01f22b3c5968d95157601ac6db86250d2239526dbcdab03da37dc58d400f809e1744348862503da003c0018db69ce302140aa8161009e2b3412e8e731ce22cb407c85d10d2218946d581ed1bd337dc5b245d1809e17442fd8de89ce72b3412e808502aa013c0488089157636547328acf163603d404f8dab1b720372738cacd04ba02140278e710d5a179c31181ed03e6002c24780870a220f0c6d04e71959a02147388e6d1ce537766ee81f29ce705542c98b31165e1432738c08502ba057c2a1853703ce0b2c4a94acd810a057c0aa8161009e38dc5908b93012203e402e85c90b9a1b3435e85f50c220374071809d08762b32597cb2f0a3a2cc2737cb271aae2c92736c6130bf2013c07c80dd01c6027421b8acd825204ac0be464f8d5a193a042c08502aa057c0ae804f0b0e160c56e8ae90122097456683031cce0bb438b8b2b82ba055456e815f15d20bb40b08af515aa021c2f086cd0c6a09cc2898b2a959b05740b08af515aa057c574825d02aa2b74048804f1cd6021c2f086cd0baa39b455b80251cde383456680ab025204ac03b4e6f82ba39b455b802502c22bd456a815f15d209740aa8add0122013c7358dcc9b7736ec2f04e6d82ba058457a8ad502be2ba412e815515ba02440278e6b010e178436685c91b2a2b3401380ff00b939ae037806b15c639a67328ab695ab0eec1df8aef1aae2bb2042c15502be013c1598e371642024407c805d0b92) (ReplayFast.packedGroup 6 0x39845894aaf965e2c72334c0230a1a144c288806302ae16bc3268b7709362dbc5b9845306ea0f3a326c5110a7e14dc2c18e61095211845d88d5708a62eac21589d6800716cc0118511091e018c0ab81630b5e000c0278e4916422d845c9806d012238ec32e45b38046143403181630b660974128825716ba04945b645b3804614340318163169609641298b45168e049613b82268047018c0b180230247048c12f82611695048e5ab825d172d008e326806302ae16bc042804f02462d5c58a8b311776368403680870bc21b342e4812516d208ac0d28b43004604145dc43a184f60c0a092c085162a01b40278da1010e178c36786290c06067410f822d15960484092801108562eb46ab83a3174e0c545cd83710b662eca091c64d0b5e048c5a983a1077a0f042eacdef17510e861d08b65033a0214588806d009e021c2f185e50d9e1af4314866b044613545d48d5707462e8c18483150922128e5668b9887430214588806d009e08ac00f8195034a0e8c5a08ba900520ef432e8087091e12442f08ba30d9a128a091c64d00c6058c1d081230baa19a42c98b4a8cd319a40b1859316c119a61e1804f00da021c2f086cd0c6a058c32e859316ba2db4113822d09ee09c22eac06302c602142c98b068247160c2c3806302c6055c1d0830307860214037812315fe2c1c57d8b03033a0bb456943a187861934042804f074238fc57f85d51bb22c0471a808709aa355c1d185e51c262c2c18483150d7a2c243358acc8bab0214027822b1cca007c0ca8ab900d60094043865d0bc2123c24886cd1616128e2e48aae8743018c0ab81630742164c59043a187861934027806d010e048c2f086cd0baa018c0b1859300da2d741138e65045a128c56341238c9a018c0b181570786013c03680870bc61b3c301867302460e8c1848d570bca1af433583a116322ca459283751be10e86031815702c60f0c027806d010e178c36786030ce6048c6ab85e10d9a19dc2c98b8f1716114c1ba83c8824701b41e183a10b262e3421584d502451936031815716f50e8659384d508562772031c5af000602140278adb15c22bd4036806315aa0e84571822b003e193457c825f0cd2197404980891cd22b92334c5370a82123c2488aed08120da2326c003010a2b6c2d78af507422b8c570822715aa018c036804f0a221434247864d0cba094413b8ae48cbb36b40f743a1800616bc57a8ad515c2018c0428adb00da013c12b83a115f2144424781ef0c4a1a442f480870c9b025457843a180062b8412b85af15ea2b540428adb00da013c3268aef085613542c98ae902b22b7404880870bc61b3c301867302470e840088131024519360278d5707462bb4184831509222bac015837106ae174633486cd0cba0caa2d7c00302ca2b9a031c195033a08ac57140038a8614dc06b8003169216bc32682db059617440318b82966b164c5b4461d877a0f0473745d18566174412e80850476390430e86cd0c6a164c58a850d0a262cd4581809304e52cd628680850a3a2c4a326c64d16f12b4e12f804f0126021c2f085e50d9a1af431a862104e607bc28984ef091e378239ec2510a221434247851303de3544139464d8006056458f45f584562c6a2d7c003010a17d42fc85af160e056457d45f982b6059c59045af81ae000c2fa85f905d62d242d7873d15a6094412b825f0c9a399a569cb6100da013c5c78095076a021c2f085e30bca1b3436786bd0b9219cc31081ef091e14445cb84911716355c5c6842b073a0c240028aaf86c60dac03046bb8da21aec29a473d96c2013c39e81ed0c4a1a442fd8e5901fa2e4239ec25104ae097c5b6864d96ba19345cb45af9692000c0ac82e9056216bc128825704be2c7458d8b310c9b089c13b850c8b5f013c06b80570b5d17e65c98159165917d65a4800301ae02142a1853705b60b2c722806304761744159825d009e17d4348862503e6123c27f8511177517d602785fb1cb203f45da45d18566097406b804f00ae056c2d7caaf1cb217e435686231b6d08ee588815b15f5018e1598953086a035c29b8541087a10244a8400f85be254a001c00f1692160c00182b105d2161c0b5830702ce03e40488085009e2c145c180a700c62cdc01185c90d9a17d406f83f51701018e0428b0500da03e4048804f045208ec5ad85af04ae021c1da83bb077e2e7c5be4023809e1742007c02301f20244042804f00c6193439e800f160e2db40538e591ca217d4095812f0d9a2cec56385c900be09040148b38801f018c32680f901220974007464d80c605ac06b808502d2008c07c8091009e2bfc5a580a71cb22cd472885f7157e04ac09686bd15a619346d18b89168a0b9612c82e480c7018c5a44b89845a013c732823f168e2ccc129802904de01747128638966b021457f80f90122013c250c12f0403029c03684a10241018e1598b78804703e404880d7010a013c175802305620ba410082b3160e01b459a8b3b171e370c012802900562b1c59c8b8904820e947338b8d04a20ec456c80629b87021458380a702d6035c0b480f90122013c2c1805f0b921b342fa80df07e236ee231844496c306540ce8e4696772e3c1bf8b90966b021415882e905662c1c05380f90122013c0958b3b02fa184435e85cd0bee2cd406f836b07e22e441fb837d17162e2459ec31306c1))) (q (ReplayFast.packedGroup 6 0x89c115814f045a06542ea85f9169a2b8458c8abf16660c44053812f005e022c00984a100e917e61598aed15ba2adc248808b0cb9175600185d5153a08445aa45d592b217541088ba48bab000c5548a9315321244097882e8b5f14dc29f84ad0946175410885f916a9103e2a185370e120b2c31c861d156216bc108840f044d1c2629b85870a86160c0ab816505860c0457a800e8d6b0b2c5758aee8bab1ad456844a380061c2454f440f881e128c588440f8a6e14fc2568b550a8214dc2078429131e25fc5d285d5174d2ac60018ab50b262ac2589ce6516152c4613a800e894312842ec4b0b8b0a0eaa57cce0900f1128e21584a305662d4a575c2b312b12a9641382df106917e61598aed15f22bc42fc470980062a7454a87091569187630e8aa495a314fc29b8b5f095a2bac214898e954b150c29b82cb00062a7454a8aa51a922b42563cbbb0b062b1a30ecb0b09aa164c30e4b0b977608445854ac788c22b1c5d9473d89aa1cf2563c593158d2c2e2c98bbc9613026432e4ae980062a6404c8aac84b32ba412c825716952ba65748b5c96072a941088b9495eb10ac5c145f38d5a17ca0bdc2ed02f52bc65788af884e737dc1398b5895e313545714aeb96d212445a24ae984ba2d1256dcdc10b912b562c3858315a60bfc0074ad38a8614dc161400f801e26b2568c2b312a519ce04386730bc52b366ee80869597095c6d54abf968a399455f4ac796622af622989d68ce71b3c339839c93ef021c6ef80de80c7160c2c280628cef19dc1e4473d8e7a13dc4fd473d9c0a27da384c2b30d6b13544ad46398a7e14dc31c466b86f60f22334c2ed13690f2e28a83ca8c731434288851d095118765a98bbb0a7e14dc5d184ad0bf312444fa45f7804a01e22fac04f06ea0d5a2f5c22b003e0e8a2eacbbb07f22be22d7cb5d166a2d92001c5af0baa056c0ac8003012a2e3c5d98593175d17862c98ba88bab2dec00145cd9b922d6a2c8c5eb010d128e57a842b15dd128635e85b0893b38ac2158b64873f16140418019008a0d661d183a68613021c2f086cd0b920182011c04f01f2037a001c0030046088e1048b84844338fc71a8b148343389433d408589aa0e7a011cb6b0006160c2c2802300c7143424e85288047008c04280031b92376402785ab04e6018c0d080031b9216ac1398023010a376402785870b062e1c11080870446179458d83030d7a26d433584d5094108861de82208447056c5c38593170506860018dc90b5609cc01180851bb2013c0d08b151662055c0ad8af91776029c6d080870bc6179436786bd0c0619ac093842b175a355c1d18ba706120c541fc835506e22e6a0d0c04f010a000c01185ab1b9209cc1ac8dd90342088c26a8221010e179435e866b09430884027859309fe12840ad8b271aae0e8c5928309062a0d5c1b88b228943013c5d48d5707462e8c18483150945088630e83c3044106866ec8e3f0342088e58d815b0b262d920d0c5910b260e7c0d086290d9e178c043861d04430f040ad85d48343160c2c28223044206840cc826913f6148426684c313fa35044f7439f885227721accdc91bb2018e2fc8b21160e2e5c5ae8b9302ae38ec5748087014e178c3678673073e38ec04385e50d7a19ac5c68b2b1aae0ac45c583f91c3d008e00180230a1a16ac0318023000614342d585830b0e05ac18183590942372413980851bb2013c2e686b51765173604280031b92376402784fd1b51128613489b50a1a13c45c343598b06161c0b58003004614342d58303136e018e1768b78804705ac0018dc90b0e160c2c280230b5e16ac290830304e6018c1028244840337fc5d383b91759018e1ac8513010a000c6e48dd90b9a17d41008025094208c40318b07167604bc72e44a1810a05940018dc9009e2c042508ae28b9b013c014805d0b9a1af431c827115ee08bc5ae42018006021402785f502ca17dc56f8afd157a2b4410045f7840a000a2fac205168116ce2f0808686b30d640b28b828b5f000c24e8b8486b303e4573406385da22ba011c00306b2144c04280031b92376402785830b0a008c2d5852104e637241028062804702140018dc91bb2013c0118273010e1784366863515ee2de2139cdf704a62d72031c0871b4e1784366863515ee2d741178b388047000c0b1816b1b92161c2c1830705d20ac4011824f16b5008e04280031b92376402780870bca1af42fb870901f239645824003810a013c2d7806302c6055c011850d0a2616cc0018aff16322d2c5a98e2100da024404385e10d9a18d41398af7168d09ce00180231cc22d52001c5b300461444247806302ae16bc042804f000609cc5888b2d00da02443348aaf16ea0bb439e8195033a17d2557c5110a7e14dc73084a9175e355c1d88ba88cd3021c2f286bd0c4219746fa8de88beb08ac5b242738b66008c288848f00c6055c042804f04e62bec04885f50c9a08ac00f8195074619740388b0c8c9b3764580819d0cb917d61dd83bf1bd509ce2d980230a22123c0318157009e01b413985f5167e394c32e45f5832a06742fa4273812201b400185b300461434289806302ae16bc027864d155e19a404382ed1b4a09ca557c51107760efc55782ed0e7a06540ce822b1c552abe5bb849b16dd19a60428023158e01b4031815709da143455785b3009e16f43344ac79606) (q (ReplayFast.packedGroup 6 0xf2232ec30b06a9196e70a860e8cb306841e4465185920172326c45902f919262d98dbc8c8b17cc250463986260da2319ce2500c118c6189836286af12dc31e424786160d5a121c2470b1a090a317c0af1b1105260a48082843f04b4013821e8c53179405f43198bc60bc218bc319062e152a312c59b0b010b262e58e1500ed0b06160853d059118860358af88c3b014c32e461b812a19aa30cc25315ed17d61d985f48bef01ac2fb461386fe2f9a030c04f00c10176027805c80bf013c02f41ed80a607b203cc06b00f1049e036812686af01541ab407580d601d21aac05506a907c602981f083e7014c0f940e580a2039206fc05101bd038602880e081c7014407140dd80a203721cec071073901de03580768c131b1435046038d8a19222fdc6c50d2d17e6368862e8be31b44304449d8d7a12722f4c6bd0d0d179e35e861a8bcb1af42f845b38d9a16ca1cdc6cd0735178e32d86588bc3196c32245d78cb618ca2eac6b70d51173635b86a28b771adc33845b78d6e1a6225bc6d5096d16d636a869c8b63194434545af8ca219fa2d6c6510ccd0f6635683d88b531ab434745358d5a1a22290c6ad0c25103e367840e8a3b1b3c32f45098d9e186225bc6b90a6910ce346843287b31a041ec40138b76004a251c5b7002512862da8012893b16c4009440f8b5a004a1cdc5a90025087e048804f043d0e660298aca865b15942be43058b3635a217ec563096d09ce18d83608007000c556425980062aa211dc003154d08a6273858e843f2bcc02e420d8d6e18c2100c5a10a5107d61678244833b16740cac5650af105a616782fe8247373c31441218b4a02ce1678d3a810b13ac1d34063860a162c17e400f96fa018c0aa8b7900c602140438071023e150c29b815d058a38fc2c1858705fe003c1cc80b31b92080c139812104e62dac58f8051012e0bb46ea8da8824301c40ae8add15ca048c17681208167018c2a1853702ba0b142c180850b0e0bfc0598b6b163e0bb44a6412382ba2b745728adf012e0bb46d4822d045e089c57141219b92015439b8aed0bae2bc2042c003010a081c551408580c6055404240b382422b9a043c003154502160018b031626018c042820d0b0e160c180806302ba150c29b82cb04b22df429f8543036a003c0ae80b3023e38fc2c2807107320e6c5ad8ae702420eac1d38d9500722d240ce8dab0c4a1a442f485b7010e03c4034832d004202740098123159e00cc58b41239c722dfa043c5e90bf6021c06e809f159e026456b412185662d22059c05100a62b82042c11f1c7e05740018a9d15562a6454a805304ba01c41598085156a0ef426a8a9f044e08a4732822d15362a4c045802f15f10216038805300062ab457483b1010e179435e8621010a07d40ca819d04562a7a042c003091e142428e8ab280c72c1404280b31b92161c2c281210246018c101824516fa056c5b58b83085622d41178b3680c704840598dc900c6000c5508aab0b06161455a85250401048e2e680b28243088c059408596f2160c2c38085060602cc2c2812116e22c9c17689b500c62eb427884ff136e26cc25c85208243087c05980850b06161c18181691b921614090823b040609140918b0b0b0e161470383a7029a0e7e1c381ef819201a2091c5870b0a091458585851c0e0e9c19c85370b061504701840b1b750486090812316ea2cb417681ee8477161401c803f0759087e059808500c505a66e480031542018c0b440858166000c10f823b0166081c6e48003156a021454f423b8166143428e82070443000c559421f840e2aaa059cb0516f202cc5be420180062a7c6ed8aac83df26b44da842b09aa2eea059c0b308522b520c0c05303dd05a60018ab5153e2a6426a8668824b179c04341218b0611845ac8b1b16ca2d8c176842b08a62862059c121160e2c3457f807100a609740598221162a08a47328227077a2bf455c822d005e2be40458593047502ce57f825d00a62c340388511161e123c1d880b31cca08ac55c8195024902ce5868b0f07621444247863915fe000c54b85430a7e15040c0808f01322ae457d803902d2055c059418184ba014c326412182420802059c181028a01a410680b306b606d40104169873e1432092c08f0cb904865be8b130a8614dc38482cb0242128c29f85370b061614108851f094a2d9c39e8bbc824710ac2c98ac6824339845d5850d024a150c29b840f05961444247850d024601b412c816902b62c2c24e821f15c22d4458c8051014e0ec404c80870bc61b3c301812102560e7e13b839e843f056c10f82b315cd087e0ce80530a22123c2c2895b12a607d41d383990c4a188418980450d221af42f4862b010e087c574822d070e0e7c0348d7306c112760ad806d16c62c6c5a28ae30762026402982b3159905a62a18537081e0b2c09180030b0a15040b48b0b093a003c6a483a7070e0c4c2048360893b14340c18279073d103e286812502ca055c091834900da0964569840f09422d4c0ce849c8943055c2c3858308560c04007449d80a605940ab8511091e2abc5968b09175d103e2c1846116c62c6c24e8abd16c9048e091820180062c0a091c5370c7214fc256854302462d3c5d68b9d0d6a18e45d681650bc1048e31c81230a6e14fc25682011bf201b42c385430e120b2c207815b170e16bc10e82291cca) (ReplayFast.packedGroup 6 0x21426e8c1750eb5373e21d8a5a9b9b05bc6e346b7868a1ada348c54f0d212ade1678ab69b8f0b7c5724dc3803608aa6dec59d0b1d0f861f080209b77098c1794ac5958a15d26dcc5a108b536de0b58ace9b6b09dc1264bb58ab60b7c2cb4b6988d615445b443418aa22ed41a04dad9b4a34a669486d889670cec2594dab8c8235b2355c54f0d561a9a5c8c4b1172136962ab84f70b29295627884ff14a9368625586c094cf10f45334d958b421182369c6d30ae936361a7849289bf11ac27f84de96db09d41264a5796da295a6b5c4b5091135a62788d8c9aa3178414e4b7196e234ba6a4c5e11ad934a6361864a95eb13dc57a4d1f84f22eba68cc6c10c9533f60ec848c99d305c43db460b8c160a8234cc69909b5045e033811699471fe41a787d898a713fc4a44633812a18ca03ac08b00e92e362ab8b8c800b02540024c17805e386a5f8c08f00ed2fb62718528843f03fc10f4619812e186255cc2cd15712c3616f8d768bef02242fb4b0180da01c4586806f0bd62c02374c59d0659175e035806f0de61ba42eb86ee847306fc11c46ab8d8615ca2ebc69d037e175c3554be789a2352a5dec5590b292ee629d8578976b1a642ba4bb38a920b1a26acce919fa13546574b898ada15ac1b24b6d89ee13c4529461396da2fb43098bf096db2e245b640e39b72038a5d8c47700412ebe2d18524975b126c1b14bab835608925bbc2d70b422dda02ec02700b92ea60d181fe9597119456684f715952cce284861e808b011404145d186f200c41d9830b175217445994ba986f200c404784150a3b0cac28e83c8974f00fc1c58068964715442328b230ae52da65b48572965f124459745e78bb2179c0e34ba5816a1b525d1c61f03d92e7e09c817c95f336c40c0462d9cae18b457c4b9d87f2037a5cdc26905e52e661a18487172f15141f64b938b120eba5c8c46f090d0f362de83cc971f065c0f64b8d89ee124a5c5c4f705be2bd203cce5b00f12e261bb83751a452e160df82a1160a12125bfc37519d52df61bf8cdc96f71b4c32546378a1218da5bcc2351b4d2dde272858e96eb15545b9ce171ad92dc63608b6f8c7e35b25b6cd1906fe34725b5c57116d312dc35f40098cda37ec0d48dfd0012037a5b3c46f091112ae31f82a0894f12ac29c84a696cb14cc29683fa96c7153c2ca4b6189d602041d74b37832e2cda5afc63f05352d76232847c96b706fc24246298c5201da5accbd116af0dd41bd8cd296ab159c58a435786ae0a6a5a9cb0508f92d465508acc969f0b6c1654b4d97aa03ec5e04b4b81e62f025a3cb4701f203fc60a4b47982e03d46144b459946347c2488d2896870b7c6bb8b4185de2cfe2f186dc959f0b5c5674b3b8c7e0a7259cc46f095100162e7866d06ea0d54002805e966f094430e4b358a8a15240da4b3386160dbc1aa4b31832e2cbe12f81808c670f24319867a807300e40344b2d8032007c33acd2d07d50e761ce832b0cc219d2595c0511c95149e191854a8a47148c2c4852696530d1c023848a964f1a8c2bb4b25872e135a591c6c10d2a11f2590c3db0ada152a58fc46708f92c762b684088a572c742db847f0a5614c42b98d8f053d2c7632186c7053e14b42b944b388de12ca54eca9d05392a9e2788467154e135a58dc28f018e0ab21a0c4ef08d6135a124c2d709d60204124433186620d040104b1985be0bc2359c5fb0d652c5e2b18b158b3e15ea589c46708fe2a86550869a9623075415744b38966121a587c23517f52c2e1888dbe961307742444b0788fe2c162db864296071b042b94aff850202ec14e456188ce11fa15bc5611ad506be2aa82b70aea06bc3654abf859e2afa57ec33d0c9d2bee16f8c5281bb36d406e41b3836206cc2a54af980de093c725466b862619aa57bc0a713ed2bd62ab859695e700f403446d38da61afa578c48515df34fc2b94aed88ce120a575c69909b12ba628c8ae78b821b1a572c6a31a5d2b8e232846b13392b861ed840a8d131a241aa4adf8bb601da569c02f15a518a631485d895bb00d405f405d8126017256dc54907d12b5e20785ca93ef01444fb4ad588ea15ac2a54123849e09bc0918e5695a708d403c8de704e12b462b3857c959f02040a94acd88ca11fa565c495158f16d43494abf84ea0c1a55ec1d5054d2ae606682a8956f167c2c74ab589e2165a559c3e7156315142434aaf8b3619a2556c3e7155714ec2be4aa98a760f9a553c47d0bf61a9a551c08104992a862f0829a953f0ce41f74a9d8a6211f254dc06b00de08da54cc4c1090d2a5e2b682c4952b0f6c1f54a938b4a116a39ec5a10b1d1c262d084628dab0f6c1f446d186860fba367c33b07dd1b360c6845c8d8b0d0c24544db89e2136a180c18f06011af62b680e908111ae603383948cf3168c13d83068a3b147433c46ad8d5a0a7235bc0cf07d91ad6239847100411ab629685748d5301c403784da8d473934178423784d208da2ebc5d704711a861a183e68d3b01c4037868e8d331b0c353469784ea0bfa348c6c30ae91a3e23384dc8d1b16341d3468b9c3a0e8a344cadb00bd196e27583ac80eb01d432d817c8d0f0c4c20183608d0311e42a5431f863e0c742a542fb85aa0a9a17cc2fb05f2163a327c3db07cd0b9632782e48cff0ce4034467185160a9a335c38506c519a6271858e8ccf0f6c6c4465f88b2)))) (q (q (ReplayFast.packedGroup 6 0x607c800506ea06a4011801100021a2257bc06d15ed3bd601d8068957b0b4c55e4ef3869e337a243c4871c660cc2778c2d30b1d3bbe16b8d3a8d471a8c2b94d938176364a584c46f161103d66108bd501ea30da776c34309c2168428f84af0a2139ee73d84e1098638cc1a18335090e15141f680c500413bae0758ee986c6102a732c56b03f6399219ac471066939ee27083471cf52d2e21a845e968f2d1c5e38b4b177d31fe19b8b2c961f32945878c7e894f0b7c44f44a5894a129a773c2db1a712fc60188bf09dcb0c540104ee3813e037a770c3a3001d3b7e163816305851906320829a9dbb15ac6d5854a9d9b3b344dc4edb93d610ec4ea4c7386260a3a3e0c7c118e502c616380b10a950a3e146828f004136ae1488daa9db3059408e4dab8526008248ecdab12393b5e678859319913b566968021018a0fa2769c08107553b462a482c29d9f0b7c4a842ed999632ec1768c689d333a643ee843d0fa53b3616f895e8c07180c36c40ad815a02bc2a54d29850225525b1cd2916c51abe27886ae9d9705ac2314e27837e389a345c68b07553b2676488cb08461da2764c41708361d9a1abc55506ad3b1e1e88d84894b15a42524405881605942024ec592d61eec06d8a1486b30ce46c483ef07ba3b142c483589d8b118c0a283a30751137610e84dc9d87167456844dd872e1372760c31306c93afe23384d687fb15641fe4d5d887a357275ec0db186d3aee21a8b0c9d733ab41534eb785be0bba574c4f115d235f26aec3d31ab93ad61928b229b1b13bc6c6494b91d206fc4a543058ace0c12750c2690b2d366e2b1859d1b35379621a8de49d031fa420d8a649ce3104c21087d49c7b15a42a58bb188ea2ec25a7c4e306720e9a23bc4771d010ff63418d3507a610f41fe859901ae2d3a6fcc3251ce11b4e6948d868d23153c36945c589c61712321c5a31bf1120e71e86910db10d5e0df835707a206fc140829b0c8616dc707848295432a84576445784d2146c22b82f29ac717ec6b182a1053602d42988ea107d93ace1ee83e89d63104c21087d09d5f0ccc1f64ead839a076c010435b8ad607ec23a835b095136662b68d989d57138c1d74ea98136048a316c24f0c5934fe04d851504aa369a5b5c55516d516a62b88d3f0ac1110609285a908810d5e14083569d4f10f45864b15899a2c52752c6010a7635c2751c3250c9d3a8619284829d3f10e421d8a609adf2c346b785269d3b0c947294e9b86660f9a74cc43908761f4274bc46709b13a561408b13837e2c4a749c42d122917fe31f85fe9d23034454f4e8f8672394a190c32107453a3658284829d1702c40774e89872e0e9a733c4f11cd538de7338e369abf0e5c19283a6886f0f4c21b8d5e9d0f13c45da4e8584d21462741c4f104d239aa54cc4e115313a060fc84a88c57066424e862b1cad39fe270848c9cfb13c428b4e7b898639e60ef848c95d72bac2b94d278502155415a4d239a4631e42298d26894f0d842534e7788e6073c2454d0d8aaa154c4784ab187ce162455849319a1a1e0420d89309a1b1084209877c94c705640a647e78fce105453147c18842104c20e87c098e731cc20d8423147531ce3e284170fa531be6378d0d08b231ca637c451089e31ba638cc711a16114c6874e758aaa154c4b14e738aa615544c04d8789e22d8a5a0c3d10a66361a2cbcb410b2d2ef621e8bbc9ce30f441f34e6f89e21b0435f86a51a6a136c2138b629cdb10f45b14e6b95d2192a734c4f70a2d399e32586bf1a6a109c7094e6586c212a2731c4e70965165621e85949b0f361c1f64e6187b61a8258bc4bd162d397e25e840c9cbb381c1c84e5b9646239a72cc34f1719386e1e3855709ee10ec3574b5f8a9e2d7a6c7cd8f05412d7e3258d410d8214c45af452b837e14ac05a8e1b1cab0c941f74e1b837e2bc45ad852d154129de53b84311c3529de53b842f10f9394e06483ee9ca322ac57f87709c9b267457f87f49b9f10e46e74e4b85be38f253dc0bb02de1b7249cc3a507dd21de43b8a7b085e220243bc42d086221da40fc07d068a0eba40ec81d103e10bc49c481d885a10c440e4e49943610b45114e47909a10b44274e459a5a0f9a721c43d14c9390620b8a649c770c945774e399a7e15c271bc6ab1bcd38d605a8d6c9c6711cc0e78488895f138423784af090d38be2b4854a9c5b37dc5764e2b864a02d41f64e27960e0a8259bc097166d115616f844d08aa11241788b3f1aed113616f8d2f1b8e1afc2268d351aed388e0258e21808e0fb22e2c5a30b89347e2728d1e8b7f16fc2b94e1d89da098c2924aef95de2c7a6f7c2631bdd386e21688729c331b5c709c4ff0aae16525b5c28116d538361a784170aea1b1c2e684929c1311942a88d409c0b0a042af84b69c0711ac27f8d8c9bff13b46dd85249bf309ec17f4df7960a0a826fac4c30a5137c62b582c69bc337846974d7f8b3635fa5d7c27b175d37be0b582f29aff159c6bf4ded8aa215ca6f5c4ed0a4937a60df852785020a6a190c3210a4d379e23584ff09ad37960b58d94895b07ec256429f960a0a7a6d5c4ff12351b7616f8daa86470c8c23c431986321b726f0c2811c85377e1ee83a29bbb105c3e34ddb853a0a044ab4dd982ea05bc3f44b6d859e2db26eac5770d8218fc14e828112b536866d085749b1f363c2bb4ce999d2) (q (ReplayFast.packedGroup 6 0x12445f1825f07820c442fa8cbb013618725f1c197165e189c337849100d601c46058ce719d6091c1d28cd68beb124459886270cde17d45ea821119e92de60468b78976714ec5d94be196b22f8c1bb837306de2f825accb5919b93e8e29c85470a7e38ca7d0c0cf018a2ec27cfc4e706760e9a6e8cdd102e205e442a4dd19ba21eea7cec0cd0da913ee13284fb0a313e6e1748cce977313445dc8d889f330d0c729463981b62f1a1c9c3950c720e4a7cbc4d11aa50cc626483309f2b0cbc1f34f9388de1b127c2c36d097533f619d84c919f93af62648f84997f07ec1604cb18ac615f206cc0d91b7d303e20d8ebc95230f745e08eae895f0d0c25744bb88ca124a206c4bb08192a3e0df8b50846332c46078231197d2a365468a8f09fe2a42546c4f109ee2a3207cc0f917993e462328da51e0e2e327c7c4f70d6538be2378e2e9f1b2bd423286d70d2a383c23e4f8b81b617fa7c4c4c70afd39ae27b8e6a9e4300c41958f2100ed3d060df86950c7e3d0423f4f8780a2013c0854295955635c20d6c1ad052900061d980009ac32f0423c8d61002e03527c2c33b091901ce0398231161d0c7e18f83609f0713c474b4f3f877e11441f983551e7e10927c0c9bf02f226a2585c071161536660fb8d9887c302bc1f04f7f819a3dde1f48f5d8a920f741ef8f5c9cf31ad40f08f768bff02ec08385ff1ad938ce18f8364824314dc090473d89c61cf26dac4e503ae36d2243c3db07ba3992198c4871c661ad41988e788a53168c27282790a5130561a283ec964f05bc5934bc78aee041c2e186c88237011c01e811a9783007400c80d485ff16242c682fe977f0b1477f4a5d94ba10ec53a41039d3e29e207ac0f5177e30540818bc0977f03f407b8bbe858b14ec2a482c48603169416883008d6711943594b4d969a2f1a7bec2811b253dee27785169ef30cf41f5854515313dde274848a9b4f025c6d34f758b120e9a769c4eb1da535ae27481d91ad53dce1da85b29ecb1e2416f879c9a2b00ac1bd8d14801b0dd468a4009876603ec1b983f7001200347b2400981f60dcc1fb8008848f0ecc1b6824697d30c4c5f44f71856607b232fc3b30cbd3dbe048810500bd00260048354965b0c4c59645b18bfa16c4212465d86da1972138c51504e13db612985b29a2b02540304be9870a2eb25f1cbe917c60dd468a4be986da0dc45f4424589ca09dc1224f6b93620b7c4ab4f6993660b7c4ac44a7894e22ba614cba904352f1e6348bc701fa30a27b3c0ed163918ee04f863a9ecb27dc0048f6380220d520c3c18708b93d8616f89549ebf0b7c4a74f5d9d5a0aaa7adc3db1c5d3d660fd82189613139c5844f578136048a59fcb3f161903e663180f918613d562b3857e96170ee45854ef989c23be2097c12f02f91a5e16786969ea713445e14b9786862e5c3624d51963e2bbc34d852d1aa138e671c8b1e9c8f391c7a8c9d7086220ea723c42f085a20f2553c3af07560c941cb8aa69433391c218842f14313d3e19c83ae9e9b032456741d188e607443624f4b86862d82122c2d303aa09127a4c28501720a727a3c3971d7d3d160f38212952f056454b40e1813e03820cfc197033e0a6a7a1c5551c2e149a7a0c53105353cfe6e086849b6736cc23e4f3d832e09440c04023812a008a351c5550d450b2e2b582ca95d711ac2778aea9e77098c2db4f39896a11bc6cfc4e71b3d12260ec84e909112f0e2b3857a838b013c0e2463785060a720e2c05100aa2f0a0ccc093049e0664014822f04de18dc0e24f3787b615b4074840a862b3b8418a800e8d7b0f6c35e4f358a9e2bba799c6d51e6301241f34f2f89e21362796c1231d2d0f2e1db83ca9da3187c70a8688891b139c24641f384ba07ca23bc3e70a763b4223ac56908ee11d4010459181321642795c53307fd2cfe59f8b188bcf00bc11a85e70d113ca6014805e969b2d3408280f9186d3c9e00d80d4814f029c06f40ad815a0352792c3f708493c8e012805e97eb01bc0368bf48247066411781229b5301bc127822f1b510a7e14f8b5a9e4316b42ef4f1f8ace35ea78ec87b0eb205e44294c718b3a118a326c0990c9931be6378c708483090411e81b49e37055c0a64d558076355218dc31b06d11ec621d87b102f205d43a947b18f6205c4425465f86e6197a6b5c46f1ad53c66028805305713c5e01c821283eb13940fa4f15815203ba789c18b05a219e2788c5650afd120e209848295cb1084572447588ea0d7c254453d8a9214f420446b38a2e1acc23e4f0f898e352a786cd391cd62b2e16d8aca9e170b9c0314f0985b6079c1614f078b9a1b6a338c2cd0ce1175617185d49e0b09ec16785a305fe0b6c69c84ed1a3d05a613d85a302d13be613d85a31be93b9e2668d4a959b2bd47088acc8bab026c1da8da88b6f119c2db85d51df211fa772c4f11dce0c0c1318e6a8097012c772442b88563122781c49119c10f2e04d83ca8613013c18442f787720c441aa42f585ee0bd42c74f0185be2dea0f5c1eb09293bfe19c83ec9dfb112c28b4efb867a2a62573c51915ce15ca56bcad700c13be674b81b7043a0912565c26305fd12ce27084b28aaf155c56540058766001277bc0f31dc5196e040865a86b712fc1ad4daf899e171260bc5a51b5d1b1627386c48d13023460b463b80a218ea004c0510011008e1bd802b00bd) (ReplayFast.packedGroup 6 0xf8c775500b83ba3cda559c4e71565402619e83e7091a0f74803c3df039d0cc65cc80c50661077e18d83a6839f077c0e78020a003355c1c6447388e211cc7f44391a0020e423bfc3db0efd4016033821aa0070cf4729500186360ea2775c56d1dd534ce78e816f02ea1faa559c34315652c962398d5486a3147c2718351008914ce2d08fd687f705bc562435189da2c92170c16f1a661b2c2f182f105c21b242e186bf0d061b0431f841b0aa202ec6c98f49021a3e246d086370a6600a456b830906a210fc1fd4fff865e3b527fec3390d71390e7218a728583055c1604ffb9e6200821f5c03b07d53fe620d842313753fa60698fe89fef3fd41f483e7066635527fac3dd1a5a35541a283ee9e633cc41f4451f8b42138c28f4ff38b422fb2100c27704013fc62178a589fdf10bc3ee4fed815604a27f5c5451f420fa27f4c0c700413e067c088669fbf10bc4ec4f81885e296a715c851085e286a241c48314210b1e05482c69c3b2ed470e8eb69bcb34b474d4d679eae145a693cd2d1c552cde71a86d495cb272451dc4fd14a126f60c887088d47059461b44fd89fa171e4df842d137913f62e384fd0b46359a1e0c3c1087210f451d45c789fa3d7c4a789a90b8e26fc24189bb1ae61e7c7c08ae48b8f26a42aa85a11fae1e7c351841b137635d436a88ff016a116c140829d086a171c31e46a39b8e379434844fd939229447ef84fd138223fc2958b5f1e7622c227ecfdf1382192c35f86471a6a3d7c4e3871b129e23fc4d48d390aaa2d7c6938af50d4616fc27e8b369fc303447f04fdf9fbe29427f3c4f113893f7e4a785551fbe27027f2c2751e2e2db27efc0d105f60fbc0db8fde918713c44614f5f9ebe26a27f1c4310f893f8661e83e886af119c1ab4fdf864a2bc27eecd2d07d13f6e0b78b9a906f20dc21889be92e320a4217897094a320dc21789bc82a7054c0a8492d836e37ba490c92d0ef6106c49047c794a21f1c20d8a3c9fb3149c6b681b7016a37ba524c32516822daa51cc5e31bdd1f0e52487c3083628e26f7cacf1bde3eea521c2d714853c6e0ae8f1a890f15142434a6382be298a7ebc18d08c53f5610e826304913cee0db8f3a9e8f13b47a34fd3836e2db27e8c2d1155d1a2e0c68c708293138c231868b0292011400c83a29e7709d47dd4a4d831a2b3a521c4eb0102092a461c5c11e761462402c6b11d091d9e4618767149a05bc40247cf8f9e290a0a9c15502a518be0a2862f01a93f3e0408acf02aa05426c6c46b1b193f362d28d669f972ecc1f44fc986160caa31cc41b0c713f060db8fba9f7f10d460b42ad9f7e0ab256dc0d11f810bee0688adb05f53f1e56d82ac9f8b13bc7424fc387660d527e0c2fb1f7f15241f64fbd883605bc31c4ae78aa213bc5734d07816a2e5a620cd0718813eee16b808109d609327dcc09101262b127dbc0d105aa0fb42a482a89f6b0fdc64c4ac788ca0d3c23e8ac717193bc62728ef0987f341c61f4fb3951a344a55cc0cd15b62ae27c4c177158a024c0864b9989ce2e62558c4c5067a2ac42bc4d9d8aca3e22279c4f3078a145a692c53b1b3921b6436843d10c902160428e0698f731ec22c8d2497ef08bc5fb4d0f807e01a2100c4e50401341e68383f907ea3412683cd0707ee343a1e7c3b70a2a0f3a7d8c4631f5f056c22d4fad9b120ce41ee8369071d3eae2638bc289b315cc36086a515ce08bc26c4ded8aa213bc6f68aeb1c122b9c36381230b82026c28b4aeb8aa22baa67ec4d304352c461698b1081c70acc0718cfc9f530fd40534fa792e6265c1a789809a6f34bc69b8bb488a3114463b844f1a4511462288d229f4b0af40ff4f8b89a633d2526c8cb0ece228c4498f8b10091f3e1f887c1149a10543e7400d99ee32246758cdf001a326261ec54907ba0f7c75682fa86330c6457a4a438f821f6c521841f14d50eae1f983f5187901161d58045074d3dd627583ae9ee30f7c06a4f6787be289a79bc6a10a8a1b1269fc2771a7d3cce217893e9e0310bc49d4d3f8b1634fa5d2c3db07ce18c479b487b90f610bc53a4b3b90be10bc5224a9785e62b14329852d1675276e41e80bb0f4920d6218890481db0b5c0768e468dbb09dc69f40ed81da162c374883505a62e9436e845b086a3c0236ec90f0dba35b40b5863d08be34d475d40ed81da0b5c791477f88863d9a3a4c749085e1dfa29ec42f13b503b62c5844301da117c29e8a96906b0b3c16b8835085e26b25a5cb4b102d3c8e4a9842f104d3ac60e581d7004137d62c58462969710bc48a46ad82d62d2a32ac2f10ca6195431f86c30d5937466648cb30a2a33426e2c431104535e626384889abb05e40b7883c944f01fc06a487d8412372412147bd9ba2289c43e816f0fd91d763f787bd02ea1d72424c751109205e442f4d558186032c0104d3f89c237d267ec25d1ee1002604c800899cf13ac67e465d87661972312c4cd0c4930a60888d5497eb138c1d34be381123c8a0fac27903e92b4e0358bf48fcf0f6c79940b1852602c2337c3b71a7d189e2a98e0c811b023456945f58ab235722e4ceb10fcd0f0651c843b1489097e13983aa848f30a410c412f808e35e2045c08b025d00be7ba8462801b00341238c0a801b065c5978dc50b9200bc0068bd519ea3b441088cba848f065c59786270cde12441238cd704be0e94673425f832e))) (q (ReplayFast.packedGroup 6 0x1a742348037035e240415b88fb0df6223c3ba84f31d0a146c0dd8d5b09ea0dec81b42b78aee405c3bb86c90b861b1c2e080db112204241bd851a835f15dc360869503022c7c1928b6106a1060679c856f15ca0b3448585770d96178c35f86470d8e1704360863f091e372c0d78a2f14de1d144ce87f51516154c1408de101b6356c05e82b705720b740cf81810c3a187c1e285090a36071a0d7c2cd06a215bc5728dcb016a242c2bb86cb0bc61b0434a848f0a562d7c0e181b7037a0a6423481af1bde22f20d7c5770d7e191c73a8ec50f7625ac39c8737035e0ae405b84a304ba2be2234c32708d211f237ac8510eae05e443c435186a2175e25f8cf486a30b342b7848f10e60d4467a84b9096a2b9440e8e4d1492036480643519e723944439848f0dea12e441085770d821a942eb88990f2a260c41685531b2614c41a845d7928e37845b885550aee1b2c2f186bf0b42175c05d81390f6e36ec5f64821859a34342b886c10d4a21cc72886f50972208444c88f690430b344398e511a1a15c436086a50dea12e444c87831042373448c489988ce0d4237ace5110e615bc57282cd091e15dc36585e31132292406c899f114e1e544b38fdb105903662bb86cb0bc61b1c2e086c10d4a1a542958561163e1a740de88ad11421d843ff86f5114a070c19384f31ab62c9c0b780bb01b129262bb86cb0bc61b0431f86bf0aaa2dc429389470bae02ec09c87f70f6e2e6c3b645d78066191c1408f190eae219c2eb8e80928f15dc360863f0d2a119c5248b1e913315dc36585e31e463c0444c87831042251c7ed89189e4723b447d888f0eea3f6c4094f019e023c8c6b3891e9e47373481587869e03205c81588249c9b15dc360863f1c993946166890b10e615dc360863f1e72393671e852b1c9a221271ece51102135a66b480b50f7a3ab46dfce55163d35a640e8b71104e10c44aa487390e62f1e25c8cf490e70b3443980b5178e2dc47914bc785d2332c5528a97885e240a439cbc710e635ac2a78a971ed635a46df4a978aee1b0434a8a9690e70b346e585770d7e1a0c4394bc7859a35ac2bb86c10d2a242c6868907152f13ac2d48b1f036e0c941f685450a920ebc03f80390cea07e4120821281b32a5c5e3825301b1375678088209b9737544854c7991ee251c815891890e721cc05d842f0fc531ce66c8ce106da33ba1fdc90b16e225ac3cc83fb10612c2621184170fb121ce3ad883110d617d44394acb82de2c6255ec42f10850b361668a3b96222af406985491d360a3a166c2cd096a2c22166cacb1efe0b3222ac43115490b3622a8a3b059a372a51dca3b08aa2ede2d08faf0e112de60358b78972b12e48004a3b9fc228ec22a84b9172a0ba40c98d1118f23d94552817102de26ba5cad0010f8128ee22a84b906ba15bc51d8b9507b615a45db86d507ce3cc40638c7308092e5617483db0ad2108c36a83e71e623d940638405172a31ca6dfca310fee2c9c44343d787ae36fa22ac4550a9e15cc360869513e238f40688c3d07da0c9458f89fa9c7b211421789de88ab1154565c28b0ad607ec76f44559efe38f48188acb08a93ae616f90330a36204459387709d5f36fc1eb83fe959715bc5728eaf1d720b342d28fcd15964092817c831085e2642812c843085e2772565cd6915962ba275cc12312b6153c2b886cb0bc626d481a88bc9d5f105c21187a088ab40c471e87c108aa40bc1f480d11c8d11562a785710d96178c091895b136a115481a88b684d70b3481783e71e620fa406383332049048e6be86c10d4a153c6b484f115d23dac2538e9704d616a413481229c7b15a41ed86d50fce0f9c063840506be3abc174831518e731cc71e4eaf859a31cc75c42ab855615247579038a07f10c4408503d905a10bc4c64fdf900210bc45a4ead9fbe20fa157cfe91d5a0aba81dc9e3085a276281cc28d1fd23054147503781b2042281ac2691d6d359e2aa85710d8e170436086a50b52119c2788ae91ace3cba819ceb70a2a34da795c0db1e560ada32ccabb07621962818ce91072940be166854907be0f7475c4395897e0ce41c683951aae381c1d4502d83f209f410a4e81816e0f52738ce711d013a1e41f843113c511b63fa8e870f6d0f5632380db056e0ae40cb825d0302187c207846d07aa12da815c4f11a6d078e4858e871235074e0688adb07da078c0e9502995162a2427f8d3698a7314c485502781de3c541ef83e8a04b0a3c75c50238b4a393a7cac8210862250a73fc87f085e29e2513c33909d6362454f83df144e0eba721c33d1cfd0cbe6968e4301aa008419786749c870fa47ca8d549b9f373c7214db594ce178436585750aaa15444cd4a678a4e255a03dc2d700f636d2459c9cf116637a44a849858aa2261252eca5d0872299a72ec4e30cce0ce45a783af063639721aec56906ba40861ed8404a03f378448b501d921606fc6f0895a9b9709ec2d18dcb0c85400619c9001169d406e1a1848c930b154c2aa898483a7074c6964c7f83f234b217dc0d118fe0bec1f483df1a8d40662b78a3aa02f2dc44865015822a0fa2778cef1048a17ac00750138072086a808c3db1d36355436a444d90a2113443c500f8862288a806c82d08622652348c2df1569141616f8d370a0a1a426d3c2e91ed6332a282c5051a5e1b2c2f18d370786371c6d38eb687c7) (q (ReplayFast.packedGroup 6 0x259c4b48963163e0d3c1928eab07ae2fd229ec9850ae2256c41386cb0bc61b0435286950a7a406423585a10ce61e544c184e302de37fc3134673963e0c943c485a102de0bcc13184e317ea3d1c292453d8f2e3da459344f9930a15c436385c10b9a1b0434a90190e8a2c7c12284f912d21aa44b644f9930a15c436385cd0b821b0434a8b1f0d96178c21782dd0d52264a16ec8a90f2e3f6c4d14245906620ac236882e8377042c00581bb048a406416e89b1130a26cc2b886c10d2a2c7c19289ab1d562fd41a783d7807209cc5ac42dda03213e416e8dcd0f4d0b764c285710d821b242e186cb0bc613e435286950ac211a421787a30d3a05bc59382f31f0e0b741eb84a689f3210480c846b1072125627f8626848b26142b886c70b9a4064122849509f21bec23585710d8e17042e686c10d2a2c7c3548a1709f713fc70644f9946a359c5164495a03226142b886c70b8210bc29e849509f21db47e287f689f315c436385c10b9a1b0434a8b1f0d521f9224ac9850ae21b0421790190d96178c36485c30d8e17042e686a50d2a05bc59382f31f0e0b7424a90290d96178c36385cd08da2e6c46944958ac22c7c34e84690d5222fc1ebc267045e1a3c74b83bd0ce50916122885110a637b442b4245930a15c43638245108a0d1e2e085cd09de11b47428806848b40ac44541bb8216002c4c285710d7e1a0c0dd8245141228545198a2f1d8a0d3c591840107fe0c9421a83d11d5636546eb83ec848b210c3d589850ae21afc341856f02de2b944fa89ef13a62c8c1a780db0c720c940e0c3ff016a0f441f641bb8216002c4c285710d96178c36385c1203206ec0e0824502de22f45cd89fa848b3ae43fe41c18d8e173450a8a33145e1ce451b41bb8ae21b2c2f186bf0d061b1c2e086c10d2a2154446875b0de21bcc444886b110a204427d8d5b08ca38241a780db0c4e11a40dd81c107fe13e41eb410b868e139413b810b1a7e076426190130499042e00589850ae21b0434a82450216064c6b48c68821709141a3827709ca002c2b78ae50216256c41384bb0f1216844c28d9312b2254429884948977168447b88f911e2119c24acdeb0c4d042e2b7834709ca2b9412282770016261425d8737021606dc2d48db5120d042e08584dd128e1e9a085c5710d8209dc27286c90b861b1c2e68695121211ac24a81e70426015c01c874702161dda3a3c9191b2e2c7a085c16f164e0acc08544958b4237ac24a4737902a251c41f44bb8b4215c436385cd0d8218fc485889916e21d1c410834f1bd612ea122c34703aa0b4c005824504ee34ac2728f1704991c162d082e91de11c0e42b817910fd0d1e1a3873703b2002c4c285710d7e1a0c36385cd14921c0c4ac846b048625ec4b688fb106626243cd834f1c1a2c9c6c9859316c91c0e2b886c10c7e28e438182810e0a2da41a18b408e0b1fec26e888a8e0708b4382891f0e06141251cc1d90ae21afc69a86c70b9a090c51c81e2848711ac57584ef15ce087424a82630486079c78b4a49930a15c436385cd121628e44bc8831134226943cc8987069e364c2988b8c9473341c5b843478e6e0cde0ec82d3055a0cdc1a3828f054d0ab61698b1b1cf2034c1564899910a1fd457f890a90e70d3c6704821911202ec3fc474790d602ec3ec4745933e266c4ce846d13051cfe4d089a5130e1ce62328e588deb1bd46ec8ce914451cde00587358ade3e2a37fc365063a0f9a37dca3108da2842354c4ef1f0a3dea34bc0b50559197e16b8fce879f026c1e7461d8132197a000c091000117b62608e428baf133c10041878886061a2aec59f0d2d14b60278ad68a13015458544dd8aaa3df2039c26300e5128e04b8f6c88db15746c643518a56227a005c5d700150a6678a80ef07be0fb20e3c52b117906e678a8f1a835f1b04352869508ce2c7c0c0c56101e70c94060c1b70335002e5e3800a816f267429588aa80173ce40c085770d96178c36385c10d8218fc1a880c1035e02d414c800b133e259c2518def036e299a005c351030215bc57280c1035e0a642bb86bf091e15546f080b700161cd43db82b71421002e247800b03720a0436585e30d7e191c69a86c70b821b042fc80f3038e0adc1eac46d0fed0ade019864705023c6474041c795361d1a079c7d50e7e29c42798d5b1d0a2e6c27a80f30c3a0ae2005c76d0016234a05bcde10aaa0a642bb822d016e1edc0058a10816f37840db80b50aee28e4365400b80661afc32382811e321b0435280b701b60f5415c800b0d522cc459981c6853302d42bb86cb0bc61b0431f86950d7e119c58f85610a56251c19281b705322d0425b85531cea37bc45241af818215bc57281810aee1b242e186c70b821b0431f835116e218dc14e85310a5a06bc4cf89670f2a13cc7c482b70947229c1e2c4f11d090ade38885770d821a941168ae90c5a3cba0d7c5770d8218fc14e85311b1e06dc5b886a50d2a2c7c2958325113e066e52184dd0cb5030616681810ade2b942bb83511a1a06bc63c80a3816a1afc34186c10d4a1a540958467163e158434e8469064a00dc1f683d1096e066c05180c10bda0e6c028805507fe1bfa0d7c2cd030206bc48f89191ace23b20d7c56f15ca06042bb86c10d2a0adc0d78560856f0b3463c41af83020b342bb86cb0bc61b242e186c70b821b043528695163e) (ReplayFast.packedGroup 6 0x28c0e081e3048a07a40e0846b130a383448e846b130a15c435f8e0507a236145b841e988d6244c1e986f3068628420f1c5710d821a5461e80d105f60fb41928b1f145a284423584fa814703640518e7b01460b8415c81e308d6042c00589850ae207a431387470d8e17342368c5283d311ac4c285710d8e1d1c2e085cd126e3f143cb40a385c20ae40f1846b0216036400589850ae21afc36385cd0d8218fc1eb834f0c4e125c280850300a607a40518505120d028e2b886bf0d061b043528695163e1a74234894701461ddc194863901b605dc75743d78d8218fc1e988b312650f4e4a3890085c33f8406c41e38572036400589850ae20b841a68e7b069a15c4360863f03c6149c27c8d6c83c71afc69a81e2869b15c435f83d7069a251c484434d8e521fcc339894485c31b0434a8c3d01a20bec1f68325163e27b215cc10b01b2002c4c285710ade3f844858de116e2071c0db80b5069a0ae473d89ee85730a045cb86bf0c8e1b1c2e087f514de23942698a8b01b63a1417082b8869b2e5c543410b82160d3406c42b78e5224a43e482b7147d0d367a590188217036400589850ae21b0434a810b03823f841a682771cf60f4c23584fb0d8a28421e9c9850ae21afc122c729048a246a1a6c00b130a15c406c810b03823f8436385cd0e6a0a042008b69069a11b41e98a20869b0d3450b4401801626142b886c70b9a036408581c11fc21cd435f8729048b1ee43398a12838326142b886bf0d06191c3dd8ec5142a28cc1a78f2b07fe100429785931c19042e06c800b130a15c436086950382042c12282771cf61234235853d092a24cc362cfc10ac114f6360863f0d7e14166b68ec71c09123673d87371cf608b44c2848c897706e4607448d8e52144c2b883d7056e1c0428243d7926a251c5364245801626142b886c10d8e173435f864701b20704085822d0c7e09141eb87dd0502149c78c81b704861b9c28243d7848a002c06c81c1021611ac4c285710d8e17342b7834d07ae0d3c31380db092e0b847a584d287af11ac49b89470de60d0c538434d95d63f5457342e198763c0c78a8b2d06c9091600589850ae21b0406c810b0d96178c31f82451fb21e12122c24500161ca44c285710d7e03640e0810b1a6a0adc0f1c1e312910ade360863f0d7e149c15b8d6c848b002c4c285710d82036408586cb0bc618fc7ec8934838303640ddc00b130a15c436585e30d8218fc0858fd91215042e0688b1081b3002c4c285710d8e1734360863f021606ec0e0824507ae03644b088ed0f1622844b48963017614ac23682a112ce25b40db82dd8686130c24640d9801606ec08581c1130a15c436385cd048a0364477896f0f1a1c344bb870b05c1036600581bb021607044c285710d8e173412283d701b20b742618cf485bb10c416e87950ec214ac3ba42dd930a15c436086cb0bc61b242e186c70b9a18fc0b78b2705e6098c12982dd1e9202ec6c982a11f1204340838531036e015c10981e707f6125c1a7834d0e1e387a1fdc8a90a56266a16ec8f509c612ea06cc00b130a15c436385cd021606ec0e0824507ae1b2c2f18f2305ba03641fd878f08da1e6a1fdc343130a15c436485c30d8e1704360863f02de02ec150810d036e1b147d18b5712ba146c44f40d9930a15c436385cd01b21d121ebc9850ae21b242e186c70b9a1b0431f890b13421e644b5898712f202ec6c9816f069e0a841fd810d0a62125c0db826300ae3d12122c9850ffe204c415882f106220a4122852b069e11ac4168497092613842618f03068f0cd41b241c1821606ec00589850ae21b1c2e683470de20f5c0e0853d12221cd421884c31dda245a39ac913123611b448f41c187ae002c4c28571021606ec1a386f10d8e17340e0819319ea31a42618d3302ea05bc3e987c508da1fba0e0c3d7001626142b8810b03760d1c37881c10ece1bd436385c10e6a1f247e287cc8e6b1b2c2f186c10c7e2bfc0b78b9b125507061eb8347021606ec00589850de21bd42b886cb0bc61b1c2e681c10e6a11ac3a387dd8f0e11b43be47358f0a1fec3b78b7102722e6a0e0c5710d96178c35f86830d8e1734360863f15fe05bc1a187350f2e2e6c49b834f01b6070431c4797912a11b444e473592922e6c44d43d7868e042c0dd800b130a1bc41eb87970e6a24423cbc4dd128e1eda39ac9191226246c233891d1c190f5e00589850ae21b0408581bb068e1bc434a873503260f5a39ac00b130a15c436585e30d7e34d439a85a10edb138c70e47378f0a251c3f946f19216393429ecde116e213e60db8d06868f06ec085800b130a15c435f84f9068e205c4018de116e20a0458981b7016a2e5c4284347801626142b886bf021606ec27c86f10d8e14f439b819319ea31a42618849068e1c0c3ae47378a7a002c4c285710d7e06ec27c86f108d61cdc40c874786861bca39bc53d001626142b886bf037613e408586f108d61b1c1a383430de6209437ac4c31dd91bce360863f0d7e2d0470246f18e52208c43487590ce7378415b8b708a7b002c4c285710d7e06ec39b84f989f221820ddd00b037511ce3628473172d13e6341864710aa1d6c444886b069e0b7c7954437886e21320ddc1bb1c8d0f5e1eb86f518d10f5e6df8431016a10bc52c8fbd0fb906ee085800b130a15c436086950376256c27c853d12c2))))) (q (q (q (ReplayFast.packedGroup 6 0x39ec2b985550d7e34d46738a0b1ebe2ad2133c00b084615bc5728359048b002c21089ae83db15cc360846715de37e435d41dd82de1c0a0d7c0cf018a1ad2014c325016a2a72005c0290016256a051c64f064a2c7c81e400b801639842bb86c10d2a193c1928b1f1b4d00a60d782cd03ba00a405185550ae21afc69a81ec8487222456587f883db27ec5c589f483bb00a42aa85710d8218fc34a800b0f7607b442a8aff12160b34519864f064a2d748058a2e814707742aa85710d7e34d405185a11d76116a051c02903ba028c0058d75035d077601481af059a15542b886c10016090c0ee82dc848728cc34a8a2f1d462d720f6c1af00520b3451982fb1f6e070675a8a2e835f155401485710d8218fc00580c1966e242a051c7bd1b8d00a60148e610015018648b8de9118d00a603082cd001600a469786c10d2a193c1928b1f1a6e13fc4f64029859a002c0148a2d1c6e286a03dcdf3001d018600585550ae21b0431f8029166e241a014c5550ae21b0434a8ea3163d002e03d80c10146256c0518061207a00a400589850ae21b0434a8561163e06dc19283e70a920366153807987ce377c346406180523a4403d402981b2028c03d836b001626142b886cb0bc61b242e186c70b9a1b0431f81af00c223dc41687130f2a260c4cd816f164e02ec7c481ed05e60434150825300520c22030c1af01b2028c03d836b001626142b886cb0bc61b0434a8561163e00dc19283e707de33d41ef80d5144e133c01d80411e462f54605852b1f7201e403041af81b2028c03d800b130a15c436385c112ae06bc1a88cf511f2223c2678fc511f506be0058985035e15c20b6c467038103664a680a380f60304051807b1d2205b412180d91c92251c47e424382da028c03d8a2f0486232419c8fb72039090e50a87bb05ae12ea0b6c0d9014601ec00589850ae205b4748834d067211ac37981e9920a10b448141d5939e2c7c1e983251f6d05b6051807b02da0ce47db81bb9216071c4f7416d8376028a06cc0a306b201ea051c07b014603062648cf4814701ec00589850146409406080d91c5615c43608695163e0c942b080370d4a1a7436385cd03da07a41b586c90b860fbc81380b51bda07540b6842f0f6507563a7885701b6075206cc84b085e2832060c0d9001601ec0519025130a042c06085710d8e17048138243085e1f7c81380db02de18e4615813302aa309a121c80d0eae3f1406d888703ab133c6234199885e1e8a0bbc81b085e24ba084c93310ce2bfc3ea40d9801601ec051902501b226142b886c90b860b4c0ea8b1b01de05dc121824510a21edc06d900f03aa0b4c14b87051f8e30b451880b515d62b9c0cc8108848b0754169836b130a15c436086a50d2a158458f869d064a00dc12282670e9e10c43da42678ae21b1c2e681ed03d21b242e186bf0d06099c34b816d81b618e4084816d0611099e21b884e848b1c146f689b68487212c50882430862283a121c7051bda285a0bbc1d505a626142b886c70b9a07a408581ed01821e9c58d80ef0ae21b242e180db06d63f1c61680b50c7204240b7817700521bbc18440c1930a03020f6c46b0a020d4c24940c18ae21b0434a8561163e00dc19286a50d3a0dac1f383ef07a202d45b48289050e03040f5c7a3085e1d320f4c46b0a0607aa085c9cb085e20e206cca2700f5028e03d800b130a27d40518853085e2872051c0a313da15c436086950ac2119c58f8037064a1ca41b585710d820f9c1f783d1016a1aec144828701821d6421787e0818315c436485c30d7e1a0c06d863907fe04240bb830b0a59028e50988691b9a1f5a03dc0d9001626142b886c70b821734051807b12c225dc4bc90190182228c7e28e7b12f503060ec8e7b048625ea03dc0a301b2002c4c285710d8e1734170810b00f603040f4896308da0d3c133896c83d3002c4c285710d8e173406c80a305c2042c03d80c1048a170415c834f04ce028c085807b08d6002c4c285710d8e17342e080d905c2030412282b9069e125c3138503056e1b0431f819f03da36c4280846d115a1c541a181e8857322947e28e7b13110ade478846d069e23ec133c4e109860cd41b28ce0848b11ac4c281d91cf6090c24a8988818303044758245114214ac4b3424588d626142b886c70b9a078c1a7849700a616ec360863f0c4e1404281819f03da38a46d883510e26229c0f4832507020e0c04a8dfc83d3189c1a785710d7e1a0c360863f1682362c1ff8b2b0b26099c2df41e3930614ac45240c188d626142b886c10d2a078c27d80c083c70c947608b1f1de6260a060c6a50d2a260c0608560838303cc58f407b8216028c17080d9001626142b886c70b8225ac485807b1e9622ac0e08e7b1349070627b8e8480f726142b886c70b9a1b0431f8695016e2b8c4ce81c100f609dc7dd81b703960a84693848083831cfc4ce410b81460b8406c800b130a15c436086a50d2a268447c896902163d2c45481c11cf6268a0e0c5710d8e17041e2410b9342266c1fd810b0ac2119c079410b93362c7c4d040a381b2028c7f0810b122228246f08b71128e06dc05a8b971409042e00580d90216028c7f089850ae207040f190191cf611ac36385c10e8e224c7e2892a83c726142b886c10c7e233c485852b1bc235b427c8a4e83830adc52940a381b2002c4c285710d7e) (q (ReplayFast.packedGroup 6 0x15542b986bf1a6a0784009881c83c30784532841d1479078620b8e4b14950756267900083a71554005856f0192074c27e81d5082e0fbc71d89ce83ab018400585330aaa15cc360869503aa07842aa85730d7e34d472589e283c3251c0f441d39d1e002a0e0c1d11fea1a82030c00b00c2066627383430d4239dc7fa4117819a1b42079c31b071d01860798061001603341f78555022d03ce03080f282e7119c23e8df9096d03ce2aa80f3016a0fbc08bc32515de38aa079c5550ae61b0431f8d6d169501860058f9900c103062c58fd680c3002c7bf800b00c203240528a4d03c2030420b90188183155406480a50ae21b0436386950c7e17346b8853307de40641928b1f123228c450d86fb05020a6c51681b71fea07e459a821d1cdd02960c6811702ba37d40a640618aaa002c0308a03014a2c0a030c00b00c203240608343172e074c0db901e818303241a18b9703a606dc6f08e9280c315542b886c10d4a18fc34a80c11446119c58f8561064a06dc56d819b00c103060608f6b090503062aa89470b522bbc0db8325085a2b6c48a40a59ca60c9434a8b1f20063922005c00b014a03043cc841b0846261c4bc864f06ba2bf419289a116462672060c19907e2155405280f30f7615cc36585e30d7e34d4360863f0dc61b9400580c10eb607042238b19176a2c3475b817307860954217844083831fb420e86670f9503067f080c08333155405280f30f7615cc35f8d350fb23a9c3f140f3833203cc0058423014a15540e085730d96178c0f68acb10c107b632783250aaa15cc36585e306ba2bf41218b23159622120e0c0a514120d743278a3315fa07020ccc0f3014a15541ed8fe107d2242c05a8b7281e7002c211841b014a155450a8a41204e15cc36086cb0c7e178c0798acb10d505de2178a5e81e73f844858d6d016a03dc1f780f5071630ea052c0a51cc20662052c0a501e61e540cc81ed07b63f8436a83e702ee1dd20ccc0a501e606640f6c74b085e1e420ccc0f3014a002c3c784130f26105c1ac878c81e703cc00580a503da39840cc41ed81e6002c21180a503da066620d882b085e25fa079c00b014a106c211842101e609147308198848b260457e897281e7002c052842301e607b632783251e6a199c4ba40f38836108c21080f303330d644b74177816a0c946a840f3932a26044b9835d0c9e3ad44cb40d98a4e06dc75e40a58016029406c81771cc2066480580f2833315542b986c10c7e0cf41f386cf015e0f7415b824482ef0364052800b05f60a241ac8e6101e703cc084cf43036e3cda079c77d082e1dea06cc0a50aaa15cc360869501b20f6c1f38325163e1e9a06cc0a5001607b40cc800b014a07b40798555021215cc35f8d350d821a546c4833900f2150439e80d9036e15841ea40d99b12152419c80d881e715542b986c10c7e05dc20b824501e61d42122ca9f016a35b43a441ed814a002c7f0828906b207b46ee87d483db004c3bb40a583da39840058ff90016029420d842103da091414385550ae61b2c2f186c10c7e1b3c19e80b507ce35b42a280af07ba2a641ac82ad056f351c23942ad903624dc7ed8894850f39844e642679fe22192122c1ed0016108c20d824515fa26a2122c55514021b3c05a8a0d0ae61b0431f8d6d12263f84217884a83db002c21181ed0cce40620f6c00b03da3f8420d810a83db15540f685730d7e34d4360863f0d2a002c21182450c9e1b5419280b5163e35b4493835d176a13fc4a242458016108c20d80a50ade0914465892106ae28f2122c00b048a106c1ac8176848b099c00541e19226231474a8a1083330a1c079c56f085e1f0c20b87d0814b03cc052819881e70294079874c821304242188fee82131d542098752814b07840058423014a155412285730d7e34d41568109059a1c144e38b8b13850ab6005842320320ab412285550ae61b2c2f18aca855b002c20d80f30cce20e2122c0a5066e07b600584232032199c005841b1355078600584210846106c07982450aaa15cc36585e303c22b2c42f41e18cce2732084c1e1067a0ab2052c0f3001607b408440138aaa15cc360863f1ada3d0c01986bf0c8e0a0478c86a508ce1a7457781bd014a1aec7a4842f061e128400983d90b5a105c19541098aaa15cc36086950212289c3bd84170efa193c73082b6821315542b986c10d2a0a046c880b50daa0fbc1928b1f06860422143c753082e1d42084c63f0ade042420b8a270f8d07b60058423083603cc2aa856f0ae61b0431f81ed1cc2339c4908aff10b507b62aa85730d8218fc34a81770c9e1b5419280b5163e35b4513892682ef15542b986c10c7e0424577832507de02d46b6817681e73f840f6828701e5029601985730d821a94233869d15de06f435d80a5061e191456e40f38aaa15cc36585e30d7e34d4360863f1fb203cc3c18e7b0d221e1a079c5730d821a9407942898aaa15cc360869505121e04498841d07b61dec1f3833d056f0c9458f8782851315542b986c10c7e1a546b680b507de1b543e08dbf067a39c2079c46715de03cc6a042879e96002c211856f04ce0d645724267884215542b986c10c7e1a5413383db0daa0f9c05a83251ada2c7c4a142678842106c2aa85730d8218fc34a893114ca35b405a8dbe83db099c3bc82810aaa3d2c0f687b684cf002c211855504ce) (ReplayFast.packedGroup 6 0x13b4051407b8a9e04cc577832507a60b3c32586c709d6230c03d82af059e169469e83e680f7192c3608695026615840db83d3059e13ac35286c70b4609e40fa85b7043a13b4347839700f619a2099c0c714ee242c42183d3059e192c360863f0b4a10bc4c88d6d026638fc69d43d3818e0bac1eb83d3085e01e446d83d98c961b0434a856108ce1b1c2e086a5117e22442788e671e5e06f4754851680f3192c36086950a56242c233856100f224321e9c0c707a50f5e06383d707a60f6421888b687b314ac41a43d789c60f5c2768bae87af138c32586c10c7e2d8c05184351216365429581911c790f561ea842d085e202a1eac8d7086220221e9c8010a5620521e2c43b10c50b4e169852b12610f0e00e83e2873b0f7474d43959a4a2ac21c7c2e903f61444111c2230b550e2e1758d3287030104317435d840a21f21abc43508a10d065828b5a86772e9419b430785a2062c18341af8a8a06bc1f643378daa1f9c1ed8bc11dd603520c1c1831e150c2613a8df285c30c5c17041b58a9606d469642e1834e1a0216ac0b500850b4e169842108261da2169c76b08362342157ce7f086210b443a42ab83c20b82154cbbb0b1d0a2e0af8159029d031e51d80c6839b00841f080a90811034e6d183ae818f031c1458f7701a607dc76f8539039a0aa2153cacd1e12155a152ce89068103ce07983a68547002c76641db9ec226ba0e8c2e91a2105d619b817502f222020bac7bf066e2162069cfe90666034a0a4c1750ebd03e601f83ec818f031c31281d10b16031c07c82d305aa052207cc26b03a20b5415740c781f20ce406340f9818e07442c58bb903b603e406381d105a60a9425f826b205a034e0698e44851f2aac1f4428d869e08ee20c8cde83b709ac17482a6818f0744063858b1f6103e67ae83ec818f074406381db039a0a947ee40c785560a8c06381d104d60ba416a80cd01a6064c78a8069061203e411d828f1d820a32147c2e9051d0c261848f648547031c13581d105d2162c239832d0016141c766833a818f07442c58cb1018e09ac0e882e905aa03340f08f151996064c1748aa51d9a0cf47b28c0f169a33d4108843105da2592063c0c703a10a3e1b3828e818f0a8c2c38f5b01a6031c5d8435399ea31b407d8c3a86a3141c668434d8b3a32c219ececf13550cee2698fb2866f05c40b78a2a855f002c43b41758fe205d43df42a78a0e002c7668a8d19a10a360e98d0b17be0dd468241d183a20a9c58d8549051a3a6c15741d1839a076c6f281d0861f34cc3dc430983263c545a642e1888a0b8217dc2c100c50b8676d8cf28463096c11888b085bb30d466482b3192d0b361898d4e851f0b34147837106f6340a166cd0117b20dd467f42b9823200e2154c22703690a3e5ed836d17b909260e9824885133e2c0f0c1e10f9d096e52a8a5683a30a3c0e841e18f82078207ecc9901fa30ba12cc27317c1092666f8b7f17a9091665b8cb506e22f2a11dcfe30ea1000e001823b06da09620f1ccef17ae0dec66c41e183c2107c20887da83c31fc420c8a6a83a7074c5e9837317a1074e1bb8b7c82073a7c08141d19fd20aa20ddc0db1331040e534843d02050696264900882471ad46d58b2080872e5c1a184e7075e010c33a81d10105045e21184170fa902de03381d281471a543528b1f1abe3afa03cc54f09e21362030cad517623b72025c68f1d2e0c341de839c80273eec1248b611da606946e1804a8017004c030902f00163e640058f7f00c2004c0dd800b031a242c7a680b680c301840058f7f0026002c03c864b0d821a546b980a280f301e4009903d0016004c0dd80791306154c2b986cb0bc61b1c2e087130e22259c22380f1025614cc1ac82ad133e25d44538b9b09e63a1428d84f50132192203cc0790c9e0c9479a4079802601e408b86c10d2a2c7c19281bb00160a241f780c903c225c41a88951048a105c09141df9bae118a03cc54f002606ec2b98aef0d8e0c941f3854100f213ac39e88c312b9074e35c838f09d612fc0ef41bb8026254c2168954822f15cc2a981e31a19004e0dd800b022e004c48585550ae61b0431f8527036e0a046c880b5172e06ee0e9801304b606ea15bc52b1215096e0099025001607b6064865e8027004c730800b002607b47ce85550ae61b0431f83db07d2193c05a83251ada2bbc6ea418188ce060457741ed802635cc00541e18e12375c75541d58d3a3afc347825b0c55004e00981d39efe002a052c4e71cc60cec7cf83af0636381c1c74013802601860cc800a8027018400581d303aa078405280131baa15542b986c10c7e35b405a8a9f2032105c7c04013801601840e981d503c202940788013048502962aa85730d8e170406480a5055a0fbc80c8325082e2bbc53883c511a507862aa85730d8218fc07881e103da2a7c05a8d6d103907862aa85730d7e34d406483ef064a2bbc19c81e083ab07540e98061205615542b986bf1a6a29c47538a7e855b032452641d58016074c2aa80610ae61b0431f84671c72075419283ef019240ac122428987de032403383951f590916799882484872a5c40a41d380c2074c2d085550ae61b2c2f186bf1a6a1db20eacd6d1d8e2daa0e9c1d300c2002c07881d503da090c7ca85550ae61b0431f8d6d048a21e409c8dc6848b10c4226424381e207b44a3881c83db))) (q (ReplayFast.packedGroup 6 0xb060408aa6851313c477e8d86849b2c5c144855d0a0e0c220eec567058507660ee875c82e305c4187400f89d2150429b853f0a86161c6b586dd03b2122428382c105b2003c1d2824d0422021a16cc5430a6e0c24174838f1c610b4e7b98676858f130419842c58ab213c42ca42c1891616142a542bf9d9a047c7b540cf819e30fa15dc36b06cd005e00b8f26856b12f41b142ab8ab60ad43018d768517141c5c34289899a14a212dcf41100909161f983f9188d051e0a382d8847f3d94667423180aa01c41dc8dfc845f09445c7417181e23c741c5817114490776381817103b9088e2788d1283bb07745144221823e15ac10b421f9f420fb210bc11f1fd612e410b8339068a0ccc73284871ae63b742c38221062a00e4145421789720f9c2a08549090e0c845a7420987c63692102c2e9001d04ce2d084e3026614920f9c5a5045107860b08460838b352434d41898762186a0c1cdd31b820fe41df8f63173903fe3c982df0f69033e1d58c4080bb11041b2404d809a0174155804d0ace093c2b383ff083e2f0406a8dab058d0176155843707d1013602687c119ea082c10481fb03ee019420f87c1032601745e083650f82337c0c98c69088a33cc1e08a5d0f620d3c4e6405d98d232ec5ea8c2100ba057415e8c5905da087a026c04d1afe0aaa026c0cf03f60a247aa81f703f608241028fbb009a03fc27583af0082391207fc2890ace0d141f280ff01a90136102820b03ee060c1d0804c830707dc1a28fdc819f07ec1448f55019e07dc696834503f6134c2b385491c66082c5f0825a819f07dc20f80ce81ff0a4c6b240cf83ee08940fd84d30ace0824105806515220d9423c85070a9636ac1a28c15008208c41228a19055e09a41ea4065839e0192026c04d0ce901960c48065019d024e70b82a080cb06240498fcd01fe019411140ff812606240fd8fcd01fe1694231838107260d740fa40ff87d20fbc29d83df067e093c19740938312024c03280ff06b607ec6d5844c81ff062404980ff040e033a07fc0ff05ce0bea07fc189012603fc03281f71a5a060c15d82bf0a9608bc6b0418383ee0194117806302ae0bfc101820b1782056c1698bab1b5e0da428781c481ff01947ee81f701ba0fa2049c189012615ac0fd83e1097e093c13a821708020792049c1890126033e06e8d88812703fc049820903ee062406782751b460ce41c840ff85ce024c1048189030611146368bd719f2308c07f8e988307055c5df40dd8a760fea067c0cf045d024e173806301260b0202ecc3717aa0ac407a8c2100ba027c06e409383120784162806303e605a40c1815b0a1e3bfc5e0836905ca086c049823f038b0e8c6708cf9187613541fc89d2812707840c18063058a08b477f8bc106d207140ad833919b2333c65e8bd719c233e460680310126094c1df862085cb018c17f820505a70e045b641f383c20b1417f806307d2375c0c18bc107460ce41d641e182ae018a0c4c1e10b4a118c0c481e083c73b040f141e19b0607840f98f8b04f60b9c665806302b633cc2c9851119ed07ce17381fb193215ac127848f05d60ac466582d303e609d4112862305ca32aa12dc4450a0e096c1e08cfa87d701a45d383ea878b21b421c83c488d710ec228445b8ad612b21d3c31b1d820e9a19ac4e109823bec7bc8335164911462ac8e131e0e380a0e7c39d1e6e401c35040b18ace12c42bd858917222d9c2c1846f03f62ce40588313039d11362b58ede88832f0459644378ace0fea210c4d11e21107e1ce8ed5068a033c1f74401897e07ec2b58065067e3b7c10b85491c410f7614980a907b90ffe79883fb8a923b7a1f1ce1116b90f8625f8f5887bb07ec6f843d9808e07921ebc431085a104c43143d3852236621d0c07f0ce90c0e0fe8ede85f308441078fba85a7018c0ab8cbe84df13c4051424f852207dc76f422f9ffe3912111cd891ee22a7a05bc0c70cce0ce46c48a9f1eea02dc7b341c783422aea0d6c163199d054612c83a6823f002c03cc0c70c961b0411181ad064a1a5458f807b00f213ac04082d10a9e071c0a8811f1c7e0be47dd81b715e1071e05a81c6844701ec03c864b0d821a5456780b5035a0c9458f81c789d602044858fd3095506b603d8b6100f301ec16881ad031601e427185a30cd2351435b83e7067201a4043407985d6192c36083d300f20f620d6c1ad1f9a01ea0d6c1ad0c960c943608695163e0f4a0d6c64f035a01ec16881c70b460e820e3c64b0d8206b41e9807b05a201e445f84f1060506b603d82d1049e298c2a782d30ae21b0434a81ad07a6138c2d18b1f1a8a383a0d6c54f049e0b4c2b886c10d2a0f4c58f832500f6071c2d481b715523e8406780c50a1a089c117822318fe06b42a5422f87ce2cd469641c780f60b4428881c70b4619a413d8df2838f093c2a782d30ae20f5c1758b230a9e0b4c2b886c10d2a08bc0e3424f80f60b440648a62845f00dc23289850d8e17042e686c107a60f742778ae715d61aa47bd822f0926093c04d8fc904de16e433243dd8d8222fc7a0890c87af1b044848f4111750f4e4858f41117908be3528f41045e3a5c48543038d821a5458f83250d8e17043528ebf0a320e5c13183a70b120c0a1d4c5370b1d071e2b081c7121509e66848491194101ee03d800a83eb0ce41f383ef08c6377c6eb83a88267) (q (ReplayFast.packedGroup 6 0x3064044809f185e004464b802d01de08445d38c8d022608d464c8c6108b201d2045cbc90002306464b808f005a03bc3284089992e023c0008c19005a03bc3144011992e3244008808586f23262008cc97192203bc0008c1917e217642f2808f15ba00447904031812e05ea015c3f3193100960008c1901de056c0b08c61189204b40be402382560212004c02303420622000c001001230bc0ab816508b900260128009015d00960048c91193200941bc8c96804b035c0188c93001200945a480891892029c0158bc90076031c06a864f07ce14ec2a48067063d00ae6308009192232640128001088e03bc02b802b023a173c290808b17f201046d18a3b01a9029e082808918923264000844701de0fd42d88fa8811305540b0845d000100ae0158f6e806300246488c990002111c077836f006230bc1fb8f250d0a374c0c180a705b2326a018c00919220c2c64c836f01de055c6308f3f02ca326a004cc97001200c46498c9906e60d9419c89ba8063324c64c83730766000422380ef07e2109434285e91b8219ec17b8c95074a2fe404783c88013012464c8001062600c45e4838700d20444617833f192e00240c389ba8063325c0188bf901de32641bf8be30ba616bc2e785210112000422383c9076a326c0b08c4901160c246304031993203bc64b8031179202541bf81c701b900c664b8313009200c464c800116920e1c0348d4d022231c40cc83e5185e0d8c0048bb11dba2b92018c3130092000422380ef003602740548c2f00622fe464b8005067e037c2fe85af01ba2f247fb806881bb325c64c8001088e02541bf8076800b03bc1b5838717920254002403186260bb40548c2f0156312404e8c990002111c077833f01be378c0d486110b9e022c6308d4d17922f8c017c37f192d00960778031192e00945fc814518c20004223812b013205f430a85af193200bc30e8d57192500c664b803119260ecc0128bf9028a3184000844701de04ac04c8c9908ba0dcc087835c806300945fc804100620e7c5e44031804a2fe40a28c610002111c077812b192e02640be86111c4a00c45614077874a0b9c1e44031861e325a012c0311792009409580ef04e20c5464b403180623244000807718c206341904077992e00040188c9100ee3264095844701de037464983730766043c61781110641043e0be83f7021e183206ec049073d00c60188077811e325a018cc99064a04ac03b8c2f00622f2408880dc806300c4077837d04e101de09f83f5193600c40958001088e03bc03b85db0a4205f40ad8c60827f00c40958adf0256000422380ef03521484053817d189204fc630427197c60224164410f9b82374c1aa801101bd00161d286591929000605a80ef192e32641388001192600146178009021e2f2404a82e306260bec3e280cd01920474492885f02d60cfc21286850a6a374c2e780a717c63ca4305813c867f0fc41b042fb992e0e2c64c42e3821e2f2464b8c9904e200046498005185e0024648838b01de008c2e985af0b9e14d4212818907e20cfa087cc97193209c40008c93000a30bc00480511a9a318404c84590e7632741ce8211175a323464f83cf076e09542de400980a20de41bf8c91193a2f24107821117d2353463e8c8d193e318404d83b704aa145422c8b7917f20e941e68071192900161388c99192e00141bc837f192232745e483e502220faa002cc99192e09c40008c9302ca326c22780ef0f8a04440048bc9000a09ca004cc95193629140ae842a800b326464b837f0002324c13880ef07e2100c64d844f0f8a1094087853505f63182000cc99192e00041c5838e80030e241ed83f11932325c1b9834904e230bc203840b086a15b40008bc91a9a00ec0348c61019a1164004892512e60b8c14082aa800303bc002800103523184053815518910e3e1c483f11932325c1b9827101de1f1421281110a6a00145e443899932325c1b9827106ca26ea138cc99192e09c4333833919220e246498365071d0e2607783891792008c2e985af0716062464a831b0936327c1db861a871f0ce4648827106d6326464b80ef0722324c1c48bc900460e3c2e74391867232441b58c99192e03bc32e866d071f14d4212838b88b2113c0828c6084e33ff4138436587e60fdc64d835d82ca30ba138c66704e10cfe1398c9484e303bc2228e99193503f676d811f1b9d03be0778c9681ef0354057c0af07cd03be077827101e203f401c80b71c0d03be13880ef18c2051460c833f185e03dc64c40fd81de31840ab80fc84e30cfc13880fd81fa2f22138c271192203c401f867e867f03bc197c15718c10c865d38c9c862b2f24187c37f193109c65fc808f01e20c3c1b5836d06f6324c5e48c9d041e01a41088c7d0032323411a8689175a177464f85b904aa09c2187cbf9061e2f2401880ef18c20c2468a86330b9638542188bf0861f2fe418a8019007a31f464e8031061e084464686890bb2177c33085af0796327c5d68fc919250c565fc80f100d23274187c389193217446494309876a04160ad8c9a81df0c240778c1902023262077c0f1020a2f2401d8069067202a4078864f02c611dc07740dd87ce193c06e8e8a80030fdc0004309993203ec61742fb8b9e2b0a176c38519390b9e1d88c9485cb0df41bb8c91193a2fa464942d982c23122082c1051931) (ReplayFast.packedGroup 6 0x9dc80287a50d96178c27282eb0e461c9410b81931aba279c17980a30cde31da049c08b011e0c144f580c7120a12cc2f689e5036e154404940a7811e031c482808b014e278c19a807513b5029e05a808b011e0c144f580c7120a2d7c0db80a6811f023c4f58f1f0115023e04789e8814f1b544e685530ae61b2c2f18b971c8e278c06389050a562d7c49688b6811f153c047808b0c9e2bf419289e315de279a047c64b0d7e34d44e6808f1cda275a047c4f113cd022e0458f390116279405489e90986029c4f5808f0aa215c4360863f203606dc0638905054202d45cc40a9814e27ac047808b09ce0d0c15289e6814f022c4df84c7014e3eac2c480b11e220d1c4f288731399029e04584c7011e352c054408f811e27ac04580af098e397c05340af811e27ac6ce808a811f022c4df8417050d022e4df89e3011627ac08f808f0f4a02bc20b8ff7139a0a445d280e90d7a07f40b382ca815f031c4f18905011627ac04787a51c8e043c05a8105135e14ac2bb88b70d821b2c34a85e31bde06dc057410583162b3c082410f821e26bc325852b0d8222dc79d84aa821f363c2958577036e22dc36585e3019237ba047c0c713c6022c4f589bf120a108c04789af0a5615dc45b86c10d961a5431f85e316be11a40db81c3037a043c014cb61005237ba087c5770d96178c360863f0be21c8c392883d1aba02ec7a482f3093a10bc2ec86050d1203be093813c811f023c06389e3011627ac48280ef020b14ac45b40ef81163c144f5408f811627ac07880c713c6047c482852b116e13ac13a8b5f036e3f945b681fb007233f2045c0c7120a278c045808f13d2037c45b81bf162e27945a8827f1a5203b62b382a681bf167c2ae8159157d02be2b089e6811f278c6bf80ae8117397c4f180c7120a26bc4df808b1afe27a44f284f704b622dc275856701be27341ed832d0daa2e940768337073a0f0c2c1841f010204bc04740df89d613dc39c869f0146279a045ce5f01be1e9408789e913ca255406389050116159430089af03b60ba40828cca81bf037c077410f899a03ba082cb8b06321b5c0808b6e81df352c0ed8f9a81bf131c4f184cd13d22794063890512aa037c1928e531c8d037e391872516ba1a6c2f08de901bb2d7434a86b10d2634d427b8af51f1e36945c585d50a31035e5f384d10b0202447cd40af8c4a047c4f5408f8b0606cc125408b8f4a023c04540a983b60742053c395137e27344f28095869e0d9c670408b888a022a048c59f03b5022e4e6895501b603c4045858b0b3e26bc0ed8a7b186206e441e408b939a255406d80f10afa14ec0458f1507d1023e3d28955139a036c0b18167011730e421e89d6810b27543d780db12bd020e264802a80ef06ec535407589c20b1a02fc3b504a6026c1694051818e1dda027cecb0631011e02380f6806b0e747fd402fa0222a42016c4eb058100ae6cf8343035d009e1e386ae804b409c5f9402380860d0c27380cb0382020c1d7400386d61cf43278bf51d5609cc01c80028033007c00c81e480230b7c2cb4009870a3b02003c35718f6348a002cecd18c50006000800700ea0bb46484001801200040028a948013001c1b0831d000a00041f6400580122f2464b8095005a32540038c9d17d2327c1de80011832009c0028c6101de32641bf805f0ba616bc1e4844f0209002664e800701520e1c189800518c200fc0348113185e0cfc0008c19013e00b464a8c97076201c40778be90422327c6468255013627da003c007000a0cba003cc93185e3ed4649802d192a30bc00382f70056325a003c001183203bc33681a91dc500160048c91000a00040088c2f000e008c64b8c93004a00ae1b98c98804b00b464a83111bf6325c0128fc280470c4c36a8360800f001c64b84530132000460c80ef0c2202bc0be4011800e325c22980990002306407780111bc618445cf40118002306404f80091922001400380ef1dee2e741f88b3d192500260088bf9000e325c229802d192a0eec0778009179202141928099079219f4290802302f900160038c9708a602640168c950776000460c836b000a324401a830d0a3900160158c9300222fe40038c9708a60012015c36b005a32541888007192e114c04c83bb079219ec0128dfb1f8500960158007805a325400383b1192d001e64c8c9b02d600bc64f800705ca2f2464b801101162fe2003cc991936000460c80071792009c0488f6f0b9e14840128459192d001e0478c8f00ee001c0278253014e3232003cc9b02d60004028800700aa30bc649801117f2037406b8c9080ef026464b404f993632640008c19009e04b416c404f805a325403885b30c1a03bc3268c96805f00bc0088bf8805f326464d816b009e00bc5e4808b192d013e0478c8f04c232640168c9500e2000460c80771792013c013809115b23dba03bc0751922023c64782611932326c0b5800101ba324c02a8c97005a3254038809908b201dc2c840dd870e1a1c15c40d7805a32541868001183200d4077832b0cc617cc05f80af825a057462440a980020fba03bc5af00ed029e1088c9c811f059c64d408b993200041b5837906e600e46488c930d0e0462044c619094618d2008c001183204dc008407580023952016c02d17f2000449c402d8002306409d8011811600441078c9c802332740458c7d0002)))) (q (q (ReplayFast.packedGroup 6 0x2d4c14e405f804a0304013832500be029c0e28b5c814f029c2cf8581065a131c4e740a7804a13dc01385130b3e160458b832d09a2131c76089c1069e143c671405f97ce009c19280250156017c082820880bf167c1968b17004e3b0405380251b06017c7878795051a260a055c59f0b02131c0138325004a167c58b832d1b0602ac2328b5d04123e3c34985b5171a112c7d340ab81ae260c70d8994814f167c2c080a704220c1c04a8e46814f167c2c084c709a2009c053859f065a2c5c760802509ee098c19285190d62092434a8b5d1381029e2cf83071c8e04740c88ed8804f167c55640258b3e15f429d83e70b3e16042668be701be0c9401380250182167c2c0857d0a9a2c5c1968d83098e029c0558a6d1512270421d83c70d5e2a1a055c0ab16b62c7c47340ab8d3617846fb81bf1ada22a2053c9971506237c14081bf053d009e2cf857d0a6e02540598026812b167c72740278b3e15f429d83e7064a3f3401280c10b022c5c1968d8309a2131c760802702d6029c04a8a6d1336220c3f980ab138102565c288d51152203c04a88cd0157036c0e985fe804f167c2314025818e009c58b80ab004a0462055c59f065a360c81381650239009658b812d004e360c47c859f0afa14ec1f483e700923f34411832d20461ddc06a80db083202ac0908c2703be04d40124027818e022c0968b170876167c2be854d0a6e14ec6c489291b8a3f444858027129104b62cf8b17065a031c49a411d8322167c22f411997ce24a2085c41119e5041621a8a9281f310543518cf2818302d42cf828e8163131c47b40a79a9a03e403440a59382107408c4043818e2432011c043014e008c1ac804b014a108c05883251f6e2d843bb852b1d9102c605380230086012c1ac80a51e6a2c22052c79f083626ea025c18d018203240a681610d99010e053802306b2073c4e08417022e29bc7e68533055a28445388e8311a500de4e0841714b5008e01180a70216154c20b85730d7e34d401b884315de0c94021885d176e0b144e3404387de02dc0494037885e277421785530ae61b043528695082e106c57785610d3a00dc025821d00861b845db80b10fc9010e03d855315de0c941f780cb0ae61b0434a8561036e0f9c2a285410a761afc0b9827f1fee07dc0da4023808602940118866814b10bc0118a5a808702940538417008610bc01187410e862edc0588a7e8087010c42e81a510dd010e0118bb7110e10f436940238046031c02140a5820a106c20b80a5085e2214011875a814b291c53e8ce7014904160bb886a814f041405341199c822702082c08b0ade10b420e841313763a3c2e440a7814e0f5c133841716762d8c53b84ff09e221ec5ca82ae814f112404540a38ac2242a027cf410ca61ac422b404d802204ba023c5670ade3c7c7aa84c7009a160c2be401180a200445f380c70f3a01440088777008e1e9c02787ad060a36e43c484350bae35bc0df8762809f01440088d9b0f521e742ce8f531eca013a023c79d00a2366c3d4859d098a1bd42bc87ad0a72159c3c48d79014e1d8a008c0c700221dda021c3430086011c79b40118f461eac028859d085e1d3408287a7002204743d680a30231047608e86950d6213c47428fcd0f39041627383430d420fbc1d78541029608a2008c051002204143d6411d8ac2031c0df877682330bf43d4405180a204643d340518f560474028812d0d821a946f38e630f51047602883971f3d014609686c700a21eb43cf87ab023a1e842e6846d1e721ea2028c0510dea04ba028c051025f043c04540518f4e1ebc3d5812f00a21d8a097c12d0d8209dc09940518a560142096c64b0f5d047608c8e610f4d046606381eb0f5e1ddc29587630c961b0435286950a9e06043d5410f885a1e8a082c09509d60414087824d156d043e76182e8820b004404a855d0dd216742758105097a0e9c7618f650f3e331465184f106a104165e1823e81ef03dc1f740958b3a02541968768812b1e7c00887730b3a0d34568876f0ec20254349863d16ba0c9471a83ee812b16d439c4011899a1e7c082819d0ed2004404a876e802304140ce87690ac615647f9851f04c613b458a8d7f0eca00443b04105899a0802058c64b09e2399c36384311a722d8c12985c10162145a051c4ff09c636e405184351c3102462ce809081b306e4618400f8b06003a06bc1cf138102be19b806480bf2704559870d0e16130c26384b5138e25f44bb864b1b5a1b1c2e080af1052192c36385c109ee34e46d68e6b1cd210c402f40b181360ed416940af886a13dc7a588a31d0a39a44b0844b182e25ca054c46509ee1b5c36c86db0d2a18242e08b5d171a0db428b40a78abe13dc16f8ea081270ce40fa8da31725022e049808b014e278c08f80d713d5029e04580a7012625540638905011615542b986c10c7e0362053c39513d5024e045808f099e022c04780a713c6024c270833109663972049c093135e023c05389e30b461b72053c08b011e024c4d780a713d6031c4828b5f012626bc04780c7120a06fc29488b6814f132c5aa4093818e2414047808b060a27ac053809313c614ac45b80a90ad602ba054c0a70126278c054808b011e0c144f580c7120a14ac45b80af84ee133c28885228153031c482808b011e0c144f580a70126278c32586c1095606dc267852b116e) (q (ReplayFast.packedGroup 6 0x13b468f811681a7034c2238431078901c622380c700e201bc40e4071888e00944f080c702120f54223802500e22782084c89700c224ea069c447018e2074223802513c200dc00e83d500de01c62958e8680df00944f0854f00e206dc0694037806e00944f0403792a600dc0638109120500de03d80c712762634437811d00de10c45ba8a73016a02ec09c86d50fbe00dc0c88c6880df21bc049806e823b0b3c063893b10de2dd405a843114e6169469e83e88127024c54f411794ee13c415740ed8562002a075c42d1329035e1bc806a810f27fc27889fc80d7031c0758025010e01ac50380d701d6171c2ce806b01da14ec2a6856707d225dc05a82df1ada18f431f8d350ca61664082c6ad05e103b60758d310b8d035e075806b1cbe24a2043ce5f01d501ae04388b101ae021c528811d138e1c640358f4b138101ae035832516c1035e06b811d138d035e04388b109ee144c247810501ae03b416b828b0b1d03b64b88ad101d5035e075859d106e3d2c4e0802d1389021e08b8121138e021c07580d7151e06fc13f80ed129d048604380eb1afe253a08ec62501d5021e0e789c108ca021c08b4105820a045e06388fe820b045c08289a90b0a03ac2c6811d155e271a08ec11d09d622c208ecfe704b5046627b825a822f139c4e04105804a03ae528803501d611ec06b406d961e01b45fb8c0281a7139c5cb834301a503e636a8116819f033c4e882791a2500c612980310a4202ca07ac6d501631f9c058864e81d722c406389c9138214ac47f408981ba2e8a031c063011103a6031863a81bf018c25140dd80c6103a060c063073502ce0318124815f018c6fe40a780c61272043c1bf160e149a039c8dd0a5629fa038c5730d8218fc16a82a080df10c4539406d961e01cc1198c80801f0b3c00781f280d70374031c06b00c61cac34e86a70d8617ec2bb8b1f1d46008a035c72b00c61aac035872d00da1ca4257872680db01c403784de80d7018c038806f0d32192a031c063085e1c82031c6ed0e5e018c043806b0ace02bc053807100de01b416d8ca91756037c161406d80da01c462a815f00e2331a035c0af014e01b4038806b040a0ba405986f90e0e0b7c62e8c1102862abc396826904fa3302059c733085a1cc2057c717015e02cc174816100da2bec38340b3814e1c5c37c80a701662eac06086531afe1cb413482ef05b6077406fc1b104490306035806f0bf208dc6bf872c816702bc0b080b2815f02bc03785eb195902be06085eb01be02bc0a086d481bf022c21d871c8183029c113806d00de3144626808b089e313a059c06f00da312a053ced3010217ac05382d700d601bc5608aaf0a19029e0408ad302be0204053808105ae05840ad814e815f01ac0378bfa814f01ac0378c0117fe164c5fe40878b3a021c777807100d601bc0408ac10bd62b22043c59d010e2c040aa81e0810f018c06380870b3a07d2043c6fd010e1be46de8717014e083432b80af09c61cb2057c59d1d962e6a053c06b00de08e439382370dea1cb2043c59d1fae021c2ce86d5028e118a043c6df010e1c7420c871a810f0d3438d871d00da01ac3948367069e304c0a18c5e80c700943974061818e14ac0f4401781e217140308063002e055c07a4017810e02bc05384b9098609ec321816905a2005c1ec81ff042502be04384b9099e09ec2d180b305fe350c05740b3810e029e27182f480c701842e284b9098609ec2d180f10cf22afc03182d1014e005c1ec82131f4a2d32053c163168d01862e284cf01e200e45d38eaa8093110c327866707b611740ab8407059a102201ac39d07463b4a002c2e90009007633380c1003a029c02480b3006a15b41ed80611642069c17083230cb5030600e80c7067501865798086803b01240eb8035003a1b54030864e803b01241ed8e230182037c00e8087041e080c23a40df8a7e15b47708ae1057a021c10784a881830d7c770816707b60124711856d07d2072c0e640498092029e07483db0cce193c1f48345014d012633386d50fce012432780a7806a15b41ed840b163a0c4c1b1806102ce3b82030c3db164201847d080a6809300d42b683db01d6193c0248069010e0c5c01081b31486031c05840b399ce1f9c01a83db001e38bc59084710786048a058c0a701a900d6148829307b600d2053c339014d02ae0ba8148814f029c06383dd066d029e00d801d1aa902561f7803f1fb9017e1a08de8804f078c30940258b3e160426680c7004e167c2c08d83012a02c402f80271b060254012859f065a23c42c080a701161344477834f020a3e42053c0271b0600942cf832d11e2386c5f388ee812b2f9c013859f065a240401388ff00be009401380950eee386c045811d086a114448540959b06167c1968b17018200940138be7014e036c04a80ab01163f3440c842f124502ae21d80f8814f009c2cf832d1201025607880db0155017e063809500be009c01280c1162e167c1968d8311f61ddc06d80a701570d3c20c82bb18863c546124095804e2ae47528095104a10c4045405f804e167c19680c7126d009e02f8026814f2f9c4e3408d84a2023202fc59f0b021334053805f004a167c2c08b17065a13442638ec1138229c41a7823b0fee0254542846b1515029e192805f0182360c0538ee701be2e1445640a78502009423283250182) (ReplayFast.packedGroup 6 0x2c19c83e7153e03dc2a28b2880272a7c05a8041002a199c022804d002634a47398d90809b2a7c066804100162072022c00b10ee010600580b70125002e1ac833907de020c19c8e5301a2199c00a80fd0082111405a8299001e002c0228c388017008c00540418cce111400a807501fa36bc1748040808b0144216807680830afc666400b823e373c0204005801602ac0c980048083047c2bb89f10d821afc31f8d351bb6361c48540158672199c022804d004600540338cf5097e03ca00ac0c7009e0ce4020801501ed010602780c7153e011406a80411e9d013e1ac8036809b0ce4022804d00ce394c54f80cb01863fdc1f3839d075e36ac0fb85451b4609047588212809b031c02680591e3e21da026cf1f0cce0d64027804d099e111476d8cf8809f031c03284451db62e0a026c33907de0d6478f85a70cce111476d8045009a013c03e80c5029600841d4824e809f011478f835b1d66141c546814b055101367a78045801e13ac2c481f5085a022a015c1cf00160134015807900d6011421180f90f2a02d45ba40458056013403c8d7d008a2dc405a800f0d7e1a0c36a856f139e17d4028404da04601e474380f1005601e4175812b05a2062c6b98fcd019202940a6815d001e373c222804d187231ac6f08b710066027c05f85ef0c1e10b40bf404d80f203aa022c07912ad00de009808a805709ac03c8906802710b4007c00f135a0094009400f801e034a008c4f11215003e0098011006e0a540074011802600ac022855b050200dc007859d009a004402d404d8026166c027802b008a0b7c1408037001e2d0c6b782ab04c606dc0df81e711ba085402684bd11b1013e0098045006e003c02782950b3a032402d8db7167d016e0078d730026397c52e404f805601142ad8281006e003c008c4651ae200447294045802601146bf8013008a3c7c0098037008a3b0c027800f00d635cc53c844514c2040c085404f806e011401580131d86003c6b98e53088a0c9478f8e5f00d6013c0268f8f158e112c52c404f93a229d452e810a808b00ac01b8013008a18944c940458026011472f898e808b01144c5800f009a10ec6b9897e809b3a74104404580261a2c007403780ba0134015803702f206fc022805b13be004c6bf8952808b00dc02e804f005500de015808b0026167402e81bf008a00dc6bf801305fa36044c7853b08ca0fa41f380b5064a3a34150403780ba004c2ce8045006e0d340374045808a37a2037c05d132604644c7405d916a00d4007405b85020b7c320402b93b2016c015800e80b7131c00940379d86004e4f08037002614ac06940138026003c73d89d8806f003c45a80371e96276201bc00f116a27744f0864b0d821a9434a854f0301004e007805b1e96004c02d89e10c961b043528695001e031c485805d02da24ea009c00f00b6278432586c10d4a1a542a780131502060453f401393c200dc007805b0c961b2c2f186c10c7e1a544d6801314fa2d7c0db802880272784007805b1cce098c009405b93be27844ee8e6713be22d4134805a80bb028c49d405b935a00de01b89d913c2003c02d830105b63efc5bd405b93c2018445a89e10c961b0434a805b036e15844ee405b84ea3eec0074037806e3be44ef403793c2192c35f8d350d8e170401b808b0512277201bc9e1001e0b442d2818f1dca2772008c3d1064a36ca007c00f13c23d4476189531ea21674008806f006e011616f863d0c7e34d43298105161900de6b680b500b900460638f51001e250476188f3002201bc6a98f97008a01aa008cbb71ea1003e7a880370022016c32586c101a63d0445a807300b6003c03d864b0d82034c0388b5f1fee070c0de863f0d2a03b441d89ad0e3e3d2413280b703ee01ac0008469011101ce7a8800f0c963fdc00d812900921b2c2f18023107626b4179813118b101c67a88bb713bd016e4ec80370332013201bcf51018e03c401b806b00b3289c0494037806e278441d80d30176153c211807100e605bc6d08655158a15d426e8d9304a61b0435f86c905060a142f886830b863e1c08681070bce016402d813d024e18143038de3014e02cc072834b087e2d92039cf510a9e003c50d86f5144236840db8f930686139c50e82a5143d01c6211883b01a602ec007864b0d821b2434a85f10c7e3d0425585c31e9218dc0e1807102de26b2038cf87021a01c423480a680e3176430285f701dd00de7a886e9006e218c20c836b00e20d9c779887080e30d347a8405d8b3a0a3a01bc06f1ea200dc2ce836b018e03c41a6832d00ba3b0c53d897f051a263a037c00f135900de01b8ec31ea100de0638037125e106407888f301b6409c61b4045927e131c25e893b127a02a45c540378dd23d42007c03700e201140478071008a00944f0800f11ae034c2958ef914e5011603780730b1a0424069800f004a278432586bf1a6a1b1c2e086c10d4a18fc1758d871cce13c473e809b076a01141cb84db09ae1c7c2988da9053501ce08485a5004a278403784f11e1901be069800f00de034c007802513c2031c03984e3137a2a441d1804482130424069800f00dd0426069800f004a278446d852b14f9034e0638902801f003c06989de801f042400789d9004a278432586c109d609bc4ee410980e2022a069c0251e0a2782038c02513c2111c03880d316c6))) (q (q (ReplayFast.packedGroup 6 0x740218005008a06fc21e8bbd1ade13b422d802a8023000c011803b002e06fc6b186d90d6e004c0028045006e012c0288065088e0184027806b0256015429f85470a722ec40088021013a0c945508e2d15da00bc14180bd0d2603042198bbd07fa13b402c84990a3d00760428036802f031c0204005818e3a8c0028e61003e06dc36a8003090a1a6c2f080b505420102002c01f0106007c0098025002e021c73080c7000a021401a801d00060f6c014832507da02d47138467004100a601a801d0116017c0398028806b00fc039803c803b022c039890c800b007c044801f010e007401a804900090076043801f0c9e398400b80250006004c1ed807f05460ba42698c83199615a4026806f080a2f341088be91ba1005e00f8089003e005c043801f0a26009400982a305d2333c64184b9199e023c01c82110416301400e8cb2811f2f3403a8079198619ac6624025818e007c7308003190e009401a803b037e0102041c03500450096011801f8daa0e741ed8f310aca40846c0801306c612f400f8ed51f4207e428684a4803f15941ce808f010e007c810801306c60f6c79880c71b020094041849f05d2022c22a819318ea076411187bc811f15948108013056a356200fce5f07b635c400980c70aca007c0738ee8811b01bc5e840899ae6008a043c77f006d02160128fcd0045005e00b805081071b540ca8583015901fe6778d0f17ae01bc67a406b869601aa03ec36d00d501ee1b9806a80f30dd4035407786ee01aa03ac37b00d501ce1e3806a80e30dbc035406f86fe01aa032c41900d501861a7806a802f031c00b4023801e10bc011405d848a31141fa8d1c80b70e34639806a804f009c035402f850200aa00fc01f005d000e00189f280b3000c043405780060212027c00313f10136001894a808b000c4ea4043800626e2020c003121d00fe00188e8807b000c471403b80062302018c00313fd00ae001895e8053000c4d340238006211a010c00313f9007604680008007073c00e80031d5900760e7800313de00744f68e37001d0076009802b00420d141998dab006207ec007877f0052073c009802b0c961afc01183fd003900c60e78003207500a6009802b00420ccc5c4853b068a01ac6b88069049100863278b611ca6004c03580211d562fd401c8258804300a401081cf000622e2010c1cf000600844d8864b0d8e170474281cf000613c44f74029839e000c4f84021806e01047e690230052004c06381cf00422e040324029818e03d2010c06b018e000c01180b101f1007600189ce8037025c0184011843e152a001c01b001e004c0358011023e192c36585e30d7e1a0c36086a50c7e1a541588003045a00740118029004202d47f684ab038606f401d8b1f08d20c94217829d16821bac41c828503aa037421384290c3e362c5b281f110820dc40fd8bc48077004432586c100061b2c2f1802920490086001864b0d821b2c2f180110052003c34a803f00223acc001811f0c961b0436585e3003a008c01486bf09d60fb41d7853b0a920f7c03f8021003a003c217883903ee0ff2014c2d70102054c040863f0d2a13ac05a84ab075e0c9458f80288037004c00d803b03de047c001864b0d82004400d801d0046003c14b8695007a00fe1928b1f157900f66148cf507ce082c5d9401b807a006c04a403d80ae003c009806b023e192c36385bb0d821a54001803d064a00fc58f8043003a008c1c1801f002601ac08f800313a60d3c4fa8bb11cca0be455e40439d66008201ec003008600f40e586748087000c02180810252000c08f82b10c961b0431f8011002601ac01c8045009a3724000819f00b6008c027829d050a0162027c00100d60ac466b8c590142013a02dc3d30455016666b804f80a60c9c194808904a232ea026c11f0026000c03f864b0d8201ac008863f056208b4026820b0002014c0cf804f194e306c6528c4b064e0ca412880a10111013e12b83990c3e382c72b404d842a07dc33a4045847a081c1088001191633646118c5b195e014c0cf81c3064e028412b808880873dd40014029836e3eec13a80291369004632586c10d2a031c05181b70d4a242c0018467163e0c940cd82428007000c0088043008a013406380170ee22384789903e809b031c00b89bd0ee1011606382b70087000c03c864b0d821a542b081b70ce2004400b804300c20f54789810f0ed5010e008800304f6192c09986c08023004445f8011117a192c36385c11cfa000c008864b0d821a9434a82eb117a15847c18f571ccd004632586c11e82011402180c70021010e32586c11e82010a022c64b0d823d040218003018e192c36385c10a32145c04d86c11e821a9434a82eb12163cb40514003818e013402280030a5624341348e671215013602680c711f901362958045915e031c448800316be06f432586c70b821b0435288bf0dee22f473386d31cfa3e0c13683b50c59000e0228d190d2a138c009806b018e000c0308f410096242c40f8b1f064a01a432781508007004c03582211a321a5401b804b009a0c947558bf50006052c75983a2809b2c7c72d4045809a01140df8fde809b031c1214045818e192c360863f0d2a158423f85310536242a020c0130055002e7cb800a8027002c6c4853b1af5002e0638013002a0104022811f00163a1a009c4e70026) (ReplayFast.packedGroup 5 0x335c3188cde801f035c037807b179e18c45e84003800a000c0168fb08007031c00180250026005c1b3815902b6003c0088d0f1dea0fba008c049002210f401f40138026010c0128019004e0d9c687805a803300940188043005e004c0ad802902ae00f428785890b1600641c98ed3006a0c6c01c8203040e2a8a009c043004a00dc0098026806f008c29d9014803300f401d803702ae031c0e78019004614ec08d81e50346405410c40378032008c29d9015043500660218031004a00d401e803b018e073c287815702b6008c014824702b2055400c821503fe06ac29d802f0b163804034803707020fa200cc01917520da401c403780da00dc667404d813603a2025ccc500f6332a01cc02b00710126025804900de01ec5ed404b97ba340c03b8d0a80932f7c03c8d04808f31a403d8c648073033c01c803f00ba2d12008c011008e2f9403d8bee808f01bc03c8d1a803b00740b84003808e000a022c0910005010e78880028083007407f403f803a0cf201ec625000500ee00e827c807300747b44037803a129a01acf55000500ce63880028063354c001402f8b02000a016c59d000500ae00e82e8805300740c940238afe000a010c0030842000c206806709a20e4a00dc0030046000c72f801f19d6337403b807117a633bc66a802b0416083c1d28c8719ca33ac03b8bd3005200bc00d811302b20b7200dc02f077233ac677807717a601c41088cb900020944014802118ce025c00d8c3505ba0fdc57b815f18ad006e04b83b9032e094402a80210222058c60f8cc90066037c01680630036142430b8f3d165e1acc05c81c8805f33ac677807717a6084465c800104a200a411786231c5206a40178c67012e08c2017c0210226045461a8c1f07ee0382016ce29046100ae0018ceb19de01dc5e984cd19de08446048cb9041e321c1058001032e3b44597850719e100a6675802919ba01dc0388bd31a1e3352014c01f004b397c00140218006031c0108c6701e233ac07d8101186a307c0028f1518e2011a011c4d119dd0086001815902b633b43128e5f0a1e3b5a00fc0051d821bfa00bc4d10005004668b8d2100ee2faa001c1cf0046005c01b80110076008400f80030062016412d4021830a1c22008c0130022000c00284eb01020ab412f8051008a01940108ba116ed007e00e80428023004400f8005008a013c00980608023008c00e801105ae0a8c17481ed000a015c06c4021806200b4010401f8046107c2b582910605004600b83490006001401d80450026018402780110a8a003c00f8f410dad004600b8003007606fc00280450026018402783491ac6004436c800f003f)) (q (ReplayFast.packedGroup 4 0x340038001001e06b41a9400f8fd23e343f74001800200340078003005631ba007c00902ce003400b8cce800f00340048017005e162c00580010042000c012800f000e059c667400f8372058c00e8c62800f002401080170016000c0128353000e1faa006c009002e00bc000800d008a005c0018006801b002400b8cf50002002401081650016005c0018c6d06a6116402040098006009400480331d82011c00684590115003601280091d8200f466f801119ea083c105800c801300940048cd700fa0d9c66f4009804a003a000c025002a00140008009001f035c03d836719a500260008025002a335c03e800e800300d40128015000a004c1058001041e084401e80030012011c00c807b0019006604c8053056232dc6428251045e38a47688c07074a336c1d880ae8027004c0088009011a337a009c01301ae01bc5e7401399ae01d45ea401180f601e45ea400f803e337a001c011000603c40098017004a006c0078113041e082c0008019191230dc0cb802706ce0fc4071802b1995009e012803d001b142c00640198036009401e850b0026005c03d8025001e082c000821100060454089801101e200ac00f804b04ba012c6198ce3183a32dc15983b7009900460018013002e009400d800f02ae04541058fca801f003c5ea807500f2) (ReplayFast.packedGroup 0 0xd80050006073c01e80090016005c01080230a76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24005 : (runProg 6 (evenMask 217) (s24005,get4 s24005 0) p24005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h79 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s24005 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4923 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),Z5589,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2214,Z6981,Z2214,Z2214⟩,Z3437⟩,⟨⟨(R u102 Z293 102),Z5040,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u57 Z1239 57),(R (R Z5832 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7512 u28 28) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3703⟩,⟨⟨Z559,(R (R Z5331 u29 29) u93 93),Z559,Z559⟩,⟨(R Z1655 u92 92),Z6248,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2837,(R Z7771 u104 104),Z2837,Z2837⟩,Z4293⟩,⟨⟨(R u79 Z785 79),Z5474,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1839 u52 52),(R (R (R Z6556 u28 28) u92 92) u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R Z3123 u92 92) u108 108) u122 122),Z4792⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4946,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1047 u29 29),(R Z5629 u109 109),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2261,(R (R (R Z7133 u28 28) u92 92) u108 108),Z2261,Z2261⟩,Z3501⟩,⟨⟨(R u1 Z392 1),Z5209,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5988,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2658,(R Z7603 u52 52),Z2658,Z2658⟩,Z3787⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5354,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R u65 Z1703 65),Z6316,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2926,(R (R Z7843 u104 104) u108 108),Z2926,Z2926⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R u1 Z830 1),(R Z5499 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R Z6640 u108 108),Z1897,Z1897⟩,(R u126 Z3304 126),(R (R Z4817 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4974 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5676 u117 117),Z1114,Z1114⟩,⟨(R Z2423 u15 15),Z7262,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3566⟩,⟨⟨(R Z465 u42 42),(R (R Z5233 u29 29) u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1388 u92 92),Z6056,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2704,Z7699,Z2704,Z2704⟩,Z3859⟩,⟨⟨Z683,(R Z5395 u109 109),Z683,Z683⟩,⟨Z1754,Z6392,Z1754,Z1754⟩,(R u121 Z2959 121),(R Z4625 u109 109)⟩,⟨⟨Z883,(R (R Z5526 u29 29) u93 93),Z883,Z883⟩,⟨(R u7 Z1996 7),(R (R Z6754 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3335,Z4840⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4998 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5793 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z7413 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3635⟩,⟨⟨Z517,(R Z5294 u117 117),Z517,Z517⟩,⟨(R u63 Z1562 63),Z6184,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2809 126),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4017 u109 109)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5431,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6472,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u57 Z3034 57),Z4769⟩,⟨⟨Z908,(R (R (R Z5564 u29 29) u93 93) u109 109),Z908,Z908⟩,⟨(R u121 Z2123 121),(R Z6858 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382,(R Z4878 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4929 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1003 84),(R Z5594 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2238 u108 108),(R (R (R Z6996 u28 28) u92 92) u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩,⟨⟨(R u7 Z335 7),(R Z5047 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),Z5854,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2608 u122 122),(R (R (R Z7527 u28 28) u92 92) u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3729⟩,⟨⟨(R Z570 u28 28),(R (R Z5335 u29 29) u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1659,Z6264,Z1659,Z1659⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7780 u52 52),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4319⟩,⟨⟨(R u79 Z794 79),Z5478,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1854,Z6572,Z1854,Z1854⟩,(R u126 Z3201 126),(R (R Z4799 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4954,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5635,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u46 Z2304 46),(R (R Z7192 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3519⟩,⟨⟨(R u65 Z415 65),Z5217,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u122 122),Z6004,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2663,(R (R Z7646 u28 28) u92 92),Z2663,Z2663⟩,Z3806⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5358,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1728,(R Z6332 u104 104),Z1728,Z1728⟩,⟨(R Z2930 u104 104),(R Z7852 u52 52),(R Z2930 u104 104),(R Z2930 u104 104)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R Z5509 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6664,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,Z3317,(R (R Z4821 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4979,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1126,(R Z5685 u109 109),Z1126,Z1126⟩,⟨(R u46 Z2455 46),(R (R Z7322 u28 28) u92 92),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3575⟩,⟨⟨(R u106 Z479 106),(R Z5243 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1392 u92 92),Z6080,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u84 Z2708 84),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3863⟩,⟨⟨Z692,Z5409,Z692,Z692⟩,⟨Z1765,(R (R Z6412 u28 28) u92 92),Z1765,Z1765⟩,(R u121 Z2963 121),Z4735⟩,⟨⟨(R Z888 u20 20),(R (R Z5530 u29 29) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2052 u38 38),(R (R Z6808 u28 28) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3351,Z4844⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5024,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1197,Z5799,Z1197,Z1197⟩,⟨(R u57 Z2515 57),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨Z529,Z5310,Z529,Z529⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6200,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2816 126),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4055⟩,⟨⟨(R u79 Z754 79),Z5438,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6492,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z3058 121),Z4775⟩,⟨⟨Z932,(R (R Z5569 u29 29) u93 93),Z932,Z932⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z6874 u104 104) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3388,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4933 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1015 84),Z5619,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2247,Z7003,Z2247,Z2247⟩,Z3471⟩,⟨⟨(R u7 Z339 7),(R (R Z5194 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5869 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2632,(R (R Z7589 u28 28) u92 92),Z2632,Z2632⟩,Z3756⟩,⟨⟨Z574,Z5340,Z574,Z574⟩,⟨(R u1 Z1672 1),Z6284,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z7792 u52 52) u108 108),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4345⟩,⟨⟨Z803,(R (R Z5484 u109 109) u117 117),Z803,Z803⟩,⟨(R Z1867 u104 104),(R Z6588 u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u63 Z3229 63),(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4962 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5640,Z1079,Z1079⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7248 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R Z5223 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨Z2694,(R (R Z7651 u28 28) u92 92),Z2694,Z2694⟩,Z3827⟩,⟨⟨(R u46 Z656 46),Z5383,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1741,Z6348,Z1741,Z1741⟩,(R u57 Z2946 57),(R Z4439 u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z5515 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R (R Z6684 u52 52) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3321,Z4829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5696,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2461,Z7340,Z2461,Z2461⟩,Z3613⟩,⟨⟨(R u106 Z485 106),Z5278,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u126 Z1542 126),Z6116,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u84 Z2712 84),(R (R Z7740 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3875⟩,⟨⟨(R Z703 u110 110),(R (R Z5422 u29 29) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1779,(R Z6432 u104 104),Z1779,Z1779⟩,(R u57 Z3020 57),Z4739⟩,⟨⟨Z897,(R (R Z5554 u29 29) u93 93),Z897,Z897⟩,⟨Z2083,(R (R Z6841 u28 28) u92 92),Z2083,Z2083⟩,Z3357,(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5031 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),Z5804,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2541 121),(R Z7457 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3656⟩,⟨⟨Z546,Z5318,Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6216 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2827 63),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4105 u117 117)⟩,⟨⟨Z771,(R Z5446 u109 109),Z771,Z771⟩,⟨Z1822,Z6512,Z1822,Z1822⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4780 u117 117)⟩,⟨⟨(R Z941 u20 20),(R (R Z5574 u29 29) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2189,(R (R Z6879 u52 52) u108 108),Z2189,Z2189⟩,Z3415,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4940,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5625 u109 109),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2251,(R (R Z7097 u28 28) u92 92),Z2251,Z2251⟩,Z3489⟩,⟨⟨(R u7 Z343 7),Z5202,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,Z5972,Z1296,Z1296⟩,⟨Z2643,(R (R (R Z7593 u28 28) u92 92) u108 108),Z2643,Z2643⟩,Z3780⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5346,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u65 Z1695 65),Z6300,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7825 u52 52) u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4373 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),Z5492,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6620,Z1885,Z1885⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4970 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5672 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u63 Z2404 63),(R (R Z7254 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3547⟩,⟨⟨Z446,(R (R Z5229 u29 29) u93 93),Z446,Z446⟩,⟨(R Z1365 u28 28),Z6040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u84 Z2699 84),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3833⟩,⟨⟨(R u46 Z665 46),(R Z5390 u109 109),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6368,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u121 Z2955 121),(R Z4455 u117 117)⟩,⟨⟨Z869,(R (R Z5519 u29 29) u93 93),Z869,Z869⟩,⟨(R u7 Z1990 7),(R Z6700 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,Z4833⟩⟩,⟨⟨⟨Z156,Z4989,Z156,Z156⟩,⟨(R u7 Z1143 7),(R Z5789 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2472,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2472,Z2472⟩,Z3619⟩,⟨⟨Z497,(R Z5287 u109 109),Z497,Z497⟩,⟨(R Z1547 u93 93),Z6168,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7746 u28 28) u52 52) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5426 u29 29) u93 93),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1791,Z6452,Z1791,Z1791⟩,(R u63 (R u57 Z3030 57) 63),Z4746⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2105 u42 42),Z6848,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3375,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5036,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1223,(R Z5820 u109 109),Z1223,Z1223⟩,⟨(R Z2556 u117 117),(R (R Z7484 u52 52) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3690⟩,⟨⟨Z551,Z5322,Z551,Z551⟩,⟨Z1646,Z6232,Z1646,Z1646⟩,⟨Z2831,(R (R (R Z7766 u28 28) u52 52) u92 92),Z2831,Z2831⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z777,(R Z5450 u117 117),Z777,Z777⟩,⟨Z1829,(R (R Z6536 u28 28) u92 92),Z1829,Z1829⟩,(R (R Z3118 u108 108) u122 122),Z4786⟩,⟨⟨(R u84 Z947 84),(R (R Z5579 u29 29) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2207,(R (R Z6961 u28 28) u92 92),Z2207,Z2207⟩,Z3427,(R Z4894 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4924,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),Z5591,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2233,(R (R Z6982 u28 28) u92 92),Z2233,Z2233⟩,Z3443⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5042,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u57 Z1244 57),Z5838,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7522 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3716⟩,⟨⟨Z561,(R (R (R Z5332 u29 29) u93 93) u109 109),Z561,Z561⟩,⟨Z1656,Z6252,Z1656,Z1656⟩,⟨Z2838,(R Z7777 u104 104),Z2838,Z2838⟩,Z4301⟩,⟨⟨(R u79 Z787 79),Z5475,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1842 u52 52),(R (R Z6560 u28 28) u92 92),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u126 Z3195 126),Z4793⟩⟩,⟨⟨⟨Z35,Z4947,Z35,Z35⟩,⟨(R Z1049 u29 29),Z5632,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2262,(R (R (R Z7135 u28 28) u52 52) u92 92),Z2262,Z2262⟩,Z3503⟩,⟨⟨(R u1 Z395 1),Z5210,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1320,(R (R Z5992 u28 28) u92 92),Z1320,Z1320⟩,⟨Z2660,(R Z7630 u52 52),Z2660,Z2660⟩,Z3789⟩,⟨⟨(R Z621 u15 15),(R Z5355 u109 109),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1704 65),Z6320,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2927 u104 104),(R (R (R Z7844 u52 52) u104 104) u108 108),(R Z2927 u104 104),(R Z2927 u104 104)⟩,(R (R Z4393 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5500,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6644,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3305 126),(R (R (R Z4818 u29 29) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1123,Z5678,Z1123,Z1123⟩,⟨(R u79 Z2434 79),(R Z7274 u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3568⟩,⟨⟨(R u106 Z470 106),Z5235,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1389 u92 92),Z6060,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u84 Z2705 84),(R (R Z7733 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3860⟩,⟨⟨Z686,Z5397,Z686,Z686⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6400,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u121 Z2960 121),(R Z4627 u109 109)⟩,⟨⟨Z884,(R (R Z5527 u29 29) u93 93),Z884,Z884⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337,(R Z4841 u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5021 u109 109),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R Z5794 u109 109),Z1182,Z1182⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R Z7444 u28 28) u92 92),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,Z3637⟩,⟨⟨(R Z518 u15 15),Z5296,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u63 Z1571 63),Z6188,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7753 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,(R Z4033 u117 117)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5434,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6476 u104 104),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z3046 121),(R (R Z4770 u29 29) u93 93)⟩,⟨⟨Z910,(R (R Z5566 u29 29) u93 93),Z910,Z910⟩,⟨(R u121 Z2125 121),(R Z6859 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384,(R (R Z4879 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4930,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1006 84),Z5595,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2239 u108 108),(R (R (R Z6997 u28 28) u92 92) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3454⟩,⟨⟨(R u7 Z336 7),Z5048,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z5857 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2611 u122 122),(R (R (R Z7529 u28 28) u52 52) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3732⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5336 u29 29) u93 93) u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u1 Z1663 1),Z6268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z7787 u104 104) u108 108),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4321⟩,⟨⟨Z796,(R Z5481 u109 109),Z796,Z796⟩,⟨Z1860,Z6576,Z1860,Z1860⟩,(R u126 Z3203 126),Z4800⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4957,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5636,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2310,(R Z7198 u108 108),Z2310,Z2310⟩,Z3521⟩,⟨⟨(R u65 Z418 65),(R Z5218 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6008,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2664,(R (R (R Z7648 u28 28) u92 92) u108 108),Z2664,Z2664⟩,Z3809⟩,⟨⟨Z652,Z5360,Z652,Z652⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6336 u108 108),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u57 Z2939 57),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5512 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6668 u52 52),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,Z3318,(R (R (R Z4822 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4982,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5687,Z1127,Z1127⟩,⟨(R u46 Z2456 46),(R (R Z7333 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3579⟩,⟨⟨(R u106 Z481 106),Z5249,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1393,Z6100,Z1393,Z1393⟩,⟨Z2709,(R (R (R Z7737 u28 28) u92 92) u108 108),Z2709,Z2709⟩,Z3864⟩,⟨⟨Z695,Z5415,Z695,Z695⟩,⟨Z1767,Z6416,Z1767,Z1767⟩,(R (R u121 Z2964 121) u122 122),Z4736⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z2053 u38 38),(R (R Z6829 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3352,(R Z4845 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5025 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,Z5800,Z1198,Z1198⟩,⟨(R u57 Z2518 57),(R (R Z7450 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨Z535,(R (R Z5313 u29 29) u93 93),Z535,Z535⟩,⟨Z1606,Z6204,Z1606,Z1606⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z4065 u29 29) u93 93)⟩,⟨⟨Z758,(R Z5439 u117 117),Z758,Z758⟩,⟨Z1818,(R (R Z6496 u28 28) u92 92),Z1818,Z1818⟩,(R u121 Z3059 121),Z4777⟩,⟨⟨Z935,(R (R Z5570 u29 29) u93 93),Z935,Z935⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6875 u104 104),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3390,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4937,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5620,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2248,(R Z7018 u108 108),Z2248,Z2248⟩,Z3472⟩,⟨⟨(R u7 Z340 7),Z5196,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5956,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2634 u52 52),(R (R Z7590 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3775⟩,⟨⟨Z577,Z5343,Z577,Z577⟩,⟨(R u65 Z1689 65),(R Z6288 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2878,(R Z7796 u52 52),Z2878,Z2878⟩,Z4347⟩,⟨⟨(R Z810 u72 72),(R Z5485 u109 109),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6592,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u63 Z3231 63),Z4806⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4963,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5643 u117 117),Z1082,Z1082⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z7250 u28 28) u92 92),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3534⟩,⟨⟨Z436,(R (R Z5226 u29 29) u93 93),Z436,Z436⟩,⟨Z1358,(R Z6024 u52 52),Z1358,Z1358⟩,⟨Z2695,(R (R Z7688 u28 28) u92 92),Z2695,Z2695⟩,Z3828⟩,⟨⟨(R u46 Z659 46),Z5384,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6352,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R u57 Z2947 57),Z4443⟩,⟨⟨(R u65 Z856 65),(R (R Z5516 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R Z6688 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3322,(R Z4830 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5698 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2463,(R (R Z7353 u28 28) u92 92),Z2463,Z2463⟩,Z3615⟩,⟨⟨(R u106 Z486 106),Z5279,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u126 Z1544 126),Z6120,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2713,(R (R Z7741 u28 28) u92 92),Z2713,Z2713⟩,Z3880⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5423 u29 29) u93 93) u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1782,Z6440,Z1782,Z1782⟩,(R u57 Z3021 57),Z4742⟩,⟨⟨Z899,(R (R (R Z5555 u29 29) u93 93) u117 117),Z899,Z899⟩,⟨(R u57 Z2095 57),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359,Z4869⟩⟩,⟨⟨⟨Z247,(R (R Z5032 u109 109) u117 117),Z247,Z247⟩,⟨(R Z1207 u20 20),(R Z5817 u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2542 121),Z7458,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨Z547,(R Z5319 u109 109),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6220 u108 108),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2828,(R (R (R Z7763 u28 28) u92 92) u108 108),Z2828,Z2828⟩,(R Z4107 u117 117)⟩,⟨⟨Z772,Z5447,Z772,Z772⟩,⟨Z1823,(R Z6516 u104 104),Z1823,Z1823⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4781⟩,⟨⟨(R Z942 u20 20),(R (R Z5575 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2194,(R Z6913 u108 108),Z2194,Z2194⟩,Z3417,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4943,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5626 u109 109),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2252,(R (R Z7108 u28 28) u92 92),Z2252,Z2252⟩,Z3491⟩,⟨⟨(R u7 Z344 7),Z5203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5976,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2645,(R (R Z7594 u28 28) u92 92),Z2645,Z2645⟩,Z3783⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5347,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z1698 65),Z6304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7827 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨(R u1 Z819 1),Z5494,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,Z6628,Z1888,Z1888⟩,(R u126 Z3301 126),Z4810⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4971 u29 29) u93 93) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5673,Z1103,Z1103⟩,⟨(R u63 Z2407 63),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3550⟩,⟨⟨Z452,(R (R Z5230 u29 29) u93 93),Z452,Z452⟩,⟨Z1378,Z6044,Z1378,Z1378⟩,⟨Z2700,(R (R (R Z7693 u28 28) u92 92) u108 108),Z2700,Z2700⟩,Z3835⟩,⟨⟨(R u46 Z670 46),(R Z5391 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u102 Z1750 102),Z6372,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2956 121),Z4487⟩,⟨⟨Z871,(R (R Z5523 u29 29) u93 93),Z871,Z871⟩,⟨(R u7 Z1992 7),Z6708,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3327,(R Z4834 u117 117)⟩⟩,⟨⟨⟨Z159,Z4993,Z159,Z159⟩,⟨(R u7 Z1145 7),(R Z5790 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z7360 u28 28) u52 52) u92 92),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3620⟩,⟨⟨Z503,(R (R Z5288 u109 109) u117 117),Z503,Z503⟩,⟨Z1553,Z6172,Z1553,Z1553⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7748 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1794,(R (R Z6456 u28 28) u92 92),Z1794,Z1794⟩,(R u63 (R u57 Z3031 57) 63),(R Z4747 u117 117)⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6849,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3376,Z4874⟩⟩,⟨⟨⟨Z290,Z5037,Z290,Z290⟩,⟨(R u84 Z1226 84),(R Z5821 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2560,(R Z7486 u52 52),Z2560,Z2560⟩,Z3691⟩,⟨⟨Z553,Z5324,Z553,Z553⟩,⟨Z1652,Z6236,Z1652,Z1652⟩,⟨Z2832,(R (R Z7767 u28 28) u92 92),Z2832,Z2832⟩,Z4253⟩,⟨⟨(R Z779 u15 15),Z5451,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1831,(R (R Z6544 u28 28) u92 92),Z1831,Z1831⟩,(R (R Z3119 u92 92) u122 122),Z4787⟩,⟨⟨(R u84 Z952 84),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2210,(R (R Z6972 u28 28) u92 92),Z2210,Z2210⟩,Z3428,Z4895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4925,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1000 84),Z5592,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2236 u108 108),(R (R Z6992 u28 28) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3445⟩,⟨⟨(R u7 Z309 7),(R Z5043 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),Z5840,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7524 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3725⟩,⟨⟨Z564,(R (R Z5333 u29 29) u93 93),Z564,Z564⟩,⟨(R Z1657 u92 92),(R (R Z6256 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u63 Z2840 63),(R Z7778 u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4303⟩,⟨⟨(R u79 Z788 79),Z5476,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1847,(R (R (R Z6564 u28 28) u52 52) u92 92),Z1847,Z1847⟩,(R u126 Z3197 126),Z4794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4949,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5633,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2264 u42 42),(R Z7154 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3505⟩,⟨⟨(R u1 Z396 1),Z5213,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1331,Z5996,Z1331,Z1331⟩,⟨Z2661,(R (R Z7633 u28 28) u92 92),Z2661,Z2661⟩,Z3803⟩,⟨⟨(R (R Z623 u15 15) u29 29),Z5356,(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨Z1712,Z6324,Z1712,Z1712⟩,⟨(R Z2928 u104 104),(R (R Z7846 u52 52) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R (R Z4395 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5503 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1957 102),(R Z6648 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3306 126),(R (R Z4819 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4976 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1124,(R Z5680 u109 109),Z1124,Z1124⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z7276 u52 52),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3570⟩,⟨⟨(R u106 Z473 106),Z5238,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1390 u92 92),(R (R Z6064 u28 28) u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2706,(R (R Z7734 u28 28) u92 92),Z2706,Z2706⟩,Z3861⟩,⟨⟨Z689,Z5403,Z689,Z689⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6404,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u121 Z2961 121),(R Z4679 u117 117)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5528 u29 29) u93 93) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2036,Z6766,Z2036,Z2036⟩,Z3339,Z4842⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5022,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1191,Z5796,Z1191,Z1191⟩,⟨(R u57 Z2509 57),(R (R Z7446 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3639⟩,⟨⟨(R Z519 u15 15),(R Z5299 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1574 u15 15) u29 29),Z6192,(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨(R u126 Z2813 126),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4035 u117 117)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5436,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1815 u67 67),Z6484,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 Z3047 121),Z4771⟩,⟨⟨Z915,(R (R Z5567 u29 29) u93 93),Z915,Z915⟩,⟨(R u106 Z2171 106),Z6866,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3385,(R Z4880 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4931,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1008 84),(R Z5617 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2240 u108 108),(R (R (R Z6999 u28 28) u52 52) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3469⟩,⟨⟨(R u7 Z337 7),(R Z5051 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5864 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2612 u122 122),(R (R Z7578 u28 28) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3742⟩,⟨⟨(R Z572 u28 28),(R (R Z5337 u29 29) u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),Z6272,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7788 u104 104),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4323⟩,⟨⟨Z797,(R Z5482 u109 109),Z797,Z797⟩,⟨(R (R Z1865 u104 104) u108 108),Z6580,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u126 Z3208 126),Z4801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5638,Z1076,Z1076⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7211 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),Z5219,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u122 122),(R Z6012 u104 104),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2665,(R (R Z7649 u28 28) u92 92),Z2665,Z2665⟩,Z3823⟩,⟨⟨Z653,Z5361,Z653,Z653⟩,⟨(R u102 Z1739 102),Z6340,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u57 Z2941 57),(R (R Z4411 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6672,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3319,(R (R Z4823 u29 29) u93 93)⟩⟩,⟨⟨⟨Z87,(R Z4983 u109 109),Z87,Z87⟩,⟨Z1128,Z5691,Z1128,Z1128⟩,⟨(R u46 Z2458 46),(R Z7338 u104 104),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3609⟩,⟨⟨(R u106 Z482 106),Z5253,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u126 Z1539 126),Z6104,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u84 Z2710 84),(R (R Z7738 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3866⟩,⟨⟨(R Z701 u110 110),(R (R Z5418 u29 29) u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1771,Z6424,Z1771,Z1771⟩,Z3018,(R (R Z4737 u29 29) u93 93)⟩,⟨⟨(R u84 Z892 84),(R (R Z5552 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2054 u38 38),(R (R Z6839 u28 28) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3353,Z4846⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1202,Z5802,Z1202,Z1202⟩,⟨(R u57 Z2524 57),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3647⟩,⟨⟨(R u79 Z538 79),Z5314,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1614,Z6208,Z1614,Z1614⟩,⟨Z2825,(R (R (R Z7760 u28 28) u92 92) u104 104),Z2825,Z2825⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨Z769,Z5440,Z769,Z769⟩,⟨Z1819,Z6500,Z1819,Z1819⟩,(R u121 Z3060 121),Z4778⟩,⟨⟨(R Z938 u20 20),(R (R Z5572 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6876 u52 52) u104 104),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3412,(R Z4885 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4938 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5621 u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2249,(R (R Z7043 u28 28) u92 92),Z2249,Z2249⟩,Z3475⟩,⟨⟨(R u7 Z341 7),Z5199,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u93 93),Z5964,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2635 u52 52),(R (R Z7591 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3776⟩,⟨⟨Z583,(R Z5344 u109 109),Z583,Z583⟩,⟨(R u65 Z1692 65),Z6292,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2888,(R (R Z7808 u104 104) u108 108),Z2888,Z2888⟩,Z4359⟩,⟨⟨Z811,Z5488,Z811,Z811⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6596 u52 52),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4807⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4966 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5644,Z1088,Z1088⟩,⟨Z2401,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2401,Z2401⟩,Z3545⟩,⟨⟨Z440,(R (R (R Z5227 u29 29) u93 93) u109 109),Z440,Z440⟩,⟨(R Z1363 u28 28),Z6028,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u84 Z2696 84),(R (R Z7689 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3829⟩,⟨⟨(R u46 Z661 46),Z5385,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u102 Z1744 102),Z6360,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4447⟩,⟨⟨Z859,(R (R (R Z5517 u29 29) u93 93) u117 117),Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z6692 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3323,Z4831⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5699,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z2467 46),(R (R Z7356 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3616⟩,⟨⟨Z487,Z5280,Z487,Z487⟩,⟨(R u126 Z1545 126),Z6136,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2735,(R (R (R Z7743 u28 28) u92 92) u104 104),Z2735,Z2735⟩,Z3881⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5424 u29 29) u93 93),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1787,(R Z6444 u52 52),Z1787,Z1787⟩,(R u57 Z3022 57),Z4744⟩,⟨⟨(R u84 Z901 84),(R (R Z5557 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u57 Z2097 57),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372,Z4870⟩⟩,⟨⟨⟨Z268,(R Z5033 u109 109),Z268,Z268⟩,⟨(R u84 Z1219 84),(R Z5818 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2547 121),(R Z7459 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨Z548,Z5320,Z548,Z548⟩,⟨Z1635,Z6224,Z1635,Z1635⟩,⟨Z2829,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z2829,Z2829⟩,Z4193⟩,⟨⟨Z774,Z5448,Z774,Z774⟩,⟨Z1825,Z6524,Z1825,Z1825⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4784⟩,⟨⟨Z943,(R (R (R Z5577 u29 29) u93 93) u117 117),Z943,Z943⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,Z3422,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4944 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5627 u109 109),Z1023,Z1023⟩,⟨Z2259,(R (R Z7130 u28 28) u92 92),Z2259,Z2259⟩,Z3498⟩,⟨⟨Z387,Z5205,Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5980,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2646,(R (R (R Z7595 u28 28) u52 52) u92 92),Z2646,Z2646⟩,Z3784⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5348 u117 117),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z1700 65),Z6308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2911,(R (R Z7828 u52 52) u108 108),Z2911,Z2911⟩,(R (R Z4387 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5495 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u38 38),Z6632,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3302 126),(R (R Z4813 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4972 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z5674,Z1105,Z1105⟩,⟨(R u63 Z2413 63),Z7258,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3563⟩,⟨⟨Z454,(R (R (R Z5231 u29 29) u93 93) u117 117),Z454,Z454⟩,⟨Z1384,Z6048,Z1384,Z1384⟩,⟨(R u84 Z2701 84),(R (R (R Z7695 u28 28) u52 52) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3854⟩,⟨⟨(R Z673 u30 30),(R Z5392 u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u106 Z1752 106),Z6376,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u121 Z2957 121),Z4595⟩,⟨⟨Z873,(R (R (R Z5524 u29 29) u93 93) u109 109),Z873,Z873⟩,⟨(R u7 Z1993 7),(R Z6712 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328,Z4835⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4994 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5791 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z7364,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3632⟩,⟨⟨(R Z514 u15 15),(R Z5289 u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1558,Z6176,Z1558,Z1558⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7749 u28 28) u92 92) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3886⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5428 u29 29) u93 93),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1799,Z6460,Z1799,Z1799⟩,(R u57 Z3032 57),Z4748⟩,⟨⟨(R u84 Z905 84),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6851 u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3378,(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5038 u117 117),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5824 u109 109) u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7491 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3692⟩,⟨⟨Z555,(R (R Z5327 u29 29) u93 93),Z555,Z555⟩,⟨(R Z1653 u92 92),Z6240,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u63 Z2833 63),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4259 u29 29) u93 93)⟩,⟨⟨(R Z780 u15 15),Z5452,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1833,(R (R Z6548 u28 28) u92 92),Z1833,Z1833⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),Z4790⟩,⟨⟨Z958,(R (R (R Z5582 u29 29) u93 93) u117 117),Z958,Z958⟩,⟨Z2212,Z6973,Z2212,Z2212⟩,Z3430,(R Z4898 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4928,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1002 84),Z5593,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2237 u108 108),(R (R Z6994 u28 28) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3446⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5044,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1250 57),(R Z5853 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2607 u122 122),(R (R (R Z7526 u28 28) u92 92) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3727⟩,⟨⟨(R Z569 u28 28),(R (R Z5334 u29 29) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1658 u92 92),Z6260,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7779,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u79 Z791 79),(R Z5477 u117 117),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1848,(R (R Z6568 u28 28) u92 92),Z1848,Z1848⟩,(R u126 Z3199 126),Z4796⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4952 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5634 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u46 Z2297 46),(R Z7184 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),Z5216,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u122 122),Z6000,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2662,(R (R Z7644 u28 28) u92 92),Z2662,Z2662⟩,Z3805⟩,⟨⟨(R (R Z625 u15 15) u29 29),Z5357,(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1715,Z6328,Z1715,Z1715⟩,⟨(R Z2929 u104 104),(R (R Z7849 u52 52) u108 108),(R Z2929 u104 104),(R Z2929 u104 104)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),Z5506,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6652,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R Z3315 u127 127),(R (R Z4820 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4977 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,(R (R Z5683 u109 109) u117 117),Z1125,Z1125⟩,⟨Z2454,(R (R Z7288 u52 52) u108 108),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u106 Z476 106),Z5240,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1391 u92 92),Z6068,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u84 Z2707 84),(R (R Z7735 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3862⟩,⟨⟨Z690,Z5405,Z690,Z690⟩,⟨(R u106 Z1758 106),Z6408,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z2962 121),Z4683⟩,⟨⟨(R Z887 u20 20),(R (R Z5529 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2047,(R (R Z6783 u28 28) u92 92),Z2047,Z2047⟩,Z3341,Z4843⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5023,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1196,Z5797,Z1196,Z1196⟩,⟨(R u57 Z2512 57),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨(R u79 Z526 79),(R Z5303 u117 117),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u79 Z1585 79),(R (R Z6196 u28 28) u92 92),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z4039⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5437,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6488 u52 52),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u121 Z3048 121),Z4772⟩,⟨⟨Z917,(R (R (R Z5568 u29 29) u93 93) u117 117),Z917,Z917⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6867 u52 52),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3386,(R Z4881 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4932,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1012 84),Z5618,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2241,(R (R Z7000 u28 28) u92 92),Z2241,Z2241⟩,Z3470⟩,⟨⟨(R u7 Z338 7),Z5193,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),Z5866,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2613,(R (R Z7588 u28 28) u92 92),Z2613,Z2613⟩,Z3754⟩,⟨⟨Z573,(R (R Z5338 u29 29) u93 93),Z573,Z573⟩,⟨(R u1 Z1668 1),(R Z6276 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7791 u108 108),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4335⟩,⟨⟨Z800,(R Z5483 u109 109),Z800,Z800⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6584 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4804⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4961,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5639 u117 117),Z1077,Z1077⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7217 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3528⟩,⟨⟨(R u65 Z422 65),(R (R Z5222 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z6016 u108 108),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2693,(R (R (R Z7650 u28 28) u52 52) u92 92),Z2693,Z2693⟩,Z3826⟩,⟨⟨Z654,(R Z5382 u109 109),Z654,Z654⟩,⟨(R u106 Z1740 106),(R Z6344 u52 52),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z2945 57),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5514 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6680 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,Z3320,(R (R Z4824 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5694 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2459,(R Z7339 u108 108),Z2459,Z2459⟩,Z3610⟩,⟨⟨(R u106 Z484 106),(R Z5254 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 Z1541 126),Z6112,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u84 Z2711 84),(R (R (R Z7739 u28 28) u52 52) u92 92),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3868⟩,⟨⟨(R Z702 u110 110),(R (R Z5419 u29 29) u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1773,Z6428,Z1773,Z1773⟩,(R u63 (R u57 Z3019 57) 63),Z4738⟩,⟨⟨(R u84 Z894 84),(R (R Z5553 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2055,(R (R Z6840 u28 28) u92 92),Z2055,Z2055⟩,Z3355,Z4847⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5803 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2535 121),(R Z7456 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R Z543 u67 67),Z5315,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6212,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2826,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),Z2826,Z2826⟩,Z4099⟩,⟨⟨Z770,Z5445,Z770,Z770⟩,⟨Z1820,Z6508,Z1820,Z1820⟩,Z3071,Z4779⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6878 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3413,Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4939,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5622,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2250,(R (R Z7072 u28 28) u92 92),Z2250,Z2250⟩,Z3488⟩,⟨⟨(R u7 Z342 7),(R Z5200 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5968,Z1288,Z1288⟩,⟨(R Z2637 u52 52),(R (R (R Z7592 u28 28) u92 92) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3778⟩,⟨⟨(R Z594 u108 108),Z5345,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),Z6296,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7824 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨(R u1 Z814 1),Z5489,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6600,Z1871,Z1871⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4808⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4967 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5647 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2402,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2402,Z2402⟩,Z3546⟩,⟨⟨Z443,(R (R Z5228 u29 29) u93 93),Z443,Z443⟩,⟨(R Z1364 u28 28),Z6036,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2697,(R (R Z7690 u28 28) u92 92),Z2697,Z2697⟩,Z3830⟩,⟨⟨Z663,Z5387,Z663,Z663⟩,⟨(R u106 Z1746 106),(R (R Z6364 u28 28) u92 92),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z2954 121),(R Z4453 u117 117)⟩,⟨⟨Z864,(R (R Z5518 u29 29) u93 93),Z864,Z864⟩,⟨(R u7 Z1987 7),(R (R Z6696 u52 52) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3325,Z4832⟩⟩,⟨⟨⟨Z141,Z4988,Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z5702 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2469 46),(R (R (R Z7357 u28 28) u92 92) u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3617⟩,⟨⟨Z493,(R Z5285 u109 109),Z493,Z493⟩,⟨(R u126 Z1546 126),(R Z6152 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7744 u28 28) u92 92) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3882⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5425 u29 29) u93 93),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1788,Z6448,Z1788,Z1788⟩,(R u63 (R u57 Z3029 57) 63),Z4745⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2099 57),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373,Z4871⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5034 u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1221 84),(R (R Z5819 u109 109) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2548 121),(R (R Z7481 u52 52) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z550,Z5321,Z550,Z550⟩,⟨Z1642,(R Z6228 u52 52),Z1642,Z1642⟩,⟨(R u63 Z2830 63),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4197 u29 29) u93 93)⟩,⟨⟨Z775,Z5449,Z775,Z775⟩,⟨Z1827,(R Z6528 u52 52),Z1827,Z1827⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4785 u29 29) u93 93)⟩,⟨⟨(R u84 Z945 84),(R (R Z5578 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2198,(R (R Z6949 u28 28) u92 92),Z2198,Z2198⟩,Z3425,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4945,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),(R (R Z5628 u109 109) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2260,(R (R (R Z7132 u28 28) u92 92) u104 104),Z2260,Z2260⟩,Z3500⟩,⟨⟨(R u1 Z389 1),(R (R Z5208 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5984,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2651,(R (R Z7596 u28 28) u92 92),Z2651,Z2651⟩,Z3786⟩,⟨⟨Z599,Z5349,Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z6312 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2925 u104 104),(R Z7830 u52 52),(R Z2925 u104 104),(R Z2925 u104 104)⟩,(R (R (R Z4389 u29 29) u93 93) u109 109)⟩,⟨⟨(R u1 Z825 1),Z5496,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1895 u38 38),(R Z6636 u104 104),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u126 Z3303 126),(R (R Z4814 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4973 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5675,Z1108,Z1108⟩,⟨(R u63 Z2418 63),(R Z7261 u108 108),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3564⟩,⟨⟨(R Z462 u42 42),(R (R Z5232 u29 29) u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1385,Z6052,Z1385,Z1385⟩,⟨(R u84 Z2702 84),(R (R Z7696 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3858⟩,⟨⟨Z679,(R Z5394 u109 109),Z679,Z679⟩,⟨(R u106 Z1753 106),Z6380,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u121 Z2958 121),Z4599⟩,⟨⟨Z882,(R (R Z5525 u29 29) u93 93),Z882,Z882⟩,⟨(R u7 Z1995 7),(R (R Z6738 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333,Z4836⟩⟩,⟨⟨⟨Z163,Z4995,Z163,Z163⟩,⟨(R u7 Z1148 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7379 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3633⟩,⟨⟨(R Z515 u15 15),Z5293,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u63 Z1560 63),Z6180,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2745 u61 61),(R (R (R Z7750 u28 28) u92 92) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z3995 u29 29) u93 93)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5429 u29 29) u93 93),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1805,Z6468,Z1805,Z1805⟩,(R u57 Z3033 57),Z4749⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6852 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3380,(R Z4877 u109 109)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5039,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,(R Z5825 u109 109),Z1235,Z1235⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7502 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3696⟩,⟨⟨Z557,(R (R Z5328 u29 29) u93 93),Z557,Z557⟩,⟨(R Z1654 u92 92),Z6244,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u63 Z2836 63),Z7769,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4277⟩,⟨⟨(R Z781 u15 15),(R Z5473 u109 109),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1836,(R (R (R Z6552 u28 28) u92 92) u104 104),Z1836,Z1836⟩,(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z4791 u109 109)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5584 u29 29) u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2213,Z6979,Z2213,Z2213⟩,Z3433,Z4922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24005 ok24005)
