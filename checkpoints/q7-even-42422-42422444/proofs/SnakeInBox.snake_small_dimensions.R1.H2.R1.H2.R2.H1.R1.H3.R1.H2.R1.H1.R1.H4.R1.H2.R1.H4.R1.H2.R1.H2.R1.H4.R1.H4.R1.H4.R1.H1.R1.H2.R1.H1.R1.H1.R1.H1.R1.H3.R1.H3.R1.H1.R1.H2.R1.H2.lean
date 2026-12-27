import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s11825 : Store4 := (node (node (node (node (node (lf 90117) (lf 8707854109071898132620) (lf 3473789) (lf 137998105034764)) (node (lf 10404224881745549475850) (lf 15504007363) (lf 7527091329569755938856) (lf 1130517868967493702)) (node (lf 1417261) (lf 9224480056518695862450) (lf 963870381587251254) (lf 1417261)) (node (lf 4362510377) (lf 3244315) (lf 13690994764) (lf 4362510377))) (node (node (lf 11074084997) (lf 5839167571) (lf 12080021515) (lf 138002265882646)) (node (lf 11476983971) (lf 66527500755045) (lf 963862685274521640) (lf 130849266450494)) (node (lf 4228243495) (lf 16712130791) (lf 131953610063926) (lf 4228243495)) (node (lf 4362575901) (lf 3522875) (lf 131955757547606) (lf 4362575901))) (node (node (lf 221195) (lf 9003002018649834406036) (lf 810742494416699420) (lf 1130514568150859812)) (node (lf 88858040197222780681601030) (lf 7584211051) (lf 954857685714108460) (lf 88858040197222780681601030)) (node (lf 12282405043) (lf 1941725) (lf 16107044922) (lf 12282405043)) (node (lf 5033746499) (lf 3490139) (lf 15435907174) (lf 5033746499))) (node (node (lf 1812127763) (lf 14564384981) (lf 117653516058652) (lf 1130534359763107882)) (node (lf 57727112241161) (lf 1085497268139327664) (lf 1116991671687970868) (lf 57727112241161)) (node (lf 4228309031) (lf 3416479) (lf 786496) (lf 4228309031)) (node (lf 12027736550504854511622) (lf 3375473) (lf 1117010363385987158) (lf 12027736550504854511622)))) (node (node (node (lf 286739) (lf 5302214727) (lf 3383707) (lf 137998105296908)) (node (lf 15944730714125) (lf 13134604253569890156580) (lf 116559507521576) (lf 138002266046538)) (node (lf 11068316686594672459788) (lf 958517) (lf 100062672142390) (lf 11068316686594672459788)) (node (lf 33539064422427) (lf 3162407) (lf 117661971955796) (lf 33539064422427))) (node (node (lf 11074183301) (lf 5839151123) (lf 4295442443) (lf 138004682096662)) (node (lf 1351717) (lf 62129454227497) (lf 98967589650476) (lf 1351717)) (node (lf 62126769446959) (lf 16577781943) (lf 524346) (lf 62126769446959)) (node (lf 35738356244535) (lf 3547567) (lf 15435874394) (lf 35738356244535))) (node (node (lf 42334217805837) (lf 1761367) (lf 98959939239964) (lf 137999849865254)) (node (lf 127005875314855) (lf 7449960527) (lf 9150620983040286703660) (lf 127005875314855)) (node (lf 12282388627) (lf 7449862207) (lf 117653784674362) (lf 12282388627)) (node (lf 13624713411) (lf 3490145) (lf 16643981418) (lf 13624713411))) (node (node (lf 12147925139) (lf 50033349713947) (lf 819228) (lf 138000521216048)) (node (lf 92919941079177) (lf 811059) (lf 12080414772) (lf 92919941079177)) (node (lf 12282380454) (lf 3293449) (lf 16107044928) (lf 12282380454)) (node (lf 15436669122) (lf 3482023) (lf 136347495776352) (lf 15436669122)))) (node (node (node (lf 1597573) (lf 7449731143) (lf 3506559) (lf 1130534358286712852)) (node (lf 1335331) (lf 61029808136231) (lf 11275108392) (lf 1130534362313244752)) (node (lf 1062946280693907596) (lf 2023543) (lf 100062672191542) (lf 1062946280693907596)) (node (lf 11584834534455804051482) (lf 3309867) (lf 14227947604) (lf 11584834534455804051482))) (node (node (lf 188423) (lf 14430134467) (lf 14227767303) (lf 16844832794)) (node (lf 88253503491431971867082756) (lf 136904835915945) (lf 1116987273641410604) (lf 88253503491431971867082756)) (node (lf 91882494582086001678942224) (lf 136905708437736) (lf 6711410746) (lf 91882494582086001678942224)) (node (lf 4228309039) (lf 3342663) (lf 819296) (lf 4228309039))) (node (node (lf 13691617421) (lf 1108004270019068102) (lf 100059450884124) (lf 1130500274902138922)) (node (lf 126456052375714) (lf 1974385) (lf 12080070708) (lf 126456052375714)) (node (lf 4094074901) (lf 210014103650366) (lf 136347495694394) (lf 4094074901)) (node (lf 11953868503918561476612) (lf 3424613) (lf 1117009263874277460) (lf 11953868503918561476612))) (node (node (lf 14295670933) (lf 14832804045) (lf 1117009263874179100) (lf 138001997414462)) (node (lf 58827831877675) (lf 2056439) (lf 136351522422836) (lf 58827831877675)) (node (lf 16510279846) (lf 3260687) (lf 116555346772032) (lf 16510279846)) (node (lf 99740291233317385788735498) (lf 3449251) (lf 138000521404464) (lf 99740291233317385788735498)))) (node (node (node (lf 2483101701) (lf 62128917192781) (lf 11274616839) (lf 138000118136854)) (node (lf 3422904355) (lf 131407143297191) (lf 136350717116456) (lf 1044916484390502420)) (node (lf 4228259887) (lf 974903) (lf 12214599734) (lf 4228259887)) (node (lf 4094124077) (lf 3522869) (lf 14362083414) (lf 4094124077))) (node (node (lf 9740061023700435124228) (lf 12544308436063486623764) (lf 6443188235) (lf 138002668584986)) (node (lf 95119098552453) (lf 16175177933) (lf 117659287601196) (lf 95119098552453)) (node (lf 16107577512) (lf 958525) (lf 14362001466) (lf 16107577512)) (node (lf 4362575921) (lf 3424597) (lf 15435874404) (lf 4362575921))) (node (node (lf 3288473609) (lf 66526426882133) (lf 475164) (lf 1130512369530224682)) (node (lf 22542605918217) (lf 132507191877809) (lf 12080119860) (lf 22542605918217)) (node (lf 134152566751380) (lf 3252619) (lf 13690830912) (lf 134152566751380)) (node (lf 116561924366468) (lf 3408231) (lf 117654858448982) (lf 116561924366468))) (node (node (lf 1777813) (lf 6376087639) (lf 1117019159478976540) (lf 138004682096702)) (node (lf 11544125602) (lf 2056403) (lf 1035926877187604532) (lf 11544125602)) (node (lf 8120623157) (lf 3227927) (lf 136347495727168) (lf 8120623157)) (node (lf 44535388921869) (lf 3375485) (lf 137998104707084) (lf 44535388921869))))) (node (node (node (node (lf 155653) (lf 5436465223) (lf 3506557) (lf 1130511268005314572)) (node (lf 10404368996933625331722) (lf 15504007331) (lf 11274764328) (lf 138001997611078)) (node (lf 26941055131685) (lf 991349) (lf 100061598400566) (lf 26941055131685)) (node (lf 8120705077) (lf 3375389) (lf 126457528238156) (lf 8120705077))) (node (node (lf 10000375941) (lf 6107603027) (lf 98962086723595) (lf 138002668584982)) (node (lf 12013887651) (lf 57731273498665) (lf 963862685945610280) (lf 8560226106682844512324)) (node (lf 7449468967) (lf 16712130775) (lf 136351656640566) (lf 7449468967)) (node (lf 4094074925) (lf 3277119) (lf 136353804124246) (lf 4094074925))) (node (node (lf 352267) (lf 9002984002601856041108) (lf 94561892663324) (lf 137999715909668)) (node (lf 88859811084653856798556166) (lf 7584211047) (lf 9150548925446248644652) (lf 88859811084653856798556166)) (node (lf 12148170915) (lf 137455329968348) (lf 16643981370) (lf 12148170915)) (node (lf 5570650179) (lf 3539291) (lf 131956831289446) (lf 5570650179))) (node (node (lf 14161191059) (lf 16711885015) (lf 6711410716) (lf 138000520953904)) (node (lf 3288670245) (lf 974947) (lf 116560312827956) (lf 3288670245)) (node (lf 4228309015) (lf 3482023) (lf 819264) (lf 4228309015)) (node (lf 98531217821735768159698950) (lf 3408241) (lf 136347495694426) (lf 98531217821735768159698950)))) (node (node (node (lf 548883) (lf 6375989323) (lf 3408255) (lf 1130534357749841932)) (node (lf 1279055281468424204) (lf 13134604255219358924836) (lf 117659019165736) (lf 1130531063375659082)) (node (lf 97318390292645) (lf 2040053) (lf 12214337590) (lf 97318390292645)) (node (lf 34638576050203) (lf 3260711) (lf 14227865684) (lf 34638576050203))) (node (node (lf 13221666949) (lf 14430150867) (lf 6040272907) (lf 137999849668634)) (node (lf 55528894275619) (lf 66527500738601) (lf 9150395803058917769260) (lf 55528894275619)) (node (lf 62126769446957) (lf 16577650871) (lf 116553870213178) (lf 62126769446957)) (node (lf 4362592315) (lf 3178821) (lf 868442) (lf 4362592315))) (node (node (lf 112711552835717) (lf 52232775721031) (lf 98960341893148) (lf 1130512369261789222)) (node (lf 127005875298467) (lf 16108085478) (lf 9150666019036560490540) (lf 127005875298467)) (node (lf 3557187621) (lf 210014640652382) (lf 1117010363385823290) (lf 3557187621)) (node (lf 13624729795) (lf 3514795) (lf 136355548954736) (lf 13624729795))) (node (node (lf 14295408787) (lf 1558297154224275482) (lf 15435874332) (lf 1130531061630828592)) (node (lf 128104447402149) (lf 679987) (lf 126455917625396) (lf 128104447402149)) (node (lf 135252212596902) (lf 3162383) (lf 16643981376) (lf 135252212596902)) (node (lf 1663051) (lf 3359091) (lf 1117019159479009382) (lf 1663051)))) (node (node (node (lf 1597603) (lf 7449862223) (lf 100059182235659) (lf 16844537878)) (node (lf 2617548835) (lf 108203214782563847118798918) (lf 126455112319016) (lf 138004279394398)) (node (lf 1062946280693858444) (lf 991351) (lf 116560447045686) (lf 1062946280693858444)) (node (lf 11584834534455803985946) (lf 3457325) (lf 131955623329876) (lf 11584834534455803985946))) (node (node (lf 319495) (lf 1744981) (lf 14227767307) (lf 138001863180314)) (node (lf 95119098552483) (lf 136905372803241) (lf 11543248940) (lf 95119098552483)) (node (lf 91882494649641645491159056) (lf 136905708437720) (lf 7114063930) (lf 91882494649641645491159056)) (node (lf 11732417495893935570990) (lf 3195211) (lf 15435874400) (lf 11732417495893935570990))) (node (node (lf 385041) (lf 135254360342726) (lf 100059853537308) (lf 93466340605994)) (node (lf 1384489) (lf 1657386792662138960) (lf 954862082686664756) (lf 1384489)) (node (lf 3557072917) (lf 3162371) (lf 136347495727162) (lf 3557072917)) (node (lf 117111747289283) (lf 3457381) (lf 116555346903124) (lf 117111747289283))) (node (node (lf 1252030384766599174) (lf 53332690034775) (lf 1117010363385823260) (lf 138002265882686)) (node (lf 90067113590792198824411146) (lf 2023635) (lf 954862083492184116) (lf 90067113590792198824411146)) (node (lf 135252212596902) (lf 3293455) (lf 117653784674368) (lf 135252212596902)) (node (lf 1671371) (lf 3506553) (lf 16845283390) (lf 1671371)))) (node (node (node (lf 4630585349) (lf 12396716465226540220432) (lf 11543085063) (lf 138000520839190)) (node (lf 6644129827) (lf 9076843046387410583718) (lf 954855486422417448) (lf 1071946878650138660)) (node (lf 3154468903) (lf 7986798679) (lf 12214632502) (lf 3154468903)) (node (lf 4094124061) (lf 3359035) (lf 14362116182) (lf 4094124061))) (node (node (lf 11342520453) (lf 12544308434414017740820) (lf 92362869375004) (lf 16845094938)) (node (lf 774711505958748292) (lf 16175177901) (lf 11543511084) (lf 774711505958748292)) (node (lf 3691421747) (lf 25502318652) (lf 786490) (lf 3691421747)) (node (lf 1441187619047702576) (lf 3490133) (lf 868452) (lf 1441187619047702576))) (node (node (lf 5435957257) (lf 66526963769431) (lf 136347495383068) (lf 1130514568553513002)) (node (lf 3288670247) (lf 132506789224625) (lf 954862082686713908) (lf 3288670247)) (node (lf 134152566636692) (lf 3293443) (lf 14227767360) (lf 134152566636692)) (node (lf 1630279) (lf 3424615) (lf 1117010363385856086) (lf 1630279))) (node (node (lf 14563844233) (lf 193520556818520) (lf 98967321215016) (lf 138001863393348)) (node (lf 1409195) (lf 2056371) (lf 1116991671688233012) (lf 1409195)) (node (lf 4362526761) (lf 3277079) (lf 1117019159478976576) (lf 4362526761)) (node (lf 114912724082885) (lf 3391869) (lf 137998104739852) (lf 114912724082885))))) (node (node (node (node (lf 286725) (lf 6376005711) (lf 3539325) (lf 1130512367516958732)) (node (lf 10404369013426366930954) (lf 13134604255219359170628) (lf 11274813480) (lf 1130531063107223622)) (node (lf 26941055131661) (lf 958565) (lf 100062001053750) (lf 26941055131661)) (node (lf 8120606761) (lf 3522845) (lf 131955086458956) (lf 8120606761))) (node (node (lf 11074117765) (lf 6107619411) (lf 100059853537291) (lf 16845094934)) (node (lf 15235113123) (lf 66528037642343) (lf 1116985074618499112) (lf 1044949469739335760)) (node (lf 7449600047) (lf 16712130743) (lf 954863183003811894) (lf 7449600047)) (node (lf 4094074909) (lf 3350935) (lf 786522) (lf 4094074909))) (node (node (lf 614411) (lf 9003002017000365523092) (lf 94562295316508) (lf 1130534359360454692)) (node (lf 88859811120685952419553286) (lf 62129856897071) (lf 1116987273641672748) (lf 88859811120685952419553286)) (node (lf 12148170899) (lf 7986864223) (lf 116554944118842) (lf 12148170899)) (node (lf 6644392003) (lf 3318163) (lf 136354877866086) (lf 6644392003))) (node (node (lf 1220629) (lf 16711885013) (lf 126450682822684) (lf 1130512369932877872)) (node (lf 57727649128457) (lf 974899) (lf 117659824472116) (lf 57727649128457)) (node (lf 3691307031) (lf 3514795) (lf 15435874368) (lf 3691307031)) (node (lf 127008023044291) (lf 3441009) (lf 136347495727194) (lf 127008023044291)))) (node (node (node (lf 548899) (lf 7449731147) (lf 3441023) (lf 137998641578004)) (node (lf 10478020865789331144716) (lf 1892455) (lf 11275026472) (lf 1130534361910591562)) (node (lf 97318390292621) (lf 2007253) (lf 100061598449718) (lf 97318390292621)) (node (lf 32439015923739) (lf 3309863) (lf 14227898452) (lf 32439015923739))) (node (node (lf 7231862348606289805445) (lf 14295916739) (lf 6040322059) (lf 138000118136858)) (node (lf 55528357437477) (lf 136905372803303) (lf 100067101294636) (lf 55528357437477)) (node (lf 62126769446929) (lf 2039929) (lf 117653516058682) (lf 62126769446929)) (node (lf 4362592311) (lf 3227975) (lf 16107044954) (lf 4362592311))) (node (node (lf 11543879812) (lf 52232641372183) (lf 1035926877187244060) (lf 1130514568285077542)) (node (lf 100066833784994) (lf 1966319) (lf 100067638165556) (lf 100066833784994)) (node (lf 3557187605) (lf 210014640652350) (lf 6443188282) (lf 3557187605)) (node (lf 1613893) (lf 3375461) (lf 9150548947436481200212) (lf 1613893))) (node (node (lf 12147925125) (lf 1558297154224209946) (lf 16107044892) (lf 1130534360165761072)) (node (lf 1044931881915957412) (lf 13651122103079349665842) (lf 12080463924) (lf 1044931881915957412)) (node (lf 16510279858) (lf 3211535) (lf 116554675683392) (lf 16510279858)) (node (lf 58829979639883) (lf 3252619) (lf 9150666050922397696102) (lf 58829979639883)))) (node (node (node (lf 106663500726404) (lf 1712209) (lf 4295196683) (lf 137999715434518)) (node (lf 2885984291) (lf 108203214782563847118798886) (lf 11275157544) (lf 138004682096734)) (node (lf 3288719403) (lf 974951) (lf 117659958689846) (lf 3288719403)) (node (lf 4362575931) (lf 3178801) (lf 136353669906516) (lf 4362575931))) (node (node (lf 9740061023700435124228) (lf 46734814781461) (lf 16643981323) (lf 138001997414426)) (node (lf 99517413499043) (lf 136355549880550) (lf 1116987273641459756) (lf 99517413499043)) (node (lf 132503030833321) (lf 1121531563521933528) (lf 131948912050234) (lf 132503030833321)) (node (lf 4362592317) (lf 3178833) (lf 16107044960) (lf 4362592317))) (node (node (lf 9961593105863934033926) (lf 1777753) (lf 12214255644) (lf 138000118300714)) (node (lf 26940786663461) (lf 1657386792662138928) (lf 1080962874132086836) (lf 26940786663461)) (node (lf 93091568025196665124454420) (lf 3187075) (lf 1117019159478976570) (lf 93091568025196665124454420)) (node (lf 117111747289221) (lf 3506533) (lf 1117009263874310228) (lf 117111747289221))) (node (node (lf 1252047976952643590) (lf 6510338139) (lf 136347495694364) (lf 138002668585022)) (node (lf 90068884532267570048622602) (lf 2023603) (lf 963869282746941492) (lf 90068884532267570048622602)) (node (lf 4362526773) (lf 3326223) (lf 117654187327552) (lf 4362526773)) (node (lf 1663170) (lf 3187075) (lf 16845283422) (lf 1663170)))) (node (node (node (lf 4630814725) (lf 16107839692) (lf 98960341893131) (lf 16844832790)) (node (lf 11208532131) (lf 1908841) (lf 954855486690852904) (lf 1044925280483524644)) (node (lf 4228243499) (lf 7986798647) (lf 126456051843126) (lf 4228243499)) (node (lf 4362575925) (lf 3391803) (lf 126458199326806) (lf 4362575925))) (node (node (lf 11275411588) (lf 12544308436063486509076) (lf 92363272028188) (lf 138004682096666)) (node (lf 1368103) (lf 15906480301) (lf 11543543852) (lf 1368103)) (node (lf 3959857203) (lf 2056429) (lf 819258) (lf 3959857203)) (node (lf 1597507) (lf 3359067) (lf 16107044964) (lf 1597507))) (node (node (lf 5436219409) (lf 66526963769429) (lf 524316) (lf 1130517867088445482)) (node (lf 26940786663433) (lf 1085498367919587504) (lf 1035926877187342388) (lf 26940786663433)) (node (lf 1499191) (lf 3318163) (lf 14362001472) (lf 1499191)) (node (lf 12027664488512300269574) (lf 3457383) (lf 1117010363385905238) (lf 12027664488512300269574))) (node (node (lf 32437539397651) (lf 6913040483) (lf 819747495050919976) (lf 1130534361507938372)) (node (lf 11544125602) (lf 1859795) (lf 9150620987438333214772) (lf 11544125602)) (node (lf 8120705079) (lf 3293463) (lf 136347495776320) (lf 8120705079)) (node (lf 114912724082829) (lf 3416479) (lf 1130496974353940492) (lf 114912724082829))))) (node (node (node (node (lf 548869) (lf 7449747535) (lf 3359103) (lf 1130514566540247052)) (node (lf 10404369013426299748362) (lf 13134604255219359170596) (lf 112161460944936) (lf 1130534361642156102)) (node (lf 24741897609229) (lf 958549) (lf 100062269489206) (lf 24741897609229)) (node (lf 8120705065) (lf 3178789) (lf 136353133035596) (lf 8120705065))) (node (node (lf 13221601413) (lf 5839151171) (lf 100061598367755) (lf 138004279394326)) (node (lf 8338730055520019054755) (lf 66528037642341) (lf 810742495222071340) (lf 8781695128555888640080)) (node (lf 1450033) (lf 16577781975) (lf 954863183272247350) (lf 1450033)) (node (lf 4094009373) (lf 3408193) (lf 819290) (lf 4094009373))) (node (node (lf 1155085) (lf 9003002018649834291348) (lf 11543085084) (lf 1130496976098770982)) (node (lf 100616656707747) (lf 7449960551) (lf 1116987273641721900) (lf 100616656707747)) (node (lf 12282388643) (lf 7986864191) (lf 1117009263874179130) (lf 12282388643)) (node (lf 13356277955) (lf 3408225) (lf 16107044970) (lf 13356277955))) (node (node (lf 46732801187861) (lf 52232909840411) (lf 136347495432220) (lf 1130514568956166192)) (node (lf 97318121824421) (lf 811091) (lf 12080382004) (lf 97318121824421)) (node (lf 34638307581975) (lf 3178761) (lf 868416) (lf 34638307581975)) (node (lf 14362927298) (lf 3457393) (lf 1117019159478976608) (lf 14362927298)))) (node (node (node (lf 77978150488493595035746308) (lf 6375989319) (lf 3473791) (lf 137998642167828)) (node (lf 1279055281468375052) (lf 61029942616135) (lf 11275075624) (lf 138002668699728)) (node (lf 97318390243469) (lf 2007221) (lf 100062269538358) (lf 97318390243469)) (node (lf 11584834534455804051498) (lf 3195179) (lf 126458065109076) (lf 11584834534455804051498))) (node (node (lf 73735) (lf 14295916691) (lf 6442975243) (lf 138000520839194)) (node (lf 55528894341157) (lf 132506789404841) (lf 11543199788) (lf 55528894341157)) (node (lf 91880723694654925561987088) (lf 13872496543863466164312) (lf 6040322106) (lf 91880723694654925561987088)) (node (lf 4228341815) (lf 3260743) (lf 16643981402) (lf 4228341815))) (node (node (lf 13691363460) (lf 135254427492562) (lf 1116991671687872540) (lf 137999850127398)) (node (lf 126455112851618) (lf 1958118) (lf 98960341942324) (lf 126455112851618)) (node (lf 4094074917) (lf 210014640521278) (lf 7114276922) (lf 4094074917)) (node (lf 55531042086981) (lf 3391845) (lf 1117009263874228308) (lf 55531042086981))) (node (node (lf 14295408773) (lf 1558295504352788506) (lf 16643981340) (lf 138001863180350)) (node (lf 1044931881915957384) (lf 2007219) (lf 131953475846196) (lf 1044931881915957384)) (node (lf 135252212596902) (lf 3244303) (lf 116554944118848) (lf 135252212596902)) (node (lf 58829979607107) (lf 3408249) (lf 1117024657037197418) (lf 58829979607107)))) (node (node (node (lf 872488965) (lf 62128917192783) (lf 6040027147) (lf 137999849668630)) (node (lf 2886000675) (lf 131407277777063) (lf 131952670539816) (lf 1130534363923857512)) (node (lf 3288719399) (lf 974935) (lf 12214550582) (lf 3288719399)) (node (lf 4094124085) (lf 3424565) (lf 14362034262) (lf 4094124085))) (node (node (lf 1188959098322862084) (lf 12544308436063486623812) (lf 117654187327499) (lf 138002265882650)) (node (lf 99517413531813) (lf 61030076604459) (lf 116559775957036) (lf 99517413531813)) (node (lf 11879678120) (lf 136905574121688) (lf 136347495432250) (lf 11879678120)) (node (lf 4362592305) (lf 3391829) (lf 16643981408) (lf 4362592305))) (node (node (lf 1140957193) (lf 53332287348821) (lf 4295442460) (lf 1130511270018580522)) (node (lf 2751782949) (lf 132507192074417) (lf 1116991671687921716) (lf 2751782949)) (node (lf 134152566751396) (lf 3195139) (lf 136347495776314) (lf 134152566751396)) (node (lf 116561924366530) (lf 3359079) (lf 117654455795798) (lf 116561924366530))) (node (node (lf 10256777044238822162438) (lf 6510338135) (lf 136347495727132) (lf 16845094974)) (node (lf 90068884532267569981440010) (lf 2056419) (lf 9150548929844295155764) (lf 90068884532267569981440010)) (node (lf 3691421737) (lf 3162391) (lf 117654455763008) (lf 3691421737)) (node (lf 1679437) (lf 3219847) (lf 1130531058946473992) (lf 1679437)))) (node (node (node (lf 9463472261) (lf 1712332) (lf 12080021511) (lf 138001997414422)) (node (lf 11476967587) (lf 62129454243941) (lf 954855487093506088) (lf 1071950177185021994)) (node (lf 7449468971) (lf 7986667575) (lf 12214681654) (lf 7449468971)) (node (lf 4362575917) (lf 3506491) (lf 14362165334) (lf 4362575917))) (node (node (lf 106507) (lf 9003002018649834406084) (lf 11274616860) (lf 1130512369127571492)) (node (lf 56628540203047) (lf 1957999) (lf 136350985551916) (lf 56628540203047)) (node (lf 3959873587) (lf 2056413) (lf 15435874362) (lf 3959873587)) (node (lf 4765294659) (lf 3391835) (lf 16643981412) (lf 4765294659))) (node (node (lf 1812111379) (lf 136903762043093) (lf 116553870213148) (lf 138000118562858)) (node (lf 2751782921) (lf 1085498367919390896) (lf 1080962874132135988) (lf 2751782921)) (node (lf 3691405351) (lf 3350935) (lf 737344) (lf 3691405351)) (node (lf 12027736546106338197510) (lf 3285391) (lf 1117010363385938006) (lf 12027736546106338197510))) (node (node (lf 50031738724379) (lf 7181475939) (lf 100066832859176) (lf 1130514570432561222)) (node (lf 1400994) (lf 1728691) (lf 12214288438) (lf 1400994)) (node (lf 8120623145) (lf 3195163) (lf 116561923440716) (lf 8120623145)) (node (lf 8707854109071898132676) (lf 3441021) (lf 1130500272888872972) (lf 8707854109071898132676))))))
set_option maxRecDepth 524288 in
private def p11825 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x70c0418087038a06841a2818d0d5d00c6061805506de0fb41d6867301a2072c0ae8671049a00c206fc36b00a9036636e8672818b045408c86548187082c1078673039619c201ac0350d11027e1338666812f07c40c4818d00e70d140394003856e153a000c001005e184c30b86250082000c1ab80970c3203fc009809f0c2a036406286290246037c061805900ae1b8430d40df851a0a440f4861e818b00043098625012e186407f8617013e185406c83570006010401782cf059a0a3406e80c302421872061c6d70185025e000862506ae185c0018613008200bc08d80970c520b3c166828d018a030c1c683c506e6015406ec05900b6186c16c8622818b0374070861b0dfa189a04bc0010c4a0d2430e40738386071435740038122025c07f861880030bec1788501021604dc0b3817301be000407d800300ae059c090802f018a19a4304810d00e61b6c32f40c580c2059c090802f02ca062c08780c501820a3404882cf01fe1c0a087c38d078a0df403b82790a19000e0b380df0242000a07dc501021604dc0b382fb05e205cc06f8001024200bc02c813302721a54020812101f6197c0c585030a12043c23e40fb81fe03ec009810103ea04bc1068688827300bc090816701be01640998001008205941a486e30dfe040407d4133859e0b3414682d102720312000c1210c761adc1c68389078a0fd41b98369072a0d2431e82cd05a20004317805902650006166802f05b218e402d820500aa000401c41658a0a140a09bc50101be04dc31841398d7204ca085c10b0c62140406f810b026f140417d82f102e60594379802f07160cfc19e81170236048c33186550cf203fc07d810d059a004c30082d9026a07d433a82010ce607e4240410b8a020bec17881730a2214b4085863a821f04dc062838d078a0dcc02a81ed05921a2434a81cb05ed042e0858167024200bc08783c5071a031409bc28d058e0b3c34a410f805e0df4039410b8082048401780d301ba036407086690c861a4c09b81390216043c16b810105b6197c30486950d1e025c0c58057040e1b4c079452f820203ca296c1670e0a06ac282c2750a09140617d82f105f218ac0b986490c9e14b429782670c9a072c0fa864b04a6004c12680ff0c8e062c0d685008a5f06b4382452d8c9e192417d82f102e618ac296864701fe004c0fa864d04ce143628681af0a5d14b632786490c560bc417c818b0a5e099c13c864d0db214b2379c091012e1bca384c2cf0cd9045608e81150cc51b96104820d0d061a54320c299059d18fe092866083bb00bc32081cb03ea18fc0de824d03b9034633981cb03ea19c400981bd049a1b94068437782c619e214bc28d019d001614b82ce800700bc00183c5071a0304004800506ed000e017836906fa000a383c2130d991c160d585028e070d243304701820204da370c10d0bf10d5e105820f0c42072c30f400f801e015437083568dff1bfc31e410b813e042a37fc18b0cc10ec60fa8666874b0e941d8410d821a03ea37ec2d705990ff6328818b0cc5042e08580fc80e701840394273844a09cc135439d87fa0e72368c37b07be0ebc0f0410f821e04da1c8c3910da10096087802487230bec178816c86b70e4400783c506b51b5631283490c511b4631885110da900de02a86d1006d1bee16c82cc86cb0d941dd46f984d61bde20583bf87fa0efa37ac37300a91bce07f86548de305b4288c5110de11b5628885328d6f00cc36a80c10d6e18b2288c1af03561442378c1ad0a111ba618b8277069d18de31682b70c6d0bde17b82f1059e0b34157829a8da70154370838e8c0b196c0e58658806300c402a86e900ed0e6e204839a83fb072c0f9860503fa1a02098c6d302611abe176833b0d5e0faa377c34f080f0cec35784068dbf08bc1e643ff850e0bb436f83cc86bf1ad4143435987fe0cea012c02500990d561d8805506be0dd2003c05506d60dbc1aa835906ce0eb400380388d6f024407f438b81820e2c03086b68ddb070412681e28dd7083410886670396199201ac1cb0d05000e01a800300e51ba61bc83ed06dd1ade35b8072800f001c0ef46e78082010c31646d18da20d9a050c0a101fd1b9614681e28dc704bc36686948dc30fdc1b6437780e600d41bb83f506cd1b7e20483ea8dbb07f40f946db86fa025c060835d86ba0e3236cc1cb04a51b5e1c6805506ba0dca36ac097018104be09786d380aa0e54368c3f506d51b3e011804c8d9b083c10586cb8d0e072c34640cd813a0332364c09d019d0f9e16a836386c60f9a199c30d04be0cca363c26507790d961b283f286870c341a146c586260d3a1f7c32f06060d841f746c3861e1b0a1fcc3f906751b0e0a081588d830c941de43fb84f60f1c1b0c36107f60cea1dbc3b704f51afe18c834e876f0edc1fe83c68d7b0c8c13183bd86160cca1dcc3f107710eae18582ad06420cc21cfc3c107960e7a1cbc40907790d4e1f8839683a3074400783ab07ea0d4a35dc34b05a6101c20483e081f3027c07c41cb839607d20abc30f02ad1ae61c483f507291ade1ef837a85170c1414586b586760f441f883fe8d670c8419a433786160cda358c33b077a1abe20483f88d5b0fbc1e7c3fd079d1aae17f82f3019205ba117c409080d06a6116822f0029063e09f81a9032a063a354c55d04b61582197c303065d) (ReplayFast.packedGroup 6 0x1402c805b059a002c02b80190cea062c009401985b217fc33486dd013d004e00282cd01ba0be417881db04a6016c347824d0a71002e32882d90cb9001e0178019012a0d6c07b40058002001c0028635039619040704005800e001400080a10dce00bc0138023003601541b683f706fe0e3c1d980510c82002c04180370025002e02881cb005601340058061010e066c0c5818d0be619dc339807301890136314804d0cf1014630f86590ce20136030818b010d00de041808500c2062c30e400b8c3a188400580c48057025c32a4027800e001400080a10dce00bc00680230012006c0c5805506da0fdc1bf838f004e00ac0e58031006a00dc0308080806f00dc01cc3490d1100de0c582b704ce09a407a80f70bea0d1c0d38098806b1894133862080631a5413386ca80571a1c1a48682804f000405086e7000e008c0178005003601541b583f5076a0b3432082d105b21a0c34082670436030c33f40238046047408f86710c8219e2011c0a10caa196432080308037006c38386830dca034200dc2cd0c820b6434182050d01003633886770396099c33940098c0a099c32f400780020284373802f000e0034004863d0c5a034c08f8054802f0adc339401380c21862004c009000e076c00080a105e20be433b86550cf2004c30e8253049a19cc15b82670bb1004e00080a10dce00340178009000e19e432a811f00aa07d401a81c90cdd00260068007000a000405086e7005e00c402a836d07ee0dfc1c780d30036004c00b8081012e002402f806101e6183408080cd0d9e185408385f8802f0004050801680371b9c00b808700c21b5200bc6ff031601da009c00101421b9c006802f000e00c402a80d300260dbc1f683ad06da0fdc1c7837f000a01fc04b8017003600ac0118027020203cc01b80950c29009e19f833d009a0144008802703ea07fa015c0250047026c1a4860a8037011c044809b0692184200bc00101421b9c002800d000e00c4017805501a6025c00d801306de0fb41d6836d07ee0e3c19f833d019a005c0118091005600dc08086cf0c0600e410040378002028437380f301ea02543228643056e077200bc017006d033617d82f101ce05b406640d3801a001c00080e103ea00d40e48632818707dc0f9403780020284373800d005e001c0188036812318642fc86150d9e0254297402b83e6013c30382670c11008e00080a1000e00c400680050dce00ac01185fd0036180a01cc1c903e9006e017805506de0fb41d6836d07ee0e3c1b583f506ce006c0df81df00720a3406980cf01221c04079409b8c4a183c304806101120202009c0070026038400080a10dce0034017803100aa0db41fb838f06fe030c0c580e50d2a18942fa868900c20adc040808701ee03d40d38269068e026604d80990d5d03960c581db05e20be412983490c521a3412682670a91038600080a1072218dc31e40c5856e07c2061c0010142001c04bc66100ef0d2432f4031823a18fa009c00d000e000405086e7005e07ac0f981f503f6004c3308657024a00d402a401380260034003800101421b9c017811d00aa00c401a83490cf900d61b783ed075a0dac1fa8367037a004c017801b0072077c06982968063000405086e7001a00bc08e805506de0fb41d6836b07ea0d9c33d80e100360a3401c80d3019d00360038211041e1a52003c005059a0b64003820f04061a3a003c007059e0a3400080a1005e003401881e103be09340de81c103ea1882018c6e7075a0ebc1f683df06de0dec02a811d0c5a1864030824d036201da006c02f0002028437382cf051a001c32f811d00aa0dd41d2802f03be070407040078c620b3c146802f0cee1874030800c800b001c0028662801b09343688074800b000400380050dd619b43208665041e19a2002c0010142001c328811d0c5e062c2f886e7005e01541b683f706fe0e3c00286650396199c320866d056e153c07b80f5068e09a4004809b013202040d386ae801704740c5800b001a021c0f780f6800b000405086e7000e194408e802f00aa0dbc1f683ad000a19ac01881df037a07041d84031851a0a3c3844005800e0004002866d069219a2003c00101421b9c017833d00620b3c1668005051a0a6416882e1042a00d408c809700aa0dbc1f683ad0186001c34986270dda093434581e3037a07d2003c0e5000d030e00080a10dce0464017805506da0fdc1bf86350d06196430f86850316018407280870262099c08281fd0cfd025e19e82e1042a000405080c30c6a1a0c32c820b031619fc0fe86dd012d030e19e82e10002028410782090c76197c344818b0dba182404bc111020a12ba003c02f000d00d60188001059e0a6414680a10dce00bc30e80c50ce219dc126820f06aa0782018c00101421b9c01780c5018618c42f986790caa19dc01a861d00aa01841b6803107ee0adc133837f0766025c04340c38186000405080c501f6042c01ac20d0069042e00080a1018a030c07d86e7005e01541b883df07460d2431d865f0c4a062c0b181b281f7000405086e7005e1bfc31486950d9a01541b883df07460ddc0d940c3805e000405080c5036e030a070c02f0d12072c0fa8683037a077a01ac213042200d2068c1cb0d11030e05086e70c6217cc33c86550cee030c30e805500c20db41fb837f076600c415b826703e2)) (q (ReplayFast.packedGroup 6 0x96e17f816a849f060c0ba8522849b15ac2ad825d0ac107be0f7859084930a7419b424785ea0ef2122c1cf0b0d086e10d83f88447088c11285cc84870c9c18081638502058a009c1d300250906175826a847f0cac0b74171860a05c203ac32f0d5a01d211ec1cf0b0908ee0e78580824304841f04239862e089413c86f9069d08de36f8074801303ac00441bd862e06f2118c19d032505c60b8835883c30c140f0421b872e09aa10ac277038504ae09582d4842700dc1f041bd8582025a08cc2230231062e273818b09c50636109818d037a1652109c58b0b6e09642cc421184b613920f3c1e70535040e08182d4841b0ac4012420b815e068c145410787f20c541618277020d08261a982e90111081e13c82750bb9080611181ff8442176a0f8c1f10882067c22541fd833a06940d1844483f70b1c18a834a829b0d64030814d025e1aba015c13b063a00aa0fcc323000d034618380d083eb0c940f9c2b3001107c60d381a1094d05c603081708377049c0dd41ef84b2167a0f6c27707f507ae11085d683c709d437741e184fe0d7a0efc31704f21bba073c1df01ce13420efc19d032e14a20eec1970a69076e118801483b3021c0408153025d035e06b8294809f0e7c02741d7889a068426e41cb834a067423341c9889e068427041c584fa0a7c08e41c3862a0b0c1a541c185820b1c2e141bd84b616220d9c1830b7d06c613b827a833306ac2a9413180a20fcc098416982d2171a087c2c3021d064e12b855c831f095c272418d84ba095c2d1418b84ba13c207ac29f01e9056e18a815a822b098408a410d854204320c4c29f020105ce0d686be82470ac40914171839e04120b4c2c3058217020b3c4e90b1a019c2344165853e0a9c2e2410b8b7e042c2dc416385060052019c09300650576078818e82b70b0c1494159858606b4087415586ca0cba08ac32b022904fe13e807682730c8c004413784420202099c325001104c6189832e825f0b9c11a8090824b09f418286ae82470c840044121845e0d3203ac27f00e9047e1118082823b00bc01c80768237101c1a6411984ea09aa05dc0bb06b103460688080822b08ac12740a5858e0d84205810e8147028c0528300821f0c541a6410d854e170a085c2a5054216f2082c27f0121037e06f82f5001a041406f82f5001a042c0d0819d0891042e17a80df001a133c0d28456820f08bc1a540df81be041c08584cf03421122085c107034a067422b410781be04160cb80e78336065422540df81be0c94191831105ea01c40ab80a9020a06540cd819908be114c2308445027e088405b843d08c60a8c0734105820a115c228819f088602dc0bd843a820b0684294410184fa01d207dc2c305a903de1108257010503d613e82c300ea0a5401b83cc81e7088412b8277076e020a073c33904fa0ffa06fc32101be06540cd846481cb095c13b86e901c309ec02a841081bf0c8429f40dd85ea01c400640d985820d32066c1950199034e18380d1010d00460eb801103b103460288030819b06ac0c940c58282030a00cc22b0031030e195816c818309d413640bb8772020a050c0b70079022e020803f0342022a027c22304dd007e00f804e813f09c41a1403d8282055a010c0210079026e138802281331ad40484097880e0d2a04ac16905ea05c2048c305051100ce01980c081130c240aa4087860e08f2042c3070475020e183823881030c1c11b4077860a0a1203ac305050d01ce1f883da80c30fc41e8405f87ea037a02dc3a9074101661d4839880af0ea41c2405587960f22029c3cb078101461e583ba809b0fa41ee403987d20f4a015c409005500de20483d6806b101419d403188060cea017c401067500ae1f582ec804f0c8c199402586161aca011c30d0481006e186824680330c341214017861a08fa009c30d04890036187815880170c3c0ad400986160cc2003c30b0669000600085f6800b0fa41c94003813a02ea000c00500b2015c02d80010c5e17ec31c86dd0df60382000c00500b6015c02c8001000e07f4004800b001a004c33b86890d2a062c0014013801a0024002805700b6001c0fe80130a9e00641a480168033002400980190a9209dc2a64019800202843738009001a001402c805b000e002c026838107da0de43148061005e092403a40138002001402c805b000e002c006818b0cf2015c0fe8673056e00242d5400d8002001402c805b000e002c050802a80170b34320866505b21a02004c00500ae016c00381fd00b20004006800b006200e40038001000a016402b805b001600c40508009001a062c17d82f1056e1bc4299400b859a190400c8680800f001402d80570002028417882f903b6094c00580070056008c0c5854f0a92009415b801b0025009634a824d0c51008e17c82f103b6094c33b861d0cf219d4300824d0dba005c2ec40078016001402d805700b2008c00d801304ce001c334401b80360d2430486dd0d1d006e30586dd0d21004e01c868c800f0004050800500ae016c00980230316006c030800b00a61b9c0e082670d2a182415b8007004a190a011c6770cea180413380d8803700d42fc86dd0c45004e32f85fd0cba099c36e865a80170be417881db04a6001402d80590002028416680dd0016004c01182d907fa006c33440238cea1a3c0c5801b849a1522009c0010142) (ReplayFast.packedGroup 6 0x2ea081c14b05ed02ee18b803d062e008c11180bb062e045418b8023016e088a07cc45d0a5215740d7855e81af09f4030807301ae040207bc1c30496056a04ec0070139029e14180a681a308b409340bb8d52060c10840b7865a062a056c27f030e0aaa053c147014d02960a282508033098400c40a1815a0bda03cc22903a1002605d8467033614da003c0790012001a03cc007018a034400380a1034e01e405b806503ba06341ac83f907720e5c05280f7040203c207bc47108e603dc23a40f18b9a173c0fe85d0814b151c2a580f70aa1002619280090149034e16c85e080130024192821a81330c1404c40d180e202da05dc1a1032a116a03cc0790142001a03cc007061a001c06280070046029405481a700f2076c12c40b78d86001a052c03d000d028e13e829480f3069c00380230445016e13280fc801b00bc06980d1007204ba003c007016e078c1238007050a0bd40f181f3058a001c13781e300f20832003c1a705fa078c00382b301fa07cc09c825505ea0c44006815700ca03e405182a701e20d6401a83b900b6057405d811f03d5028e0d3830504d2074a003c2fd03c6069c091820d014a078c091820d0596069c182802f06c609a40b4800701520af412481e0800f19e4187800b02ae065c34d82ff05ea028c00382790d3e0a7408140a5854e0b842dc80a50b7503c6183865301e2174a091c1e302460b16165826304d20b140b486a085fb01c400682f50d8e078a17bc30506bd080610080ba85b70c5416d42bd8b76170413985c6847708ec2c5421984ee123a0e0c5cb0b0e08642db4169838205a213cc5b504f211b2150c51d053e146a078c54501e2130213cc5410a4206442d64241836e0b520f7c2bb0481077618182f6802708b4009400f8082003a015c3090055076e0f081ee83af075c0ee84de83af06540ce84d4834b075c0d2819d08c905762a285270ba613040ae856e813f0af404f4023804616c4011853d0ac606ac23481db0b4d008e01182a10b6614fc15080230aca06ac23581db0b51074e16286ee835306542694023859a09e40c38483091e10fc24681ab03b5006e138801b0046005c0e982f0803709c411681a905e2075400d428185060bf414082f1004509662cd82590b190aae2458259091109e61558484844b06841fd421b828205aa0d7c22504f2086a0a4c14902dd05fe0d7850b02fe12120d7c17d030e11fa0c8c19b035e097413a807f0321078e18b85b70ad616fc18285430a4606540d7831903c616ba18bc269062e05f4294845d0ac2076c2af431784d213fc22a85190a2e076e0cd81da858b0b1413a82790b3109a6134850b04d206bc294430d80e21b0a152c2a5061a14a2108c21109cd0a660ce84e6834f0a6422e81a709650c360ca819b08b90c2e080849286030c042b142458b2a09142df4301830613a2093c1d3024d086e0cd821a85f709f414f8076838b0c140e242ed863e0bb2074c26300490086074802085f301fc11c42f7860a0c1c2ea42f3865205b60a0816c85df0c94363426f816e002a0edc27503b5014e1e1805300b6104413742ab8556158a0edc07f03b502e605980b9002909be137826c833f0b0c0cf41738bce07ec2f440e181c205ca0d9c563036613a20e5c2f505de0bec17f81ca85e301ac0378014851b0a7c146424185660902009c27100250a5e130829684db065413642c58b2e09dc2d2412982520b1416a411980fe0462176c277035e1bba16dc2c305b5029e06580a681770c1c05d421b80fe086a175c1b707cd0ba60db810e85c70c841de42c1858217b416385ee85830b0416185ea85c30c14183858c851b09f40e1828d02b50b6e09082d2824f09c400b40bd817a049a0cbc197095a0b8425481750965097e161810f051a0a520cbc2e104bd04f609e81970111097e360825509520b8c12f84bb095e065c25c827705b60fea171c065096e1af425d80f309710b8635e8071096e12e4110806505b6091c12a84af088e066c05d4247848e055a16dc3050979000e361803d00da000a16cc1ab0dd108f611e859285af0b541f0822f06a1090609a82dc83b71b140c8c40b073a0efc120819082670ac4099406380c6076a166c0c901290b26249829f0921067e10c82d282cb050411f410d833e0a1a085c10b021a05942e54127824e03b215bc19d032e14aa0ccc1990af10a9e153850f035e14c2153c1ad0356141a134c1ad04d10a960d0819508b10a660cf81a1088d08de1108259010501f61928006801f01f4007411d84fa047206cc23701b10a5e115825186560942088c34102210a4614f82c3062a1aea12dc2f304b506f6138801a81fb0acc19b40a3814603f2098c1bd0b95033e11082590262020a04ec141013a033a147c30507de0b8c1af428d809a103a139c10f0dbe06220fec07f04e5072e05180fe8393072c0e440f5862a03d20f8c1fd03e10a2618283fa850f0c141b04285816e055a12ec2750d7d081e19480c903cd01ee03d80ee83d3081c12e85e2830b06140c381e8830b13640c28484813b027411f427f8ab609642ae426f85ca0d3a136c1ab0321088e18983ee819f033c11f41ff844607fc2e7426b843e0b82134c1ab09fd07a60c1847a828b071c0f441438286051400a4267828e052400a425d84ee176a126c557058e15520c7c18f09c5062e0c581830499))) (q (q (ReplayFast.packedGroup 6 0x16fc35e800280130c5412f4003800206cc17780010b62166c2c6816701e5000600180c500061b0c0328015000201c40ff830500120fe41ac8397077200840c68082804311c407885468007005400084f1000600540008020806306ac13a811900fe014a014c14f07f100860c0856a8007005400080030931005600a832502d9007e0a080c2802f095c00f40158d7a0bbc0018015004200a40188017032500c601884e503021572018c30501ce07b2014c02109c606042ad4021800600840148257091500a6182848b003e1212010c0030911007e0f681b501c9006e15483150586035c1f282d501c6036a00bc181031d005624785610302139a009c3e30816004a002c1210255000e0008007000600140fa81c88007001400181f5000e00041828015057604d4278846f00ce00d402b8059011e011c08980a90149005600281f5059a000c0038001060a171413e84f1097e0c54057803500b20294182814c8007000c000800503ea1652002c005000e039a002c0150d7a0012006c0af05ed0016166800d000a000c0038029002e008400d85b30b32139c110831b003d00861828021005e0fe414f802d06c608bc009855c802f07dc2c785890866138c218801680530c1401480030b250086010859c805b0c1408340298b4216d4010c25703d900561668014803f09f407a4017853e09f418d82f7003a02ac0a58125044e01e200ac001060a172c085856b0b8a004618a82c3005e0bac08d400d80221af400680030022001c00a8133002e007c13e829f05f60f541e78051004200a407b8136805315d40ce84f480430bec1ea8051000e0084118818e804304dc043815109c9007e00381a4801b0034008401b853e16ca00cc3cd079e08bc1f1801385860062008c0010022001c0e440118002004416681c50b89004600085ca800b000c0038011002608f409980e7000a0a7c182823b005e0fe41b1822f01f6006c0e782e90ab1006e0cf857e8027004400380130266005435e81a5053e0bec1e683cf045e0f8c00d82990ac1006e07d81b9042a157200bc2b7025d005600381d680270044006c00302661af400980150516005c12a800c802b001c182802f06b2071401c83b9002a005c12a858f03b213aa00ac30506b20ee40178039038a01dc173801b0b1e02140a98014803701dc17380810b1d004e0038305005e0d6401c83b90b8604fc00b825500250066120810e8023000c0008245002208740e082cd056a042c3514017853a01f40854015831e13e2009c59303b213ba006c305005e00e4006809104fa163a002c583039e163a001c00303ea005408a80070002004a001c003000a005400b806f00020084132832501a2006c13380c702d5005e00a8003002e04d415d821f059e0b7a00bc001002a0bbc04a4015800a000c0648029002e005409a82af00f6012a00bc003000a01bc0358163005203241948015026a0abc05986ab040e03fc14d807b01de071c00f8111002d00560028029009200041828007039217240f481310b45004e0e4830503d217142e483f9045e07ea002c003000a004c00c81f500020c142d1846f0b5e06bc2a14013826a0aec19480c9055e052407680b9002609aa002c00300020014009801500ea0086165810b056a0b0434b809e802b0ca40648149017200b400a8145014d0016166801900020bbc10e810b056a02b2001c00700020b3408a800303ea001403281f1060a0fe4117835906a607a4010809d011204f4172824d012d0016000800303ea0014166811503d2001c0f8830507f208bc0b981f1060a00c402a83f9045e00bc01c81e900c6008408281cd037a095413d402183e20c141fc8021045e02bc04e400380020b3408a800703e200ec03282ef060a042c00183f9015208bc03484c70996130c10a84c88077000400282cd022a001c01d807584ca01d404d403b83e20c140f4810b056a00ec0178699039a00e40de8255016a040423c85e7044a15ea05ac10b0152054c03484aa814b04f42a1404984ca0832014c029052e0794178400585de0012001c305005e00e4080800309f900160008007022a001200cc22b04c2029400c400583e20c141fc822f005e00142db856b0b4613c42c3846f097e1ba402480af036e0422056c1e903821a9201dc30500760474264409d89f6138427b82d909ad025610e82b502160b0416581c10d4d008601084b480eb006c063825a80d307a415a869d015e13c2031c57d01a6155a01dc3050416047427e4021898a130c0ef81ab0961000e182810280030084000803b02ca001c0014029828e048a010c0eb01f1000601d80070d8601c40118095007a02d400080ad0152019403a400180d200a40a0830f013a0594031824300420002025c0d104e20ca402540b3818e02cc076404b8502079c065801a8077012c07c8115016d00b601d802c80eb0c4c03a8155017615c40c3849e81871b240b74095812a0504061809501d71b0c038814102ae0cb40c680a900460a9414740bb823e08dc25081870ae5025604a81848097008c0254095817603ac04a4145839605ba025c0e7044500b6025806f03aa00b207cc023017602a407380f90306078427640f9860a03e207bc3d9081603da097c1a909b5040e1ac820905ed03d6081812481b7036c07a4127819e1272091c0c7047d02ee18b803d01ce) (ReplayFast.packedGroup 5 0xe5c0208045018100760008412803709f415180a0801b068c0064019853e00ca006c27d0019002e168800280130024000847e8013006424784850016002410c80e102ea0954123847a8033008c35e80088017000423f8003087e12140d080a9002e002c18283190036006415c848702e2125200dc485001210fc0d08489004e008c0ef848c8033121418281a102360d841ac82bf074e018400c81bb05b90066004829d055a0c2a00bc019002e13a200cc0010a36001c248817b0ac5005e000851b02ea158a009c21305a500260048498802300042b6852502ea05ec27980070935003e0008522801706b423f4009800205fa002c00103c5000e0198003000a003c004800b0ac604e401180e7001e0004285856102ee121413b80110ab6095c14440118ac2012401685648017001400081750a3600040028175001e002428c819d0612002c28e82a1050e004a007c001049e000428581790ad5002614e800506120004004850b02ee121415885630aca003c1e680290311003e1618319045e00dc08781610145002614e8309000206740ba818108fe0ac4008851c800b000426c841f084213340bd817d08f613c40d6831909d20084007829d056213ac161815904fa09cc16d8019027e0014206840f001200740398363012602fc058815b05aa0e1c101812d00bd003e00084cd02f611ec0be84f1035a139c00b826504c6003c2714017804a07e42758023058609f414f827304ee0b5c00480a90179000e0008003000e05fc291850b08fe1464019851b060a006c00b82e30a39005e000826504c6144c007c0170045002e01280e904aa07b40114003800e002c0bd848f001605ec003803b092600cc0ac840f06c61034039840b073a0f3c16181ad063a1064000849100060b2413e813f05b6028c16a812902b606fc00e821700ba057c0498483087e003c136403b800e00040bf800b02f6126419083bd000e0994131848900460c1c00b400b8ac200cc2b18305000e1214000801b0aca002c0548319055209a406c856680170004003817f0ad60c840058157054a14a403682ff02860bb401181e504a500ce2b480010a4200cc0ba84ee8067001c24b8569000205ec29040238066008c2724033800214540ba855c80470004003848b0aba05ec28a4021860a0c24274401f8002133200ac11701aa00ca001c491092e11fc2428493035a09ca000c003018a000417980028003000c0038001002a007c3618065004200ec23b85df0bca066417c85528043129401180208077008c0c38577019e15ba010c4a3024e129200fc30d000500560018325000e007c01e40038006000418040038002)) (q (ReplayFast.packedGroup 4 0x6c002810d001a0084205829d02ea07d401282c70a3d009600281f502ea0c541a58519000a09dc09c8022803b006c00384a9021a0f1c1f180250066006400e4025800e001407e86bd04aa008c0d884e680430064006401b800a12cc00b830504fa00840f884d9003600d41fc800d015e002402c8019013207d4285813b0056022411a805b0ab5008600b84b3000e00240d3801a802709f4161831500420a34149820500250086101820f0521002e002800b075600ca00ac31505860a7c13e8039009a062400a8294803f003c004401180221bd2007c00f02f6158422e8021032214a2007c01f001e061c000850a803f000400f80270a26115428580210a3200c427f401f804a007a013c0dd0d8d00960c0800102ee142a010c0210002145a010c17b0abd0046000831700210076161812a802300740108011087210bc21a80410a7606ac11c8027086d00861198024803b008420a841700520072010c02103360684214402180420104022802d01160e0c1cb80c1084605d40008426805b0104022841d085a0c2435880c080430104022803f004210b406083c300ae023403286c3084a06442144021811600841c14029835a010402280c10dee0972012c041008a010c21784390a76004402780cc80430104021839b004210b4066842a8043) (ReplayFast.packedGroup 2 0x800b002e0c1400385b30a3a00140078003001207cc35e80df0a7e0bb401140078006001400b8305062a00340078009000e07bc0fa82bf04d2039c08d400d803e005c006841b003a006c00381f1060a00141b0802f07c605d425681f50066006400982c305aa04a4096801506ba0042006c017003a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11825 : (runProg 5 (evenMask 217) (s11825,get4 s11825 0) p11825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h63 h64 h76 h79 h80 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u12 := (R u76 Z546 76)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u78 := (R u80 (R u79 (R u76 Z785 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z790 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z791 76) 79) 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s11825 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1974,Z3877,(R Z6068 u95 95)⟩,⟨(R Z620 u15 15),(R u121 Z2547 121),Z5091,Z6636⟩,⟨Z1076,(R u121 Z2964 121),(R Z5422 u93 93),Z1076⟩,⟨(R u28 Z1405 28),Z3445,(R (R (R Z5656 u36 36) u100 100) u112 112),(R u28 Z1405 28)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z2086 57),(R (R Z4267 u36 36) u100 100),(R Z6212 u75 75)⟩,⟨(R u65 Z849 65),Z2668,(R Z5157 u109 109),(R (R Z7795 u95 95) u111 111)⟩,⟨(R u7 Z1146 7),(R u121 Z3046 121),(R (R Z5451 u36 36) u100 100),(R u7 Z1146 7)⟩,⟨(R u62 Z1516 62),Z3596,(R (R Z5677 u36 36) u100 100),(R u62 Z1516 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2185,(R Z4921 u78 78),Z6380⟩,⟨Z938,(R u63 Z2827 63),(R Z5271 u114 114),Z938⟩,⟨(R u121 Z1265 121),(R u126 Z3207 126),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u121 Z1265 121)⟩,⟨(R u1 Z1672 1),Z3739,(R (R (R Z5698 u36 36) u100 100) u117 117),(R u1 Z1672 1)⟩⟩,⟨⟨(R u1 Z398 1),(R u76 Z2272 76),(R (R Z4982 u78 78) u96 96),Z6492⟩,⟨Z980,(R Z2930 u128 128),(R Z5350 u96 96),Z980⟩,⟨(R u28 Z1346 28),Z3331,(R (R (R (R Z5591 u36 36) u96 96) u100 100) u112 112),(R u28 Z1346 28)⟩,⟨(R Z1790 u36 36),Z3826,(R Z5812 u117 117),(R Z1790 u36 36)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u7 Z1990 7),Z3881,(R Z6092 u111 111)⟩,⟨Z657,(R Z2585 u54 54),(R (R Z5128 u36 36) u100 100),(R Z6664 u111 111)⟩,⟨(R Z1102 u54 54),(R u62 (R u57 Z2972 57) 62),(R (R Z5427 u93 93) u117 117),(R Z1102 u54 54)⟩,⟨Z1455,Z3498,(R (R Z5663 u36 36) u100 100),Z1455⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z2099 57),(R (R Z4371 u93 93) u96 96),(R Z6232 u75 75)⟩,⟨Z864,Z2679,(R (R Z5196 u36 36) u100 100),Z864⟩,⟨Z1191,(R u121 Z3059 121),(R (R (R (R Z5509 u36 36) u93 93) u96 96) u100 100),Z1191⟩,⟨Z1554,Z3620,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1554⟩⟩,⟨⟨Z267,Z2189,(R (R Z4938 u78 78) u93 93),(R Z6416 u95 95)⟩,⟨Z952,(R u63 Z2839 63),Z5305,Z952⟩,⟨(R u121 Z1277 121),(R u63 Z3231 63),(R (R Z5551 u93 93) u109 109),(R u121 Z1277 121)⟩,⟨(R u65 Z1692 65),Z3762,(R (R (R Z5703 u36 36) u100 100) u117 117),(R u65 Z1692 65)⟩⟩,⟨⟨(R u76 Z469 76),Z2313,(R (R (R (R Z4996 u36 36) u78 78) u100 100) u114 114),(R Z6524 u111 111)⟩,⟨Z999,(R u57 Z2946 57),(R (R (R Z5357 u36 36) u100 100) u114 114),Z999⟩,⟨(R (R (R Z1388 u75 75) u92 92) u95 95),Z3357,(R (R (R Z5595 u36 36) u96 96) u100 100),(R (R (R Z1388 u75 75) u92 92) u95 95)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z3830,(R (R Z5848 u112 112) u117 117),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1996 7),Z3885,Z6168⟩,⟨Z811,Z2632,(R (R (R Z5132 u36 36) u100 100) u114 114),Z6688⟩,⟨(R Z1126 u94 94),Z3018,(R (R Z5439 u96 96) u117 117),(R Z1126 u94 94)⟩,⟨(R Z1470 u61 61),Z3524,(R (R (R Z5668 u36 36) u100 100) u117 117),(R Z1470 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2123 121),(R (R Z4473 u36 36) u100 100),(R (R Z6260 u77 77) u95 95)⟩,⟨Z885,Z2701,(R Z5233 u93 93),Z885⟩,⟨Z1205,(R (R Z3119 u92 92) u128 128),(R (R (R Z5515 u93 93) u96 96) u114 114),Z1205⟩,⟨(R u63 Z1571 63),Z3651,(R (R (R (R Z5687 u36 36) u100 100) u112 112) u114 114),(R u63 Z1571 63)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z2239 u75 75),(R (R Z4952 u78 78) u93 93),Z6452⟩,⟨(R (R Z969 u67 67) u87 87),Z2878,(R (R (R Z5328 u36 36) u93 93) u100 100),(R (R Z969 u67 67) u87 87)⟩,⟨(R u28 Z1300 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5570 u93 93) u112 112),(R u28 Z1300 28)⟩,⟨(R Z1734 u36 36),Z3778,(R Z5772 u112 112),(R Z1734 u36 36)⟩⟩,⟨⟨(R u76 Z482 76),(R u126 Z2391 126),(R Z5019 u78 78),(R Z6576 u95 95)⟩,⟨Z1032,(R u121 Z2954 121),(R (R Z5361 u36 36) u100 100),Z1032⟩,⟨(R (R (R Z1392 u75 75) u92 92) u95 95),Z3386,(R (R Z5613 u96 96) u117 117),(R (R (R Z1392 u75 75) u92 92) u95 95)⟩,⟨Z1897,Z3861,Z5910,Z1897⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2044,(R (R Z4141 u36 36) u100 100),(R Z6188 u75 75)⟩,⟨(R u1 Z828 1),Z2658,(R (R Z5136 u36 36) u100 100),(R Z7170 u111 111)⟩,⟨(R u7 Z1137 7),(R u63 (R u57 Z3031 57) 63),(R (R (R Z5447 u36 36) u100 100) u112 112),(R u7 Z1137 7)⟩,⟨(R u62 Z1509 62),Z3570,(R (R (R Z5673 u36 36) u100 100) u112 112),(R u62 Z1509 62)⟩⟩,⟨⟨(R Z164 u36 36),(R Z2159 u46 46),(R (R Z4623 u109 109) u112 112),(R Z6276 u77 77)⟩,⟨Z902,(R u126 Z2812 126),(R (R Z5249 u36 36) u100 100),Z902⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R u62 Z3190 62),(R (R (R Z5523 u36 36) u93 93) u100 100),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R u28 Z1617 28),Z3710,(R (R (R Z5693 u36 36) u100 100) u114 114),(R u28 Z1617 28)⟩⟩,⟨⟨(R u7 Z340 7),Z2245,(R (R (R (R Z4967 u36 36) u78 78) u93 93) u100 100),Z6468⟩,⟨Z973,Z2914,(R (R (R Z5340 u36 36) u96 96) u100 100),Z973⟩,⟨(R (R Z1337 u92 92) u94 94),Z3322,(R (R (R Z5587 u36 36) u96 96) u100 100),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),Z3786,(R (R Z5792 u109 109) u117 117),(R (R Z1764 u100 100) u114 114)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R u63 Z2413 63),(R Z5049 u78 78),(R Z6600 u95 95)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R u121 Z2959 121),(R Z5398 u112 112),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u28 Z1398 28),Z3425,(R (R Z5641 u96 96) u114 114),(R u28 Z1398 28)⟩,⟨Z1928,Z3873,(R Z6036 u75 75),Z1928⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1984 7),Z3878,Z6072⟩,⟨(R Z621 u15 15),(R u121 Z2548 121),(R (R (R Z5103 u36 36) u93 93) u100 100),(R Z6644 u111 111)⟩,⟨Z1077,(R u62 (R u57 Z2966 57) 62),(R (R Z5423 u93 93) u109 109),Z1077⟩,⟨(R u28 Z1407 28),Z3451,(R (R Z5658 u36 36) u100 100),(R u28 Z1407 28)⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z2089 57),(R Z4283 u109 109),(R Z6216 u75 75)⟩,⟨(R u65 Z854 65),Z2670,(R Z5159 u114 114),Z7810⟩,⟨(R u7 Z1148 7),(R u121 Z3047 121),(R (R Z5452 u36 36) u100 100),(R u7 Z1148 7)⟩,⟨(R u62 Z1518 62),Z3610,(R (R Z5678 u36 36) u100 100),(R u62 Z1518 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2186,(R (R Z4923 u78 78) u93 93),(R Z6392 u111 111)⟩,⟨Z940,(R u63 Z2830 63),Z5283,Z940⟩,⟨(R u121 Z1270 121),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u121 Z1270 121)⟩,⟨(R u1 Z1677 1),Z3741,(R (R Z5699 u36 36) u100 100),(R u1 Z1677 1)⟩⟩,⟨⟨(R u65 Z422 65),(R u76 Z2278 76),(R (R (R Z4985 u78 78) u96 96) u114 114),(R Z6500 u95 95)⟩,⟨(R u28 Z981 28),(R u57 Z2939 57),(R (R Z5353 u36 36) u100 100),(R u28 Z981 28)⟩,⟨(R u28 Z1347 28),Z3335,(R (R (R (R Z5592 u36 36) u96 96) u100 100) u114 114),(R u28 Z1347 28)⟩,⟨Z1791,Z3827,(R (R Z5821 u109 109) u112 112),Z1791⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u7 Z1992 7),Z3882,Z6100⟩,⟨(R (R Z676 u16 16) u46 46),(R Z2586 u54 54),(R (R Z5129 u36 36) u100 100),Z6668⟩,⟨Z1103,(R u126 (R u121 Z2992 121) 126),(R (R (R Z5431 u36 36) u96 96) u100 100),Z1103⟩,⟨Z1461,Z3503,(R (R (R Z5665 u36 36) u100 100) u112 112),Z1461⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z2112 121),(R (R Z4391 u93 93) u109 109),(R Z6244 u77 77)⟩,⟨Z873,Z2681,Z5206,Z873⟩,⟨Z1197,(R u121 Z3060 121),(R (R Z5511 u93 93) u96 96),Z1197⟩,⟨(R u63 Z1557 63),Z3632,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u63 Z1557 63)⟩⟩,⟨⟨Z292,Z2194,(R (R Z4939 u78 78) u96 96),Z6424⟩,⟨Z958,(R (R (R Z2873 u87 87) u117 117) u127 127),Z5310,Z958⟩,⟨(R u28 Z1290 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5557 u93 93),(R u28 Z1290 28)⟩,⟨(R u65 Z1698 65),Z3763,(R (R Z5705 u36 36) u100 100),(R u65 Z1698 65)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z2318 u46 46) u61 61),(R (R (R Z4997 u36 36) u78 78) u100 100),Z6528⟩,⟨Z1000,(R u57 Z2947 57),(R (R Z5358 u36 36) u100 100),Z1000⟩,⟨(R (R Z1389 u92 92) u95 95),Z3382,(R (R (R Z5596 u36 36) u96 96) u100 100),(R (R Z1389 u92 92) u95 95)⟩,⟨Z1871,Z3833,(R Z5864 u117 117),Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1997 7),(R Z4063 u78 78),(R (R Z6172 u75 75) u77 77)⟩,⟨(R u1 Z814 1),Z2634,(R (R Z5133 u36 36) u100 100),(R Z6704 u111 111)⟩,⟨(R Z1128 u94 94),(R u63 (R u57 Z3019 57) 63),(R (R Z5444 u36 36) u100 100),(R Z1128 u94 94)⟩,⟨(R Z1471 u61 61),Z3531,(R (R Z5669 u36 36) u100 100),(R Z1471 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z2136,(R (R Z4475 u36 36) u100 100),(R Z6264 u77 77)⟩,⟨Z891,Z2710,(R (R (R Z5235 u36 36) u96 96) u100 100),Z891⟩,⟨Z1207,(R (R Z3120 u92 92) u128 128),(R (R (R Z5517 u93 93) u96 96) u117 117),Z1207⟩,⟨(R Z1574 u15 15),Z3663,(R (R (R Z5688 u36 36) u100 100) u112 112),(R Z1574 u15 15)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z2241 u75 75) u111 111),(R (R Z4953 u78 78) u96 96),(R Z6457 u95 95)⟩,⟨Z970,(R (R Z2899 u54 54) u64 64),(R Z5330 u93 93),Z970⟩,⟨(R u28 Z1302 28),Z3317,(R (R Z5575 u93 93) u114 114),(R u28 Z1302 28)⟩,⟨Z1743,Z3780,(R (R Z5775 u114 114) u117 117),Z1743⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z2402,(R Z5027 u78 78),(R Z6580 u95 95)⟩,⟨Z1044,(R u121 Z2956 121),(R Z5375 u112 112),Z1044⟩,⟨(R (R Z1393 u75 75) u95 95),Z3388,(R (R Z5617 u96 96) u109 109),(R (R Z1393 u75 75) u95 95)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z3863,(R Z5918 u95 95),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2053 u36 36),(R (R Z4205 u36 36) u100 100),(R Z6192 u75 75)⟩,⟨(R u1 Z830 1),Z2663,(R Z5150 u112 112),(R Z7538 u95 95)⟩,⟨(R u7 Z1141 7),(R u57 Z3032 57),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u7 Z1141 7)⟩,⟨(R u62 Z1510 62),Z3589,(R (R (R Z5674 u36 36) u100 100) u114 114),(R u62 Z1510 62)⟩⟩,⟨⟨(R u76 Z181 76),(R Z2161 u46 46),(R (R Z4907 u78 78) u93 93),(R (R Z6284 u77 77) u111 111)⟩,⟨(R Z913 u114 114),(R u126 Z2813 126),(R (R (R Z5251 u36 36) u100 100) u112 112),(R Z913 u114 114)⟩,⟨(R u57 Z1239 57),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R (R Z5525 u36 36) u93 93) u100 100) u112 112),(R u57 Z1239 57)⟩,⟨(R (R Z1630 u16 16) u64 64),Z3713,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R (R Z1630 u16 16) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z2248,(R (R Z4977 u78 78) u93 93),Z6472⟩,⟨(R u28 Z975 28),Z2923,(R Z5342 u96 96),(R u28 Z975 28)⟩,⟨(R (R Z1340 u92 92) u94 94),Z3325,(R (R (R Z5588 u36 36) u96 96) u100 100),(R (R Z1340 u92 92) u94 94)⟩,⟨Z1765,Z3787,(R Z5794 u109 109),Z1765⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5076 u36 36) u100 100),(R Z6620 u111 111)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R u121 Z2960 121),(R Z5401 u112 112),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u28 Z1399 28),Z3427,(R Z5645 u96 96),(R u28 Z1399 28)⟩,⟨Z1951,Z3874,(R Z6040 u77 77),Z1951⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1986 7),Z3879,Z6076⟩,⟨(R Z623 u15 15),(R Z2581 u54 54),(R (R (R Z5115 u36 36) u96 96) u100 100),Z6648⟩,⟨Z1079,(R u62 (R u57 Z2970 57) 62),(R (R Z5424 u93 93) u112 112),Z1079⟩,⟨(R u28 Z1409 28),Z3458,(R (R Z5660 u36 36) u100 100),(R u28 Z1409 28)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z2095 57),(R Z4319 u96 96),(R (R Z6224 u75 75) u111 111)⟩,⟨(R u65 Z856 65),Z2671,(R Z5181 u114 114),(R Z7846 u111 111)⟩,⟨(R u7 Z1149 7),(R u121 Z3048 121),(R Z5466 u112 112),(R u7 Z1149 7)⟩,⟨(R u62 Z1519 62),Z3613,(R (R (R (R Z5680 u36 36) u100 100) u109 109) u112 112),(R u62 Z1519 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2187,(R (R Z4924 u78 78) u96 96),Z6400⟩,⟨Z942,Z2832,(R Z5290 u109 109),Z942⟩,⟨(R u121 Z1271 121),(R u63 Z3228 63),(R (R Z5545 u93 93) u114 114),(R u121 Z1271 121)⟩,⟨(R u1 Z1678 1),Z3756,(R (R Z5700 u36 36) u100 100),(R u1 Z1678 1)⟩⟩,⟨⟨Z440,(R u76 Z2284 76),(R (R Z4986 u78 78) u96 96),Z6508⟩,⟨Z989,(R u57 Z2941 57),(R (R Z5354 u36 36) u100 100),Z989⟩,⟨(R u28 Z1349 28),Z3337,(R (R (R Z5593 u36 36) u96 96) u100 100),(R u28 Z1349 28)⟩,⟨Z1805,Z3828,(R (R Z5826 u109 109) u114 114),Z1805⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u7 Z1993 7),Z3883,(R Z6104 u75 75)⟩,⟨(R Z677 u46 46),Z2613,(R (R (R Z5130 u36 36) u100 100) u109 109),Z6672⟩,⟨Z1105,(R u126 (R u121 Z2997 121) 126),(R (R Z5435 u96 96) u109 109),Z1105⟩,⟨Z1464,Z3505,(R (R (R Z5666 u36 36) u100 100) u114 114),Z1464⟩⟩,⟨⟨Z87,(R u121 Z2117 121),(R (R Z4439 u96 96) u109 109),(R Z6248 u77 77)⟩,⟨Z877,Z2697,(R (R Z5210 u36 36) u100 100),Z877⟩,⟨Z1202,Z3071,(R (R Z5512 u93 93) u96 96),Z1202⟩,⟨(R u63 Z1560 63),Z3645,(R (R (R Z5684 u36 36) u100 100) u109 109),(R u63 Z1560 63)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z2207,(R Z4947 u78 78),Z6428⟩,⟨(R (R Z964 u67 67) u87 87),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z5315 u36 36) u100 100),(R (R Z964 u67 67) u87 87)⟩,⟨(R u28 Z1291 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5559 u93 93) u109 109) u112 112),(R u28 Z1291 28)⟩,⟨Z1712,Z3775,Z5759,Z1712⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z2319 u46 46) u61 61),(R (R (R Z4999 u36 36) u78 78) u100 100),Z6532⟩,⟨(R Z1018 u92 92),(R (R u57 Z2948 57) u61 61),(R (R (R Z5359 u36 36) u100 100) u117 117),(R Z1018 u92 92)⟩,⟨(R (R (R Z1390 u75 75) u92 92) u95 95),Z3384,(R (R Z5610 u96 96) u112 112),(R (R (R Z1390 u75 75) u92 92) u95 95)⟩,⟨Z1885,Z3854,Z5866,Z1885⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2030,(R (R Z4071 u78 78) u96 96),(R Z6180 u75 75)⟩,⟨(R u1 Z817 1),Z2635,(R (R (R Z5134 u36 36) u100 100) u117 117),(R Z6708 u111 111)⟩,⟨(R u7 Z1132 7),(R u63 (R u57 Z3029 57) 63),(R (R Z5445 u36 36) u100 100),(R u7 Z1132 7)⟩,⟨(R u62 Z1504 62),Z3545,(R (R Z5670 u36 36) u100 100),(R u62 Z1504 62)⟩⟩,⟨⟨(R Z162 u12 12),Z2145,(R (R Z4507 u36 36) u100 100),(R Z6268 u77 77)⟩,⟨Z895,(R (R Z2713 u100 100) u114 114),(R Z5245 u96 96),Z895⟩,⟨Z1221,(R Z3121 u92 92),(R (R Z5518 u93 93) u96 96),Z1221⟩,⟨(R u28 Z1607 28),Z3689,(R (R (R Z5690 u36 36) u100 100) u112 112),(R u28 Z1607 28)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z2242,(R (R (R Z4954 u36 36) u78 78) u100 100),(R Z6460 u95 95)⟩,⟨Z971,(R (R Z2900 u54 54) u64 64),(R Z5337 u93 93),Z971⟩,⟨Z1313,Z3318,(R Z5579 u93 93),Z1313⟩,⟨Z1756,Z3782,(R Z5777 u114 114),Z1756⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R u63 Z2404 63),(R (R Z5040 u78 78) u112 112),(R Z6584 u95 95)⟩,⟨Z1047,(R u121 Z2957 121),(R Z5383 u112 112),Z1047⟩,⟨(R u28 Z1395 28),Z3390,(R (R Z5618 u96 96) u112 112),(R u28 Z1395 28)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3866,(R Z5942 u111 111),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2077 u100 100) u103 103) u112 112),(R Z4263 u96 96),(R (R Z6200 u75 75) u95 95)⟩,⟨(R u65 Z840 65),Z2666,(R Z5151 u114 114),(R Z7564 u111 111)⟩,⟨(R u7 Z1143 7),(R u57 Z3033 57),(R (R Z5449 u36 36) u100 100),(R u7 Z1143 7)⟩,⟨(R u62 Z1513 62),Z3591,(R (R Z5675 u36 36) u100 100),(R u62 Z1513 62)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z2162 u46 46),(R (R Z4908 u78 78) u96 96),(R Z6292 u77 77)⟩,⟨Z917,(R u126 Z2818 126),(R (R (R Z5252 u36 36) u100 100) u114 114),Z917⟩,⟨(R u57 Z1242 57),(R u126 Z3197 126),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R u57 Z1242 57)⟩,⟨Z1659,Z3733,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1659⟩⟩,⟨⟨(R u7 Z344 7),Z2254,(R (R (R (R Z4979 u36 36) u78 78) u96 96) u100 100),Z6476⟩,⟨Z976,(R Z2926 u128 128),(R Z5347 u96 96),Z976⟩,⟨Z1341,Z3326,(R (R (R Z5589 u36 36) u96 96) u100 100),Z1341⟩,⟨(R Z1787 u36 36),Z3789,(R Z5800 u112 112),(R Z1787 u36 36)⟩⟩,⟨⟨Z605,(R u57 Z2509 57),(R Z5088 u93 93),Z6628⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u121 Z2961 121),Z5410,(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u28 Z1401 28),Z3428,(R (R Z5648 u96 96) u117 117),(R u28 Z1401 28)⟩,⟨Z1954,Z3875,Z6056,Z1954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1987 7),Z3880,Z6080⟩,⟨(R Z625 u15 15),(R Z2582 u54 54),(R (R Z5127 u36 36) u100 100),Z6652⟩,⟨Z1082,(R u62 (R u57 Z2971 57) 62),(R (R Z5425 u93 93) u114 114),Z1082⟩,⟨(R u28 Z1412 28),Z3488,(R (R Z5661 u36 36) u100 100),(R u28 Z1412 28)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z2097 57),(R Z4339 u109 109),(R Z6228 u75 75)⟩,⟨Z859,Z2677,(R Z5195 u96 96),Z7848⟩,⟨Z1182,(R u121 Z3058 121),(R Z5467 u114 114),Z1182⟩,⟨(R u62 Z1520 62),Z3615,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R u62 Z1520 62)⟩⟩,⟨⟨Z247,Z2188,(R (R (R Z4925 u36 36) u78 78) u100 100),Z6404⟩,⟨Z945,(R u63 Z2836 63),(R Z5296 u112 112),Z945⟩,⟨(R u121 Z1276 121),(R u63 Z3229 63),(R Z5549 u93 93),(R u121 Z1276 121)⟩,⟨(R u65 Z1689 65),Z3759,(R (R (R Z5702 u36 36) u100 100) u117 117),(R u65 Z1689 65)⟩⟩,⟨⟨Z459,Z2310,(R (R Z4989 u78 78) u96 96),Z6512⟩,⟨Z997,(R u57 Z2945 57),(R (R (R Z5356 u36 36) u100 100) u112 112),Z997⟩,⟨Z1358,Z3351,(R (R (R (R Z5594 u36 36) u96 96) u100 100) u117 117),Z1358⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z3829,(R Z5845 u112 112),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u7 Z1995 7),Z3884,(R Z6160 u111 111)⟩,⟨(R (R Z678 u16 16) u46 46),Z2619,(R (R (R Z5131 u36 36) u100 100) u112 112),(R Z6680 u111 111)⟩,⟨Z1114,(R u126 (R u121 Z2998 121) 126),(R (R Z5437 u96 96) u114 114),Z1114⟩,⟨(R Z1469 u61 61),Z3519,(R (R Z5667 u36 36) u100 100),(R Z1469 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2119 121),(R (R Z4443 u96 96) u112 112),(R Z6252 u77 77)⟩,⟨Z882,Z2699,(R (R (R Z5223 u36 36) u93 93) u100 100),Z882⟩,⟨Z1203,(R Z3092 u64 64),(R (R (R Z5513 u93 93) u96 96) u109 109),Z1203⟩,⟨(R u63 Z1566 63),Z3647,(R (R (R Z5685 u36 36) u100 100) u109 109),(R u63 Z1566 63)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z2238 u75 75) u111 111),(R Z4950 u78 78),(R Z6440 u111 111)⟩,⟨(R (R Z966 u67 67) u87 87),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z5327 u93 93) u96 96),(R (R Z966 u67 67) u87 87)⟩,⟨(R u28 Z1299 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u28 Z1299 28)⟩,⟨Z1729,Z3776,(R Z5766 u109 109),Z1729⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z2320 u46 46) u61 61),(R (R (R Z5000 u36 36) u78 78) u100 100),(R Z6572 u95 95)⟩,⟨(R Z1021 u92 92),(R u121 Z2953 121),(R (R Z5360 u36 36) u100 100),(R Z1021 u92 92)⟩,⟨(R (R Z1391 u75 75) u92 92),Z3385,(R (R Z5611 u96 96) u114 114),(R (R Z1391 u75 75) u92 92)⟩,⟨Z1888,Z3859,(R Z5869 u117 117),Z1888⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2038,(R (R Z4091 u78 78) u109 109),(R Z6184 u75 75)⟩,⟨(R u1 Z823 1),Z2646,(R (R Z5135 u36 36) u100 100),Z6712⟩,⟨(R u7 Z1135 7),(R u63 (R u57 Z3030 57) 63),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u7 Z1135 7)⟩,⟨(R u62 Z1507 62),Z3566,(R (R (R Z5672 u36 36) u100 100) u109 109),(R u62 Z1507 62)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z2157 u46 46),(R Z4595 u112 112),(R Z6272 u77 77)⟩,⟨Z901,Z2735,(R (R Z5248 u36 36) u100 100),Z901⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z3123 u92 92) u128 128),(R (R Z5519 u93 93) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R u28 Z1611 28),Z3708,(R (R (R Z5691 u36 36) u100 100) u112 112),(R u28 Z1611 28)⟩⟩,⟨⟨(R u7 Z335 7),Z2243,(R (R (R Z4966 u78 78) u93 93) u96 96),Z6464⟩,⟨(R u28 Z972 28),Z2911,(R Z5338 u93 93),(R u28 Z972 28)⟩,⟨(R (R Z1336 u92 92) u94 94),Z3319,(R (R Z5582 u93 93) u117 117),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z3784,(R (R Z5790 u109 109) u114 114),(R (R Z1759 u100 100) u114 114)⟩⟩,⟨⟨(R Z519 u15 15),(R u63 Z2407 63),(R (R Z5045 u78 78) u114 114),(R (R Z6592 u95 95) u111 111)⟩,⟨Z1049,(R u121 Z2958 121),Z5388,Z1049⟩,⟨(R u28 Z1396 28),Z3422,(R (R Z5619 u96 96) u114 114),(R u28 Z1396 28)⟩,⟨Z1924,Z3868,Z6024,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R Z4265 u36 36) u100 100),(R Z6208 u75 75)⟩,⟨(R u65 Z843 65),Z2667,(R Z5153 u117 117),(R Z7659 u95 95)⟩,⟨(R u7 Z1145 7),(R u57 Z3034 57),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u7 Z1145 7)⟩,⟨(R u62 Z1515 62),Z3595,(R (R (R Z5676 u36 36) u100 100) u117 117),(R u62 Z1515 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2183,(R (R (R Z4909 u36 36) u78 78) u100 100),Z6376⟩,⟨Z935,Z2825,(R (R Z5256 u36 36) u100 100),Z935⟩,⟨(R u57 Z1248 57),(R u126 Z3198 126),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u57 Z1248 57)⟩,⟨(R u1 Z1663 1),Z3735,(R (R (R Z5696 u36 36) u100 100) u114 114),(R u1 Z1663 1)⟩⟩,⟨⟨(R u1 Z392 1),Z2271,(R (R Z4981 u78 78) u96 96),(R Z6484 u111 111)⟩,⟨(R u28 Z978 28),(R Z2928 u128 128),(R Z5349 u96 96),(R u28 Z978 28)⟩,⟨(R u28 Z1343 28),Z3328,(R (R (R (R Z5590 u36 36) u96 96) u100 100) u109 109),(R u28 Z1343 28)⟩,⟨(R Z1788 u36 36),Z3823,(R Z5805 u114 114),(R Z1788 u36 36)⟩⟩,⟨⟨Z609,(R u57 Z2512 57),(R (R Z5090 u36 36) u100 100),Z6632⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u121 Z2963 121),(R (R (R Z5419 u36 36) u93 93) u100 100),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u28 Z1403 28),Z3443,(R (R Z5653 u36 36) u100 100),(R u28 Z1403 28)⟩,⟨Z1971,Z3876,Z6060,Z1971⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11825 ok11825)
