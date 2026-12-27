import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s39947 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 8560289124092278980616) (lf 90117)) (node (lf 53330676293661) (lf 1117009264881107028) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953567408) (lf 131952938975276) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 138000118751274) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3408249) (lf 8191029990041315360788) (lf 1155211)) (node (lf 96768164659336) (lf 9150359763266782461976) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979639883) (lf 12214288438) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040041) (lf 1130494776001740822) (lf 2040041) (lf 2040041))) (node (node (lf 14161191059) (lf 1035913685531148316) (lf 7969930271034297679894) (lf 14161191059)) (node (lf 16040583343) (lf 8264916049926136627228) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1117009263874179130) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 1130525563669954602) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 1035927978913873974) (lf 8560262124484747264048) (lf 18143619751945)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 1080976068272013388) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 6272559592575707807752) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3391821) (lf 8781316788803793485836) (lf 1204359)) (node (lf 15235063971) (lf 9329000538) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 129757943185572) (lf 1130496974085505032) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 112711552835717) (lf 136348770959367) (lf 891794094777696276) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 8486322012608304431128) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124497688531386380) (lf 112162400469046) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742765) (lf 1130511268944838682) (lf 7315742765) (lf 7315742765))) (node (node (lf 83418980732527781374738436) (lf 94567328858156) (lf 8560226083593100328986) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 819740897981153308) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 918839883140268096) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 972881980969123902) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 9060433978) (lf 8560289153779092930622) (lf 972861642219094152)) (node (lf 8120705049) (lf 9150404810258172526636) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570708) (lf 123159530176596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227927) (lf 7453160220494521352200) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 855760899175350284) (lf 2483134469)) (node (lf 12148056197) (lf 1117019160754192486) (lf 12148056197) (lf 12148056197)) (node (lf 117661100425350) (lf 8265096207105371308084) (lf 117661100425350) (lf 117661100425350)) (node (lf 128108608643239) (lf 137998104789004) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187979) (lf 954846692946640920) (lf 7674755343157132083220) (lf 1187979)) (node (lf 90673421238059478307651596) (lf 9150449835259330035736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1080963973643976758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143398363182) (lf 138002668584992) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136283269) (lf 864790093830291508) (lf 7010555471708161441828) (lf 117110136283269)) (node (lf 3959840803) (lf 7527136358968959959068) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 963875880487796800) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775456473) (lf 1130525565549002822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10470252682) (lf 1008911878976176192) (lf 8560289158177139441734) (lf 10470252682)) (node (lf 4362575925) (lf 9150449846254446313516) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 126458199326806) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 6272640657369000624136) (lf 3293473) (lf 3293473)))) (node (node (node (lf 581639) (lf 3244399) (lf 8560081960708442816524) (lf 581639)) (node (lf 12282355879) (lf 16644137080) (lf 12282355879) (lf 12282355879)) (node (lf 5436383241) (lf 8855446060660679245876) (lf 5436383241) (lf 5436383241)) (node (lf 9076843046387410583718) (lf 137998641659924) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436219409) (lf 10201686040) (lf 7305658333195195957270) (lf 5436219409)) (node (lf 7449485359) (lf 10201284632) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 136351656640566) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992432) (lf 1130507971215212582) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782161559) (lf 12080701492) (lf 7969786166841337839658) (lf 118209782161559)) (node (lf 12148162708) (lf 9150548916650155622428) (lf 12148162708) (lf 12148162708)) (node (lf 9076798001593970114710) (lf 1116998268758081600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16779149532) (lf 1130531064717836382) (lf 16779149532) (lf 16779149532))) (node (node (lf 120956816408724) (lf 112159246598220) (lf 120956816408724) (lf 120956816408724)) (node (lf 106115691372719) (lf 117659287601196) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 7305793433487435923464) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 6051198665889813790732) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1008923973335646294) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 7822239241346715402292) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 138003608412254) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3506553) (lf 6272586620770541846548) (lf 1155085)) (node (lf 127555161342088) (lf 7084360455804573614104) (lf 127555161342088) (lf 127555161342088)) (node (lf 99740291233317385855918090) (lf 864791190053584950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 1130512368188047382) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 765696601867157530) (lf 12013756563)) (node (lf 62126769446957) (lf 9150359765465805717532) (lf 62126769446957) (lf 62126769446957)) (node (lf 963886882651390098) (lf 7114276922) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023635) (lf 1130511270421233712) (lf 2023635) (lf 2023635))) (node (node (lf 2214797321) (lf 1116992771199516679) (lf 7674737351848366751806) (lf 2214797321)) (node (lf 1107986125593821334) (lf 8486313016404165951532) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769369) (lf 131955086458956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7305577260705321746440) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3375445) (lf 7969669056758351577100) (lf 1335435)) (node (lf 12013887651) (lf 737291) (lf 12013887651) (lf 12013887651)) (node (lf 14295802051) (lf 8265006135112823734324) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 774702701744422923) (lf 7674593213570546450452) (lf 7527046280383705464964)) (node (lf 95669055742090) (lf 100065759117336) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082829) (lf 954863183674900534) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974509) (lf 1130522264061280282) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 1080958476085461003) (lf 972874282441244704) (lf 99516339626131)) (node (lf 106114751766673) (lf 7896026204447548293148) (lf 106114751766673) (lf 106114751766673)) (node (lf 990909030104334484) (lf 8855355995265201438784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 1071961172771455038) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673631771) (lf 9329000506) (lf 8560181070686570725444) (lf 32437673631771)) (node (lf 33539064422427) (lf 963864884029112364) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570648) (lf 1117009263874359380) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3490073) (lf 693629111553441800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 972854491231813644) (lf 10000343173)) (node (lf 12148121765) (lf 131948912394247) (lf 12148121765) (lf 12148121765)) (node (lf 5436399685) (lf 116560312827956) (lf 5436399685) (lf 5436399685)) (node (lf 135805324288199) (lf 1130500272888872972) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433735) (lf 83568923705355) (lf 8560226080294565445652) (lf 1433735)) (node (lf 95119232770189) (lf 8855355973274968883224) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1008906379203444790) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235950) (lf 138004682096672) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230218758660702340) (lf 954862086377865268) (lf 7010528451209908797478) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 8486367050803601473564) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1008911876090445888) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712007896) (lf 1130522267282505802) (lf 16712007896) (lf 16712007896))) (node (node (lf 18143888236565) (lf 1080969473014235200) (lf 8191327257303536304202) (lf 18143888236565)) (node (lf 4094074909) (lf 8486421102795223040044) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034775) (lf 136353804124246) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 8781397851398063046664) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3342703) (lf 8560199054298754662412) (lf 1630343)) (node (lf 127005875364007) (lf 7526974227183351070744) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159889) (lf 9150620987438333214772) (lf 7047159889) (lf 7047159889)) (node (lf 66528037642343) (lf 1130500273425743892) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456905) (lf 810733704162213916) (lf 7453250300183650320406) (lf 11879456905)) (node (lf 4228243495) (lf 8855473066865280729112) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1008911876090232890) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 1130517866820010022) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386017198214) (lf 100064886734902) (lf 8560145027595900534826) (lf 963870386017198214)) (node (lf 4228309031) (lf 10469720092) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 136352327729216) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 5534653800828964536328) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1117004867103031372) (lf 2214846491) (lf 2214846491)) (node (lf 105565935550638) (lf 1008900881645305900) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332287299617) (lf 15435907174) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 8560172030501967134728) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 7010429357724455305228) (lf 548899)) (node (lf 2617548835) (lf 1080981567373705302) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8486322028001467220020) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130484879457419272) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3391869) (lf 7674539170375017906196) (lf 42334217805837)) (node (lf 32438747504683) (lf 8264952076524132401176) (lf 32438747504683) (lf 32438747504683)) (node (lf 112163810721930) (lf 8855301946572114755638) (lf 112163810721930) (lf 112163810721930)) (node (lf 58830516477995) (lf 1130525562327777302) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46732801122323) (lf 819749699241558060) (lf 909811792090497050) (lf 46732801122323)) (node (lf 11216124835161333678124) (lf 7084360458003596869660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974708232082422267924) (lf 126450951569466) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 1130522265537675312) (lf 2056371) (lf 2056371))) (node (node (lf 84628054144109948558278664) (lf 12214255627) (lf 8781541996272953114686) (lf 84628054144109948558278664)) (node (lf 3691421721) (lf 98967589650476) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 8855401042256591503444) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244303) (lf 8191020976244990836744) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3490133) (lf 7010456379322219577356) (lf 1597603)) (node (lf 1315075282931302404) (lf 1117015861950873696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14295801989) (lf 9150449850652492824628) (lf 14295801989) (lf 14295801989)) (node (lf 61029808365639) (lf 1130525561388253192) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 819738704125280280) (lf 7305793440084505690132) (lf 253969)) (node (lf 26941055131685) (lf 7527136356769936703512) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 8265105215404137693238) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 137999715434528) (lf 1941677) (lf 1941677))) (node (node (lf 99516339658901) (lf 11543085067) (lf 999903577189629984) (lf 99516339658901)) (node (lf 16174817457) (lf 100066027552796) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 1130517868833275972) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738740763) (lf 1105978) (lf 8560262135479863541828) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 11543199788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 136353669906516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 7305604282303086018568) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 8560027917512914272268) (lf 11074117765)) (node (lf 56628540137507) (lf 868363) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973352519) (lf 9150548929844295155764) (lf 5973352519) (lf 5973352519)) (node (lf 127008828350631) (lf 1130514566540247052) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731789) (lf 1008889888743620632) (lf 747680004065984534) (lf 2214731789)) (node (lf 1062946280693907620) (lf 9150539907251877609496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 1035927976967716918) (lf 7449731147) (lf 7449731147)) (node (lf 16040902830) (lf 1130507971080994852) (lf 16040902830) (lf 16040902830))) (node (node (lf 47832447000599) (lf 98965375369268) (lf 8560145025396877279270) (lf 47832447000599)) (node (lf 3557187621) (lf 105563585773596) (lf 3557187621) (lf 3557187621)) (node (lf 135804653068487) (lf 12885639232) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007675) (lf 1130525566220091472) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477269) (lf 12885426187) (lf 8560289163674697580624) (lf 33537319477269)) (node (lf 35738356244527) (lf 112161729380396) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 15435874394) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 7231979435594699227144) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778629) (lf 3457393) (lf 8560262104693537964044) (lf 10268778629)) (node (lf 15637733541) (lf 9150287705672744402968) (lf 15637733541) (lf 15637733541)) (node (lf 12101532535098593296452) (lf 9150666023434607001652) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175145191) (lf 1130514567077117972) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 864776894657298439) (lf 8781505945485701529622) (lf 1204243)) (node (lf 11879702695) (lf 9150666008041444212760) (lf 11879702695) (lf 11879702695)) (node (lf 123159329734800) (lf 954875276826345530) (lf 123159329734800) (lf 123159329734800)) (node (lf 1085498367919587536) (lf 1130534359494672422) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13745439023113) (lf 918834388602028086) (lf 8191291210914331230250) (lf 13745439023113)) (node (lf 34638307581975) (lf 126454307012636) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 8855401037858544992332) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 7674476113383164837896) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 963886874261880843) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 1035922479409578028) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401054597152) (lf 1117024657037197418) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178809) (lf 8191246156226359771144) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7674512144379207122956) (lf 1204357)) (node (lf 6644097059) (lf 14362001419) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 100067638165556) (lf 15235342531) (lf 15235342531)) (node (lf 15906709701) (lf 74775045341192) (lf 15906709701) (lf 15906709701))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 747678904554356756) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 98966247473176) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 8265060179407863906358) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288167125515646877738) (lf 1130494776270176282) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 46731190509573) (lf 864785695783780396) (lf 8781505947684724785178) (lf 46731190509573)) (node (lf 11879702701) (lf 8486313007608072929308) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 868410) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126035161941164210) (lf 1130511271360757822) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 119307280490633) (lf 112159514787898) (lf 8560226103384309628990) (lf 119307280490633)) (node (lf 8120623129) (lf 7822239236948668891180) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930389) (lf 8486511196778003169364) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 6124994647185017716744) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 7969687071156861091852) (lf 1409359877)) (node (lf 12148056227) (lf 15033524320) (lf 12148056227) (lf 12148056227)) (node (lf 6912860231) (lf 8855355988668131672116) (lf 6912860231) (lf 6912860231)) (node (lf 61029808136231) (lf 1130485979237498892) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 864774700399067160) (lf 7674737328758622568468) (lf 385055)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 117659958689846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929871) (lf 138001460477984) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117110136316053) (lf 819754097556504628) (lf 1044953867785797664) (lf 117110136316053)) (node (lf 1466419) (lf 85767947239452) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9150539929242110165056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 1130534361507938372) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897477251082) (lf 963875882702389312) (lf 8191291226307494019142) (lf 85232590957989897477251082)) (node (lf 4362575931) (lf 8265006130714777223212) (lf 4362575931) (lf 4362575931)) (node (lf 12765696388194831515674) (lf 8855446079352376918102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178785) (lf 891787497707929608) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 7969759128750899150860) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 16107233392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973270537) (lf 1080962874132348980) (lf 5973270537) (lf 5973270537)) (node (lf 135805189808295) (lf 1130531059214909452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473609) (lf 1080947482513244184) (lf 936831191234117654) (lf 3288473609)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1116992771199942710) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 1130531060825522212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279848181766) (lf 1080962875676033076) (lf 8781559997477323096102) (lf 84023517546408279848181766)) (node (lf 3557072917) (lf 112160655638556) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 123158187999296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711434936395595836) (lf 1130534362313244752) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10478020867438799912972) (lf 963882476215304203) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11732417495893935570974) (lf 9150539918246993887276) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15034212566) (lf 16107044954) (lf 15034212566) (lf 15034212566)) (node (lf 3260715) (lf 7969849198544423469064) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106507) (lf 3424627) (lf 7305586274501646270484) (lf 106507)) (node (lf 11879620745) (lf 7822194189957278826520) (lf 11879620745) (lf 11879620745)) (node (lf 50033081294923) (lf 918834384642457654) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145191) (lf 1130534358286712852) (lf 16175145191) (lf 16175145191))) (node (node (lf 3422773267) (lf 954848891969896476) (lf 7674737329858134196246) (lf 3422773267)) (node (lf 12819226795) (lf 6715389547731715719196) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 112157300195386) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 1130512369530224682) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 48930482233367) (lf 963870384875814966) (lf 8191210149419573297200) (lf 48930482233367)) (node (lf 100617327796375) (lf 131951865233436) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 9150593979034708475980) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 5682263782215928414216) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1008922874092453972) (lf 6375596055) (lf 6375596055)) (node (lf 4362477601) (lf 1080958476085968940) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095064) (lf 137998105485324) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 7969930263337716285448) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 5534689831825006821388) (lf 155653)) (node (lf 53330676293657) (lf 1117009265149542484) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581232) (lf 136350985551916) (lf 1581232) (lf 1581232)) (node (lf 7181492323) (lf 138001460928574) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3424633) (lf 8559964871516177481748) (lf 1269899)) (node (lf 127555161342116) (lf 94568200896536) (lf 127555161342116) (lf 127555161342116)) (node (lf 58829979607107) (lf 7527136373262611120182) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081641) (lf 1130496975025029142) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403111059) (lf 85771235967004) (lf 8191291199919214952470) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 8486276978811053899804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 14227767354) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 1130531061228175402) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 1035927979182309430) (lf 8781623053369664536624) (lf 2214797333)) (node (lf 855784546461073558) (lf 7527082324569524437036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426865689) (lf 1117004865827848268) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 6493920521460625080328) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3457357) (lf 7231799293808627335180) (lf 1335431)) (node (lf 11476983971) (lf 131950724382810) (lf 11476983971) (lf 11476983971)) (node (lf 5704884293) (lf 7822284277342989189172) (lf 5704884293) (lf 5704884293)) (node (lf 127558517031076) (lf 1130500272620437512) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 112711552966797) (lf 702645113813434392) (lf 909808493555613716) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 819738702179123224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124496039062568972) (lf 7896161326730020814902) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194637) (lf 1130512368456482842) (lf 7584194637) (lf 7584194637))) (node (node (lf 86321931657363) (lf 1008900883859898412) (lf 8191327230915257237530) (lf 86321931657363)) (node (lf 12953460909) (lf 7084369465202851627036) (lf 12953460909) (lf 12953460909)) (node (lf 990910679573217476) (lf 8265060184905422045248) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 1130522266477199422) (lf 8121147495) (lf 8121147495))) (node (node (lf 118757524684936) (lf 9328869434) (lf 8781695118660283990078) (lf 118757524684936)) (node (lf 1405158271735988248) (lf 100067101294636) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1008925627905638552) (lf 8855473099850629562452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277079) (lf 7674521149379438624776) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 891789696731185164) (lf 4630618117)) (node (lf 1482917) (lf 15436144742) (lf 1482917) (lf 1482917)) (node (lf 126457193447558) (lf 8486457135990288580660) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805726957799) (lf 1130493675819008012) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187975) (lf 954846689523597323) (lf 7969903248337021779988) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 105563317338136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1116992771199811638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503516619794991923246) (lf 138003205521440) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6641530511650192507012) (lf 918833289358835764) (lf 7969786163542802956324) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 7822284264148849655836) (lf 12282405043) (lf 12282405043)) (node (lf 135804653084887) (lf 8855401031261475225664) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712122600) (lf 1130531063107223622) (lf 16712122600) (lf 16712122600))) (node (node (lf 85772310036618) (lf 1035933476740448320) (lf 8781695123058330501190) (lf 85772310036618)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 14362165334) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 7010510420318724866056) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122439) (lf 3260783) (lf 7674701295563557027852) (lf 1122439)) (node (lf 15503581351) (lf 6346382606463792283672) (lf 15503581351) (lf 15503581351)) (node (lf 7047159877) (lf 9150593965840568942644) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266164902) (lf 1130493676355878932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940489) (lf 774704900767711243) (lf 7969741119849947774998) (lf 9731940489)) (node (lf 3154468903) (lf 8855446045267516456984) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 918839882200645690) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 1130511269750145062) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145171) (lf 12080021515) (lf 8560081977201117233194) (lf 118209782145171)) (node (lf 99517749035156) (lf 1035913683048022044) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777753) (lf 12885770304) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 1130534363252768862) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408716) (lf 112159515033676) (lf 120956816408716) (lf 120956816408716)) (node (lf 105565935550638) (lf 1035922479141044268) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018385) (lf 131956428636256) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260721) (lf 7453367386077380771848) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 6124985642184786214924) (lf 548875)) (node (lf 87046201075363972919787536) (lf 1008923973604081750) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 7896026217641687826484) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 1130480481410842632) (lf 1859779) (lf 1859779))) (node (node (lf 24740152582149) (lf 3187075) (lf 7010456383720266088468) (lf 24740152582149)) (node (lf 127555161325704) (lf 7527082313574408159256) (lf 127555161325704) (lf 127555161325704)) (node (lf 99740291233317385788735498) (lf 8265006136212335362102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 1130514567211335702) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14161240211) (lf 10470088732) (lf 792718200034033690) (lf 14161240211)) (node (lf 62125695672337) (lf 94568469331996) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 131948912263226) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 1130512369932877872) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233353) (lf 1116992772206690358) (lf 7969885257028256448574) (lf 48930482233353)) (node (lf 1107989974220062870) (lf 810742498040643628) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 136353133035596) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 7453151213295266594824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3391829) (lf 693631310576697356) (lf 1597579)) (node (lf 15235113123) (lf 1138778) (lf 15235113123) (lf 15235113123)) (node (lf 14295867589) (lf 8486367063997741006900) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 1130514566271811592) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 774702708119928856) (lf 7305676346494193844244) (lf 7527046286980976582794)) (node (lf 94569476931722) (lf 864774695634288664) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793849541) (lf 8855392018564662329398) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 1130525562596212762) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525670547) (lf 1080958477897957420) (lf 999895880608120864) (lf 117108525670547)) (node (lf 132504104607917) (lf 8486322014807327686684) (lf 132504104607917) (lf 132504104607917)) (node (lf 990910679573102740) (lf 9150503900445091135552) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 1130534361105285182) (lf 7986798647) (lf 7986798647))) (node (node (lf 50029859676187) (lf 131950455947322) (lf 7969903274725300846660) (lf 50029859676187)) (node (lf 34638576115739) (lf 94564040261676) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554264) (lf 14227947604) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195163) (lf 6051225685288554807304) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 7010501415318493364236) (lf 11074084997)) (node (lf 11611185285) (lf 131948912394251) (lf 11611185285) (lf 11611185285)) (node (lf 5973270597) (lf 8265105214304626065460) (lf 5973270597) (lf 5973270597)) (node (lf 128108608413863) (lf 1130507969470382092) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95667176423558) (lf 83572212580376) (lf 8560262109091584475156) (lf 95667176423558)) (node (lf 97318390243469) (lf 9150503878454858579992) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 8855446061760190873654) (lf 7449747535) (lf 7449747535)) (node (lf 131957436235950) (lf 1130494776941264932) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230220957683957892) (lf 963869285364187188) (lf 7453250308979743342630) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 864776897476165660) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 105560230543424) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 1130525565817438282) (lf 2056315) (lf 2056315))) (node (node (lf 18143888236557) (lf 1116998269764829248) (lf 8560262138778398425162) (lf 18143888236557)) (node (lf 4094009373) (lf 918828889097732140) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001999) (lf 15033172058) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 7010528434717234380808) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3375473) (lf 7969930265536739541004) (lf 1122313)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352457) (lf 126455917625396) (lf 5973352457) (lf 5973352457)) (node (lf 7584161895) (lf 1130507970007253012) (lf 7584161895) (lf 7584161895))) (node (node (lf 14026940553) (lf 819740903148535836) (lf 7305766419586253045782) (lf 14026940553)) (node (lf 7449468967) (lf 9150620972045170425880) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 105560230330426) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 1130522264866586662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870385950048390) (lf 864791193073483830) (lf 8781505956480817807402) (lf 963870385950048390)) (node (lf 4228309015) (lf 9150593952646429409308) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 8855392030659290234956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3252619) (lf 7010393326728413020168) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 13690830859) (lf 2214846487) (lf 2214846487)) (node (lf 12819284142) (lf 8855446056262632734764) (lf 12819284142) (lf 12819284142)) (node (lf 1585320401457315920) (lf 9150666050922397696102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 7453376393276635529224) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1117010364392734806) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 819754095341912116) (lf 15235326147) (lf 15235326147)) (node (lf 15638225093) (lf 675614719150833672) (lf 15638225093) (lf 15638225093))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 7969687075554907602964) (lf 80999653353768227677749252)) (node (lf 58827026571307) (lf 8486313005409049673752) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624688778) (lf 9150449851752004452406) (lf 13624688778) (lf 13624688778)) (node (lf 109412288176133265261609034) (lf 1130534358420930582) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 29139004497941) (lf 819749699509993516) (lf 936833390257373210) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 7527082315773431414812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308434414017740820) (lf 1080990361923141690) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 12214951990) (lf 8560199081786545356862) (lf 84122774184073)) (node (lf 8120623157) (lf 819749694074175532) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930391) (lf 9150548947436481200212) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260687) (lf 8559955857719852957704) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7305604284502109274124) (lf 7158066364012550996100)) (node (lf 1315079681447600132) (lf 1117015862219309152) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 954875284410613892) (lf 105565196386356) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365607) (lf 1130531058946473992) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647185) (lf 819738704393715736) (lf 7453367392674450538516) (lf 647185)) (node (lf 33538393350187) (lf 7822284261949826400280) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323589) (lf 8486466144289054965814) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 137999849668640) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525703317) (lf 11543863340) (lf 1071961172301299744) (lf 117108525703317)) (node (lf 16174686353) (lf 864776894657544220) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 8486457142587358347328) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130743) (lf 1130522266879852612) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738707987) (lf 1138746) (lf 8560199086184591867974) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 7527136367765052981292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 1080981565830021206) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440925) (lf 8191047997842755108872) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 7010528436916257636364) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1138794) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047094343) (lf 117659824472116) (lf 7047094343) (lf 7047094343)) (node (lf 135805726941383) (lf 936825696159399948) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473613) (lf 1035911486239457304) (lf 855766396733489174) (lf 3288473613)) (node (lf 1062946280693907596) (lf 116558433779736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 8855473083357955145782) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 1130512369127571492) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 1008905281906409524) (lf 8781505954281794551846) (lf 84022336846697872777953286)) (node (lf 3557187605) (lf 8486421093999130017820) (lf 3557187605) (lf 3557187605)) (node (lf 122609976533143) (lf 1008911876761583680) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007677) (lf 1044949470611832912) (lf 1007677) (lf 1007677))) (node (node (lf 33537319477261) (lf 12886040640) (lf 8781650092559614853200) (lf 33537319477261)) (node (lf 35738356244511) (lf 7896161321232462676012) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393488019486) (lf 131948912394330) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162411) (lf 7305766411889671651336) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268844169) (lf 3482023) (lf 5682272796012252938260) (lf 10268844169)) (node (lf 11879637129) (lf 85772107743256) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530699875680264) (lf 131953475846196) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 16712016103) (lf 936830094608564244) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 864776899690758172) (lf 7305793441184017317910) (lf 1543675923)) (node (lf 12819243183) (lf 131951596797976) (lf 12819243183) (lf 12819243183)) (node (lf 131955422757008) (lf 963882476215304250) (lf 131955422757008) (lf 131955422757008)) (node (lf 1085498367919587504) (lf 1130500274902138922) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910037) (lf 918834388870463542) (lf 8191327239711350259754) (lf 1677910037)) (node (lf 65425170161703) (lf 1116978477548781596) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 1008918473160212556) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 7969624018563054534664) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 963886877818667092) (lf 4228112411) (lf 4228112411)) (node (lf 4362592289) (lf 8855473077860397006892) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212113) (lf 16107044970) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227961) (lf 8560181037701221892104) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 7969660049559096819724) (lf 1335429)) (node (lf 11208532131) (lf 123154631229530) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 864790088797077556) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 137997836353544) (lf 15637979301) (lf 15637979301))) (node (node (lf 112710479126669) (lf 3539325) (lf 765693303332274196) (lf 112710479126669)) (node (lf 58827831861283) (lf 7084369463003828371480) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1130496975293464602) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 954857688062918700) (lf 8191246166121964421146) (lf 46732801187861)) (node (lf 132503030849709) (lf 8855247889082935050268) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 16107044922) (lf 121510599237829) (lf 121510599237829)) (node (lf 991349) (lf 1130512370872401982) (lf 991349) (lf 991349))) (node (node (lf 84122707067016) (lf 116557292929082) (lf 8781587032269226901566) (lf 84122707067016)) (node (lf 4362510361) (lf 7896026213243641315372) (lf 4362510361) (lf 4362510361)) (node (lf 123709622493337) (lf 1008922871877861460) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227925) (lf 7010438362724686807048) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 747674506507845644) (lf 2483101701)) (node (lf 12148121765) (lf 126450951569415) (lf 12148121765) (lf 12148121765)) (node (lf 6912925767) (lf 9150503893848021368884) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563847118798918) (lf 1130488178260787212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647199) (lf 864774700667502616) (lf 7969885233938512265236) (lf 647199)) (node (lf 26941055082509) (lf 8486367048604578218008) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1008906378532306998) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076833871) (lf 138001863180320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516339626117) (lf 98965375107124) (lf 7010528450110397169700) (lf 99516339626117)) (node (lf 3691421747) (lf 85769020981276) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 116561118134336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 1130514570432561222) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 105562445135936) (lf 8560226107782356140102) (lf 85232590957989897410068490)) (node (lf 4094124085) (lf 8486367059599694495788) (lf 4094124085) (lf 4094124085)) (node (lf 15101305045) (lf 9150593984532266614870) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 936823494652723208) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3391851) (lf 8560054939110678544396) (lf 73735)) (node (lf 11745419427) (lf 16107266160) (lf 11745419427) (lf 11745419427)) (node (lf 7047012361) (lf 1116991671688183860) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266394310) (lf 1130534357749841932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957257) (lf 1116976279532273688) (lf 972859988789952534) (lf 5435957257)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 12214681654) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 1130534359360454692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279781031942) (lf 1080962875944468532) (lf 8191291208715307974694) (lf 84023517546408279781031942)) (node (lf 93091568025196665124454420) (lf 9150539909450900865052) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 9150620994035402981440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056429) (lf 1044953869060997208) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 112159514902604) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 116559775957036) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1835231) (lf 16643981402) (lf 1835231) (lf 1835231)) (node (lf 3457325) (lf 8191210127429340741640) (lf 3457325) (lf 3457325)))) (node (node (node (lf 221195) (lf 3473779) (lf 7453160227091591118868) (lf 221195)) (node (lf 15637815461) (lf 7895981166252251250712) (lf 15637815461) (lf 15637815461)) (node (lf 58829174317131) (lf 100061598400566) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016103) (lf 1130488178931875862) (lf 16712016103) (lf 16712016103))) (node (node (lf 10134659219) (lf 963856091224653852) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 16040452267) (lf 774704901707366428) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1117004865827602490) (lf 6107603027) (lf 6107603027)) (node (lf 1007735) (lf 1130514568553513002) (lf 1007735) (lf 1007735))) (node (node (lf 1677910025) (lf 100064886997046) (lf 7969930285327948841008) (lf 1677910025)) (node (lf 105015642742935) (lf 136349911810076) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 1035940071595622476) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 666607513789169672) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 116557561544788) (lf 6375858207) (lf 6375858207)) (node (lf 12953567408) (lf 1116987273641803820) (lf 12953567408) (lf 12953567408)) (node (lf 123709958095056) (lf 137998776573974) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391803) (lf 8191291192222633558024) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 5682263784414951669772) (lf 286725)) (node (lf 87045020344130017658339344) (lf 14228185172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 138001997799494) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 3449251) (lf 693635708623208468) (lf 1400971)) (node (lf 1044931881714614408) (lf 6715425574329711493144) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084363) (lf 1130500273559961622) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 12013723795) (lf 1080949681536499740) (lf 8560226081394077073430) (lf 12013723795)) (node (lf 1450033) (lf 774704904928591900) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 14362001466) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1130534359763107882) (lf 2056439) (lf 2056439))) (node (node (lf 1677893641) (lf 100064887128118) (lf 7305793463174249873470) (lf 1677893641)) (node (lf 1107989974220161190) (lf 7896017206044386557996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 13691076684) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 7010429355525432049672) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3490125) (lf 7453160222693544607756) (lf 1597575)) (node (lf 12013854883) (lf 136348770959450) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 7896071253637961613364) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757540286628) (lf 1130507969201946632) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 6346382602072256233604) (lf 702645106632753163) (lf 936830091722489876) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 8855256894083166552088) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531337228) (lf 8265096208204882935862) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194605) (lf 1130514567479771162) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516071190675) (lf 1035922481624170540) (lf 8560262112390119358490) (lf 99516071190675)) (node (lf 11879686289) (lf 7527091322972686172188) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217428) (lf 8486421113790339317824) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147479) (lf 1130525565012131902) (lf 8121147479) (lf 8121147479))) (node (node (lf 118757524668552) (lf 123154631229498) (lf 7674737355146901635140) (lf 118757524668552)) (node (lf 1405189058732671000) (lf 864785690750566444) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 9150593986187843240088) (lf 9150621005030519259220) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3293463) (lf 7969669054559328321544) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 909804095509102604) (lf 2483200005)) (node (lf 1351813) (lf 15435874315) (lf 1351813) (lf 1351813)) (node (lf 126458200121478) (lf 8855392017465150701620) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407277777095) (lf 1130494775330652172) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 963853892201398296) (lf 8560199058696801173524) (lf 1433745)) (node (lf 97318390292645) (lf 7896125281440327368728) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 12214550582) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058031) (lf 138003608223776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822122132367603810436) (lf 954862086109429812) (lf 8560081973902582349860) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 864776896402423836) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 9150548936441364922432) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712122584) (lf 1130534361642156102) (lf 16712122584) (lf 16712122584))) (node (node (lf 10403070090) (lf 105560230330375) (lf 7969930299621600002122) (lf 10403070090)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 9150666042126304673878) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 7305658325498614562824) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7969876222341210996748) (lf 1237127)) (node (lf 15503646887) (lf 6641530511643681980440) (lf 15503646887) (lf 15503646887)) (node (lf 5973254153) (lf 123157382692916) (lf 5973254153) (lf 5973254153)) (node (lf 9076870067985174806694) (lf 1130494775867523092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 774704907143184412) (lf 8560036930209727168534) (lf 11879456909)) (node (lf 4228243499) (lf 9150593950447406153752) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 954868679756480570) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312604388730732592) (lf 1130512369261789222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 819738705199775878) (lf 12080734260) (lf 7453340383171314171946) (lf 819738705199775878)) (node (lf 12148048020) (lf 85769021243420) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348821) (lf 9150666030031676768320) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 1080976069815566412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12886466742) (lf 94565114265644) (lf 12886466742) (lf 12886466742)) (node (lf 53332690018337) (lf 136354475212896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 7674728314962298044424) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 6272559594774731063308) (lf 286739)) (node (lf 87046201075363972785569808) (lf 1035945568885194763) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13356277955) (lf 819754094268170292) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 666607519493423112) (lf 1859747) (lf 1859747))) (node (node (lf 24740957921293) (lf 3219847) (lf 7305604288900155785236) (lf 24740957921293)) (node (lf 1400875) (lf 7822230218754297856024) (lf 1400875) (lf 1400875)) (node (lf 112163810721930) (lf 8486367065097252634678) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076801067) (lf 1130517865746268182) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7748434236364146507923) (lf 10470121500) (lf 855768595756744730) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 6715425576528734748700) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308436063486623812) (lf 737338) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 1130514568956166192) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 1116992772475125814) (lf 8191246185913173721150) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 8855247897879028072492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 963886874530332756) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3424597) (lf 6125012663782550487052) (lf 1335443)) (node (lf 8338730055520019054755) (lf 123154631311456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 864790091615698996) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 1130517864806744072) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 810731504870522904) (lf 7453250299084138692628) (lf 7527046286980775231620)) (node (lf 95668988559498) (lf 1116976278525132824) (lf 95668988559498) (lf 95668988559498)) (node (lf 112713566560397) (lf 9150539923744552026166) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 1130531060154433562) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283283) (lf 1116987274916986924) (lf 936853181466918944) (lf 117110136283283)) (node (lf 132503030833297) (lf 8855256896282189807644) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 112163071557696) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1130512371275055172) (lf 7986667575) (lf 7986667575))) (node (node (lf 50029725442067) (lf 131950724382778) (lf 7969930296323065118788) (lf 50029725442067)) (node (lf 34638576050203) (lf 94565114003500) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 9150666041026793046100) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244315) (lf 6272586614173472079880) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 7674584201973245181964) (lf 13221568645)) (node (lf 12148056197) (lf 131950724382826) (lf 12148056197) (lf 12148056197)) (node (lf 7047012421) (lf 8486466143189543338036) (lf 7047012421) (lf 7047012421)) (node (lf 131407143526599) (lf 891789700288266252) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187857) (lf 1008889885857349639) (lf 8560289130689348747284) (lf 1187857)) (node (lf 130304007577741) (lf 112160387203096) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 9150593966940080570422) (lf 5302214727) (lf 5302214727)) (node (lf 16108085422) (lf 1130496975964553252) (lf 16108085422) (lf 16108085422))) (node (node (lf 7822230220957885309060) (lf 963869282075574283) (lf 7305766428382346068006) (lf 7822230220957885309060)) (node (lf 819754100241744018) (lf 8855301932278463594524) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976631495) (lf 1080969471202115648) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007723) (lf 1130531063375659082) (lf 1007723) (lf 1007723))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 8560262142076933308496) (lf 15944730714125)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 126450951569498) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260711) (lf 7305676339897124077576) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 8560226075896518934540) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 702645110793535512) (lf 11879637157) (lf 11879637157)) (node (lf 7047094281) (lf 1116991671688314932) (lf 7047094281) (lf 7047094281)) (node (lf 8121032807) (lf 891794098334777364) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 819740903416971292) (lf 7969849206241004863510) (lf 14027202705)) (node (lf 7449600047) (lf 126454038577176) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1116998268757737530) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 1130525563401519142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 864791188308672523) (lf 8560181056392919564330) (lf 1253401)) (node (lf 3691307031) (lf 1035913683316555804) (lf 3691307031) (lf 3691307031)) (node (lf 6510288983) (lf 9150539935839179931724) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 7231754255613330292744) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 13691347020) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 131956831289446) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7674737322161552801800) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 7305577262904345001996) (lf 1106053)) (node (lf 2886000675) (lf 1117010364661170262) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8855256909476329340980) (lf 13624729795) (lf 13624729795)) (node (lf 15638225061) (lf 1130485978969063432) (lf 15638225061) (lf 15638225061))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 8191048004439824875540) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 8855247886883911794712) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 105565330604086) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261609002) (lf 137999044313114) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 46731190542357) (lf 94567328596012) (lf 972862187813208090) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 7822230220953321111580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308436063486509076) (lf 15435874362) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 1130531061630828592) (lf 1859763) (lf 1859763))) (node (node (lf 119307280507029) (lf 105557411708935) (lf 7969930293024530235454) (lf 119307280507029)) (node (lf 4362526745) (lf 7084369473998944649260) (lf 4362526745) (lf 4362526745)) (node (lf 123709622509721) (lf 117661971955796) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293455) (lf 5682272789415183171592) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3359063) (lf 7453178237092054122508) (lf 1089541)) (node (lf 11611185315) (lf 15033491552) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 65428391780423) (lf 1130534357481406472) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385035) (lf 83566776221707) (lf 7674728321559367811092) (lf 385035)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 138000118136864) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 819754097288069172) (lf 999907975236206624) (lf 99516071190661)) (node (lf 132504104607889) (lf 918820090991296540) (lf 132504104607889) (lf 132504104607889)) (node (lf 65427317907527) (lf 954868681233039424) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 1130525565414785092) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 918839886428602432) (lf 8781560015069509140550) (lf 85231410240267290920763402)) (node (lf 94905178124558541550600218) (lf 7822284272944942678060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002698) (lf 1117010363385856086) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490077) (lf 855758700152094728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 7305676342096147333132) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1117024658043895920) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399625) (lf 1008905279020679220) (lf 5436399625) (lf 5436399625)) (node (lf 135805726941351) (lf 1130517865075179532) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 1035911486507892760) (lf 882787994900365334) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8265105198911463276568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 126456051843126) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 1130514568150859812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517438318590189256710) (lf 1035926879670681652) (lf 7453376409769309945894) (lf 84023517438318590189256710)) (node (lf 4094074917) (lf 918820093004709916) (lf 4094074917) (lf 4094074917)) (node (lf 135804116066455) (lf 8855446067257749012544) (lf 135804116066455) (lf 135804116066455)) (node (lf 958573) (lf 1044949471014486096) (lf 958573) (lf 958573))) (node (node (lf 10478020867438799962132) (lf 954875280248963148) (lf 8781650096957661364312) (lf 10478020867438799962132)) (node (lf 34638576148527) (lf 8265096202707324796972) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 136347495776346) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 7453340364479616499720) (lf 3195179) (lf 3195179)))) (node (node (node (lf 684626317392527492) (lf 3506545) (lf 675621310113693716) (lf 684626317392527492)) (node (lf 15637815463) (lf 6641602569237720039448) (lf 15637815463) (lf 15637815463)) (node (lf 12101532535098593280008) (lf 136351522422836) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1908967) (lf 1130522263658627092) (lf 1908967) (lf 1908967))) (node (node (lf 1812111379) (lf 918820090991050763) (lf 7453367393773962166294) (lf 1812111379)) (node (lf 16040468655) (lf 136349643374616) (lf 16040468655) (lf 16040468655)) (node (lf 131956429430928) (lf 112156226453562) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919390896) (lf 1130507971483648042) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143619768329) (lf 954863185621057590) (lf 8560262121186212380714) (lf 18143619768329)) (node (lf 105015642841255) (lf 10469851164) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 1117004865827717196) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 8559919828922833928200) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 116557561413716) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 9150620983040286703660) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 16643981418) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277113) (lf 8781541966586139164680) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 8191020978444014092300) (lf 1597573)) (node (lf 11476967587) (lf 126453166162010) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1116991671687921716) (lf 15235375299) (lf 15235375299)) (node (lf 15906414757) (lf 1130493675550572552) (lf 15906414757) (lf 15906414757))) (node (node (lf 112711552868493) (lf 3383707) (lf 792714901499150356) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 7822239225953552613400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 8855355989767643299894) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 1130500273828397082) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801122309) (lf 963864887317676076) (lf 7969903251635556663322) (lf 46732801122309)) (node (lf 12953460911) (lf 9150395794262824747036) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 16643981370) (lf 121510599237781) (lf 121510599237781)) (node (lf 958549) (lf 1130514569895690302) (lf 958549) (lf 958549))) (node (node (lf 972861642219094152) (lf 116553870163979) (lf 8191327250706466537534) (lf 972861642219094152)) (node (lf 8120705077) (lf 819749697295401004) (lf 8120705077) (lf 8120705077)) (node (lf 136903762026649) (lf 8855446078252865290324) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162391) (lf 7231799291609604079624) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 765688905285763084) (lf 4630585349)) (node (lf 11611185285) (lf 126453166194790) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 112162266251316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 76973665943564) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647215) (lf 918817891967762443) (lf 8191246162823429537812) (lf 647215)) (node (lf 59926672416805) (lf 864774698452910104) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 1035927976699183158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 138001997414432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 864790093561856052) (lf 7969759141945038684196) (lf 117108525670533)) (node (lf 3959857203) (lf 1116978477548388380) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 8265105220901695832128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121032793) (lf 1130517868967493702) (lf 8121032793) (lf 8121032793))) (node (node (lf 85772310036618) (lf 1008911876090232839) (lf 8191327255104513048646) (lf 85772310036618)) (node (lf 4094124077) (lf 864785693569187884) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 123159664394326) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 972852292208558088) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3441003) (lf 7010555458514021908492) (lf 188423)) (node (lf 12282290339) (lf 16644104312) (lf 12282290339) (lf 12282290339)) (node (lf 5973352517) (lf 12080332852) (lf 5973352517) (lf 5973352517)) (node (lf 9076870068535266394278) (lf 1130485979774369812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 1116976279800709144) (lf 999881586956828694) (lf 3288604689)) (node (lf 3288719399) (lf 1080947480969560088) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 9150666024534118629430) (lf 6510223437) (lf 6510223437)) (node (lf 62129454063665) (lf 1130496976098770982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615582834835) (lf 1116991672695062580) (lf 8191327237512327004198) (lf 100615582834835)) (node (lf 99517816152213) (lf 116558702215196) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 126456722931776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056413) (lf 1130531064315183192) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230797) (lf 1008918476045942860) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893667069982) (lf 963864884297777196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15034212566) (lf 126458870415456) (lf 15034212566) (lf 15034212566)) (node (lf 3178801) (lf 8560145008904202862600) (lf 3178801) (lf 3178801)))) (node (node (node (lf 352267) (lf 3252619) (lf 7674521155976508391444) (lf 352267)) (node (lf 15637717129) (lf 774702704831594520) (lf 15637717129) (lf 15637717129)) (node (lf 50032947060803) (lf 1035927976698921014) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081641) (lf 137998775877654) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403094675) (lf 85767946993675) (lf 8191246163922941165590) (lf 10403094675)) (node (lf 12819226791) (lf 7084324429206577840156) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 13690830906) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1130517867088445482) (lf 974931) (lf 974931))) (node (node (lf 48929945346057) (lf 1008906381149601846) (lf 8781587024572645507120) (lf 48929945346057)) (node (lf 135802505322663) (lf 6715425585324827770924) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 8855473095452583051340) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 6051198663690790535176) (lf 3178761) (lf 3178761))) (node (node (lf 35736342732825) (lf 1080980467862077524) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953567408) (lf 11543593004) (lf 12953567408) (lf 12953567408)) (node (lf 123709958062288) (lf 137999045009434) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522875) (lf 8560226073697495678984) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 666609712812425228) (lf 155659)) (node (lf 87046200935750735069642768) (lf 14228217940) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 7527091336166825705524) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 138002266234954) (lf 6913024035) (lf 6913024035))) (node (node (lf 1663115) (lf 3473785) (lf 6125012668180596998164) (lf 1663115)) (node (lf 127554490237064) (lf 810731499703140376) (lf 127554490237064) (lf 127554490237064)) (node (lf 99740291179273090748661770) (lf 7896071254737473241142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084331) (lf 1130507970141470742) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 14161207443) (lf 1080949681804935196) (lf 747682203089240090) (lf 14161207443)) (node (lf 62125695688749) (lf 8855211860285916020764) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 123151745499194) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1130507971886301232) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1080963975187660854) (lf 7674728344649111994430) (lf 5972893717)) (node (lf 1107989974220161174) (lf 8264952087519248678956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 9150666036628746534988) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 7231790284410349322248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3178833) (lf 7674521151578461880332) (lf 1204363)) (node (lf 15235080355) (lf 1106010) (lf 15235080355) (lf 15235080355)) (node (lf 13758931139) (lf 864790090541957172) (lf 13758931139) (lf 13758931139)) (node (lf 129757942939812) (lf 1130511267736879112) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 7526974222789667537028) (lf 702645114081869848) (lf 972858889278324756) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 9150404799263056248856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 8486457137089800208438) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1130517866014703642) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 94567328989228) (lf 909820588183601184) (lf 117108257235091)) (node (lf 16174686381) (lf 7822239228152575868956) (lf 16174686381) (lf 16174686381)) (node (lf 972894631594852500) (lf 918839884214009920) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 1130531062570352702) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 9060565050) (lf 7969885260326791331908) (lf 1269787)) (node (lf 34638710399003) (lf 954857684640153644) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117012018962530456) (lf 126458065109076) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326231) (lf 8559964864919107715080) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3277151) (lf 936825693675978764) (lf 9463472261)) (node (lf 99517413499013) (lf 15436177510) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 9150539922645040398388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407277777063) (lf 1130496974353940492) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 963853888912556043) (lf 7969930269934786052116) (lf 1433739)) (node (lf 97318390292621) (lf 8265060162915189489688) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8486511180285328752694) (lf 5436465223) (lf 5436465223)) (node (lf 16108085478) (lf 138004279394336) (lf 16108085478) (lf 16108085478))) (node (node (lf 7822230220957885309074) (lf 954862082686615563) (lf 7674701308757696561188) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 117660629778496) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708339416) (lf 1130517869235929162) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1286173) (lf 105562445267008) (lf 8560226109981379395658) (lf 1286173)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 131955757547606) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7453232278088559411208) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3309935) (lf 7674755338759085572108) (lf 1368199)) (node (lf 127005875298467) (lf 7084252369413516525592) (lf 127005875298467) (lf 127005875298467)) (node (lf 7046995977) (lf 8855473082258443518004) (lf 7046995977) (lf 7046995977)) (node (lf 1908841) (lf 1130496974890811412) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 810733703893778460) (lf 7010528442413815775254) (lf 14026940557)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 105559156588602) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 1130514568285077542) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 100059450884103) (lf 7674701312056231444522) (lf 963853893275631750)) (node (lf 1499191) (lf 1116978477548650524) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 131954281152576) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 5460866824533992112136) (lf 3219847) (lf 3219847))) (node (node (lf 120956816359564) (lf 1080976070084001868) (lf 120956816359564) (lf 120956816359564)) (node (lf 12886466734) (lf 11543461932) (lf 12886466734) (lf 12886466734)) (node (lf 53332689952801) (lf 1080990361923174502) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326257) (lf 7969876220142187741192) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 6493920523659648335884) (lf 548883)) (node (lf 1335331) (lf 1035945571368353878) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 8264961099116549947444) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 666607519896076296) (lf 15504007363) (lf 15504007363))) (node (node (lf 42333143932933) (lf 3375485) (lf 7453178241490100633620) (lf 42333143932933)) (node (lf 25841543503907) (lf 7896017195049270280216) (lf 25841543503907) (lf 25841543503907)) (node (lf 13691871370) (lf 864791191127326774) (lf 13691871370) (lf 13691871370)) (node (lf 61030076604459) (lf 1130522263792844822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 810742500255236140) (lf 891797393312579610) (lf 1220629)) (node (lf 11215908654132681342992) (lf 810733698726395932) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486623764) (lf 15033172026) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 1130517867491098672) (lf 2056403) (lf 2056403))) (node (node (lf 5972893705) (lf 12214919222) (lf 8560181067388035842110) (lf 5972893705)) (node (lf 4362526773) (lf 9150395803058917769260) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043093) (lf 8265105231896812109908) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211535) (lf 7969660047360073564168) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3473749) (lf 6272586616372495335436) (lf 1597587)) (node (lf 1351717) (lf 1080987065200279648) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 8855301945472603127860) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 1130522262853320712) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 810731505138958360) (lf 7969849205141493235732) (lf 139275)) (node (lf 1417261) (lf 10201022488) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 116560447045686) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 1130534358689366042) (lf 1941709) (lf 1941709))) (node (node (lf 86321931657349) (lf 11543830572) (lf 972881979022753824) (lf 86321931657349)) (node (lf 12953460881) (lf 9150404801462079504412) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 7896161332227578953792) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 1130514570298343492) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 136348770959418) (lf 8560226106682844512324) (lf 50031738724379)) (node (lf 32439015923739) (lf 1116987273641410604) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 131955623329876) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 7010456377123196321800) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7969732107153134878732) (lf 10000375941)) (node (lf 1368103) (lf 136348770959466) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 8855401024664405458996) (lf 4765294601) (lf 4765294601)) (node (lf 131407143526567) (lf 1130512367516958732) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1140957193) (lf 1008889885857349643) (lf 6272586621870053474326) (lf 1140957193)) (node (lf 792728653582860428) (lf 8265096191712208519192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 123157516910646) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235950) (lf 1130500274499485732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1237015) (lf 963869285632622644) (lf 7969849215037097885734) (lf 1237015)) (node (lf 1482805) (lf 9150449837458353291292) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1116998268757950528) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 1130534361910591562) (lf 1007707) (lf 1007707))) (node (node (lf 18143888187405) (lf 12886007872) (lf 8781623070961850581072) (lf 18143888187405)) (node (lf 35738356244535) (lf 9150503889449974857772) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 1080990361923141722) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7010555456314998652936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907717) (lf 3441009) (lf 8781587004781436207116) (lf 9731907717)) (node (lf 11208532105) (lf 8855139800492854706200) (lf 11208532105) (lf 11208532105)) (node (lf 7047159817) (lf 12080463924) (lf 7047159817) (lf 7047159817)) (node (lf 8121098345) (lf 1130512368053829652) (lf 8121098345) (lf 8121098345))) (node (node (lf 936845489248239752) (lf 85771235573788) (lf 8560145016600784257046) (lf 936845489248239752)) (node (lf 11879702699) (lf 1116976278525526040) (lf 11879702699) (lf 11879702699)) (node (lf 131956429430988) (lf 12885426234) (lf 131956429430988) (lf 131956429430988)) (node (lf 132506789224625) (lf 1130531060959739942) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143619768341) (lf 864791193341919286) (lf 7969903260431649685546) (lf 18143619768341)) (node (lf 34638307680295) (lf 8855473069064303984668) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 116561923440716) (lf 66526963769431) (lf 66526963769431)) (node (lf 3285391) (lf 7453115184498247565320) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 963886877550231636) (lf 6375612447) (lf 6375612447)) (node (lf 35738356260913) (lf 123156845821996) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457250336) (lf 136354877866086) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 7969885227341442498568) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 7453151215494289850380) (lf 1138821)) (node (lf 3422871587) (lf 14362402902) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 9150404814656219037748) (lf 14161600707) (lf 14161600707)) (node (lf 15235326117) (lf 1130488177992351752) (lf 15235326117) (lf 15235326117))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 8559982885914686996500) (lf 81000834017446539126980612)) (node (lf 32438747488291) (lf 9150395792063801491480) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535388921925) (lf 918834385582129206) (lf 44535388921925) (lf 44535388921925)) (node (lf 109412288176133265261412394) (lf 1130493676758532122) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46732801155093) (lf 864785690750451719) (lf 999883785980084250) (lf 46732801155093)) (node (lf 11216124835161333661712) (lf 8264952078723155656732) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307530389) (lf 131948912394298) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 1130534360165761072) (lf 1728691) (lf 1728691))) (node (node (lf 119307280507017) (lf 105562444922938) (lf 8191291221909447508030) (lf 119307280507017)) (node (lf 8120705079) (lf 7527091331768779194412) (lf 8120705079) (lf 8120705079)) (node (lf 136903762043033) (lf 1117009263874228308) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326223) (lf 675614713043927048) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3408215) (lf 7674539165976971395084) (lf 872488965)) (node (lf 1351843) (lf 15033171979) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 918833287144243252) (lf 5839118407) (lf 5839118407)) (node (lf 65428391780391) (lf 1130484879725854732) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 647179) (lf 83572212318232) (lf 7453376399873705295892) (lf 647179)) (node (lf 59926672416811) (lf 864774697379168280) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 9150548930943806783542) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 138000520839200) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235077) (lf 819754091852234763) (lf 972891874627551264) (lf 117108257235077)) (node (lf 8855301943827497320592) (lf 954848888547131420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 8855392024062220468288) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 1130531062973005892) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590831888008332066826) (lf 954868683447631936) (lf 7969930297422576746566) (lf 85232590831888008332066826)) (node (lf 94905178115550791936065562) (lf 7896071249239915102252) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002650) (lf 14362034262) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522845) (lf 882780298318970888) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 7453250294686092181516) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 1117024658312331376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7047159879) (lf 98963160776756) (lf 7047159879) (lf 7047159879)) (node (lf 131407143297191) (lf 1130525561656688652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731785) (lf 83572212711448) (lf 891795194289324054) (lf 2214731785)) (node (lf 1062946280693858444) (lf 8855401009271242670104) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 1080963973644107830) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 1130525563267301412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 98965375500340) (lf 8191246172719034187814) (lf 84023517546404981246148614)) (node (lf 4094074901) (lf 9150503880653881835548) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 9150593972437638709312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 892989) (lf 1130531063778312272) (lf 892989) (lf 892989))) (node (node (lf 10478020865789331144716) (lf 954875280517398604) (lf 8781695132953935151192) (lf 10478020865789331144716)) (node (lf 96111964126363120197550110) (lf 8855392013067104190508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15034212566) (lf 868442) (lf 15034212566) (lf 15034212566)) (node (lf 3244331) (lf 7674701293364533772296) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3359091) (lf 6272568606372032331796) (lf 1138699)) (node (lf 15637733513) (lf 7527046284777389129752) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 864791188308705334) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1130525562193559572) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 918820095219302428) (lf 7674728322658879438870) (lf 1812127763)) (node (lf 11745452199) (lf 6641602571436743295004) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1008918473160097850) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 1130511270018580522) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797335) (lf 954863185889493046) (lf 7969849220534656024624) (lf 2214797335)) (node (lf 105015642841239) (lf 9150666010240467468316) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 13690945612) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 4228112407) (lf 1008922873824018516) (lf 4228112407) (lf 4228112407)) (node (lf 4362575921) (lf 126455380754476) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961617) (lf 136355548954736) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309881) (lf 7674755336560062316552) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 8559955859918876213260) (lf 1138823)) (node (lf 12013838499) (lf 7114276871) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 12080070708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757943185604) (lf 1130494775062216712) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 95118293049477) (lf 100064886702087) (lf 855765297221861396) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 8264961083723387158552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531386436) (lf 9150503894947532996662) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742797) (lf 1130507970409906202) (lf 7315742797) (lf 7315742797))) (node (node (lf 83417800140907063963435012) (lf 963864884028997643) (lf 8191291202118238208026) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 98966515908636) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 7822338327135587500096) (lf 119311307415701) (lf 119311307415701)) (node (lf 958517) (lf 1130517868430622782) (lf 958517) (lf 958517))) (node (node (lf 118757524684948) (lf 117653516009483) (lf 8781623061066245931070) (lf 118757524684948)) (node (lf 8120606745) (lf 8855256905078282829868) (lf 8120606745) (lf 8120606745)) (node (lf 136904298930329) (lf 9150593983432754987092) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211543) (lf 7305586267904576503816) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 792710503452639244) (lf 1409392645)) (node (lf 1417381) (lf 1080990363735162982) (lf 1417381) (lf 1417381)) (node (lf 127008023044291) (lf 7896161325630509187124) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 76974068596748) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81605370723245044590002182) (lf 918817896196046872) (lf 8560181044298291658772) (lf 81605370723245044590002182)) (node (lf 33538393350157) (lf 8855301930079440338968) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132620) (lf 100062672404534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503521126143666798638) (lf 138002265882656) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136348821) (lf 864790088797028363) (lf 8560054952304818077732) (lf 117110136348821)) (node (lf 3959873587) (lf 10469457948) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 8486466149786613104704) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 1130522267014070342) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85772310036618) (lf 1008911876090232843) (lf 8560262136579375169606) (lf 85772310036618)) (node (lf 4094124061) (lf 8855301941074556616748) (lf 4094124061) (lf 4094124061)) (node (lf 15101304989) (lf 8855473100950141190230) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 1044909887320227848) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3457387) (lf 7969786150348663422988) (lf 319495)) (node (lf 15503515811) (lf 16643981323) (lf 15503515811) (lf 15503515811)) (node (lf 7047094341) (lf 8486511179185817124916) (lf 7047094341) (lf 7047094341)) (node (lf 8781695141208057757862) (lf 1130488178797658132) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436088337) (lf 10201653272) (lf 1044917583901622294) (lf 5436088337)) (node (lf 4228259887) (lf 1116976278525394968) (lf 4228259887) (lf 4228259887)) (node (lf 7583965261) (lf 131953610063926) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992464) (lf 1130500274633703462) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118207768879251) (lf 1116991672963498036) (lf 7010555475006696325162) (lf 118207768879251)) (node (lf 12148162724) (lf 8855401011470265925660) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061472918) (lf 1080969471202246720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941725) (lf 1130534362850115672) (lf 1941725) (lf 1941725))) (node (node (lf 86321998758028) (lf 1035940073541779532) (lf 86321998758028) (lf 86321998758028)) (node (lf 11732412989545260630046) (lf 8855401020266358947884) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1827030) (lf 15033253984) (lf 1827030) (lf 1827030)) (node (lf 3211569) (lf 8781505937789120135176) (lf 3211569) (lf 3211569)))) (node (node (node (lf 614411) (lf 3375481) (lf 7969669061156398088212) (lf 614411)) (node (lf 15637815433) (lf 774702705905336344) (lf 15637815433) (lf 15637815433)) (node (lf 58829979623499) (lf 100062672142390) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974505) (lf 1130493676490096662) (lf 1974505) (lf 1974505))) (node (node (lf 12013707411) (lf 85771235835932) (lf 7674755344256643710998) (lf 12013707411)) (node (lf 16040452263) (lf 7895981168451274506268) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1008922871206674490) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 1130522265135022122) (lf 1007699) (lf 1007699))) (node (node (lf 5972893719) (lf 1008906381418037302) (lf 8191327243009885143088) (lf 5972893719)) (node (lf 135802505322647) (lf 810742494819418156) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 126457528238156) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 6124985639985762959368) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 1080980468130512980) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581246) (lf 9150666019036560490540) (lf 1581246) (lf 1581246)) (node (lf 123709823844560) (lf 137999850315814) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162431) (lf 8560262102494514708488) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p39947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3694687c6a57707c40a952b9a532032a957d2af1d914ad60318074a55f4abc17e92b51de14ade1fc830ea56b4a8c3b782c91e0a085402f82cb1e2e037416d82af25360fe41b392b3861e486c12952b191161f1a957d2a30ede0b2c3bd52a9911a1eaa951c76f253e0bcc1f3876f06464a7e3ad82d305ae021417c821d05590ca63b780c507ce0ca420144ada44212b42548f451e7211247ac52819116202a93ac0bf0f562fd6446878e94fb1d8c53bc7b9040d1dbe7648a770ede071c94f929d08063abc1f380c517e929de93b8f05253629f41bd8ef105c6085402f83671d9249d494c807d02da060c0c681891cf23d7c71a80fb02ce15147b18be114ee4a8c05f92810f291dbe93b8f05253629f41bd8ef105c6085402f83671d9249d43b780c5019a0f9c1f692a88edf49dc782876f255a4a6c53e837b1de20b8c10a83671d9249d494c92a32556032c1798f16a55b1d74040808303c6240c14a88eea557017c1fc92a984a608143e3888b0f714a9e10280bf254b49ac3dc52a394fa3b2494c875d01a2035c72d8e350102011c93980a5254307840c9807494fb4a6c1b38ec924ea1c443828e9300ba05dc1c482fd07ce0fb42018a7d02a61e743b187b9253e081406b82731c694a7e0e3929d1d5e2fd40e580e51cb54a7604181c097eb2fd40e580811cb54a6e1f283eb05e6100a94cc7110e0a0194033838917a54a5e3b1877d00d94a5612992938f4621943e6529182a601b4947c79d251b222c3be528b8f7622343cc5289892a121293bc08524ed4a1e254848e94fb03c407b8a7ca50b021c24952838f4a0854940c25324ff1dcc3e7527d87ce49ee17e838890b7224c42d52798f9e02fc3b98794a4ef0be4154527583d207ac7578e9324cf020c9394775842a094a3b7c77507ca2ea493380c705b20bf417982f91de23c5c782805f00fa1dbc93a8eaf03d23b2293ac1c502063b240f58e92a4e7040c0e2476f87da1dbc7645271861e49be05f87dd24d7222c3c6476f81ba0c3c3ee87e30ec61dbc3c687bf017e2f847b185db0bc208240e38bf503823aba933c77507d5498e13d840297eb071c0e481cb1cf2396c02780a497c3134c2678bdd9e8a48847a74bd381920faa5d4c0c507d51dd63ba870514ff1a043a148718dc21dde3bb88708eeb29fc60187750e462f4a53bc0c501d21dee20183e68eeb1dd433f8c008eeb199c53b85630e7e220c3ba886f10fe1dec5fe869d0dbe137c2718bd117de2ea45e9c67517ed2ea626c885910aa2ff4497875d0eb61d2c301863b0d2610ec22a844908ee2f8471a8f39097e165402680e300e929fe3ad870d0c42187c5d48f650cda19bc3ad8bd31c6a09e453f86f317e52f4e7b2845b1e8a29fc8ff4ba98e1a1d6c310861f14fe2fd47b2875b0cd62ffc37991ff04f23d1422d8e3494ff1c3438282650cb929de9318a77180529f69348eae94ef499c53b8f5f0b1629f40ae92691d5e1d7438785730afe2f745d48bd3035e14940998afe94fb15cc53d4a779ebe05840b1926b1e8a29dc7a780870926103c2258f3894ef3d7c53b8a7c94f3136425c4a778b1629fc23f857f089629dc53c842b1e7149b6121835ea4d749a47578f5f2442154c7a78f630b6229f62c58a7ca4d3020c0e25267a4ca3d7c387870506f63a4c39e8f6524ce15747a2853117c1499e033875b0e1a192c221840d04e21892932c7110e0a0e22931c7050e89498618083e6a45b1614271866f2459497e2e08522a4bb163c3a2525b844a089c38c409b8b8a026a3bcc779111149661988402a4af01cc0d1525583fe17b2929c16107114946391866d0e7d493e0d781d48fd7224c3f5524d8262490a29cc729087614e2921c34306c117be3ac85ef24862242925c7330e89492610f8032a48f1cc42cb8744a48b17ac415924391262132920c13303c148fe27f8591247b170c0998524a47704e41b0523989f6143a43cc8790e0548de3d9882d910a20b23d4c7790f5119de33b92358e5e1d0a919c829106b227441a47ed910a1fb2190c3350642032a04dc09b03c514ee396857102a214ea918c70d23ed0a9617c82a4a45f0bdc153522d8e7e17ac915c883110a213a914c61f0ebe148a913c71d0ace13e42865225803200bc21952238aa615340865221810e1054249521fa43e3fe42298feea43f485c7fe84571fd94876189921b8f8e486644587dc8fff222c3ff521788d211447f9521580d2110c39a84408c9321943d1463f8886088631f86490e31087e10f82210e31484e0348440a4231bc437c920f85ea032a906c5bd097d482e397874689cb13142725209805e1044209814b06ba1c62422c88b1089481e2de84c28abf0bd4367448d810e12322acc55f0e121562902ce2b0b6238c2901c2430c4d48062ad85590e6a47fa8fdc087081e47ea8ffc069081a110a8fec06301d601d28fdc4a7091947e61af8239849a08e401951f78b8a1d828fac89d111d47ce17d82a8a3e31d3c34f847f0d2d47be3ac87db10e6225a8f6c6b323d716f43b051e98e2e1c241328388a3cf1d3c23f85b89b73195c8f041bf821606fa6ced1e71b3a15a46dc51e78ade15ec6c851e58a02140c01951e38d4a0c2437251e184460bdc13545b58e9e172427e85b4a3bf1a8c24f51dd8ae6161469e4cb18ae61614658473f8e361cfa8edc4df09c635e28ecc43b08e1) (ReplayFast.packedGroup 6 0x1adc6eb5305855e18e477c92211df613443ad800d002208440db848b090a3b340e386b7012237645158e470dea4b4e0738bd380a20292186c05f09a20b8405f878f0ece206c3c687630fba4af418980110d6e122a0d4d267065202bc17092c50352488497d830d046a3b747808e9b1df6135c03f92c300be4bec78081f517a602fc938879107da1dac1f287cb06ce095a961c0dd1d692f4e97d8f010b6207d403f805f24ce0abc5e980bf019a03640698e211c8e373e9508be297a70abc03f805f0f1e1e443b3876b0f56206c3e5825704aa0d9c006801117520fac0db8485018e071c24a80910156391a11ac08505f20aa41568bd3046a0a0c361c75b04fa4c14168430d83524bec9338329015e0b8496286c314761a3c62b8e99061a3bb262bc07d00be08543b9829f0f92287e44687d4861b0ca496280af03521b0c51d868f09a20a3403e82e10eb61c3438281f50b62287c6e68be50cba19ec33c82d1047637546e98c57061a0e74938430d94420194066830d1a960e4c06583e1197d28ee03e92fb2442499c7528ee71e9607d410a84d71b9e4af2361c07d25f6488493382e1055e0ac415a8a3b0db60c2418586c31d4a3b9c7a581f500be1dcc26b927890c34b4c3e546c389a21a3c96186c300be4c9450f46c389a21a3c96186c30ed61f2c3b98e990b62100c6a546c390c21b0a961c07d1cae3b5c7768f510102014402f80e701521dcc24a84b50f923cd43b38409258528ee97d926705c24c84268868f0d7a21843b587cb14763bb4524c05f0ee528ee3ad8a490de619e451d93271b9929265248dd3264f1dcc992c5b11d314c8603e922105c23b9c02f87730f961dac3c8922124ce3a9417092fb1e96135c0fa80bf1b9f037475f41a9a58a1c34382866503524c846e753238cfe1bca990cd15052a37a26e7c75b03520a3468992c50e0a1c343328bf683534b1493287050e1a19949338329015e0b840d48bd31df2388426a80d91b9e391c01b8455089e3bf477b91fb1df6391c74d92c90eba078c75a81cb263e2db423f8b62a63f07a40e580bf012a4c563c6888b0f0d373e6e781a9258a2f4c7108ef9010211542278efd1dee039c25a80530151373e0d492c517a61d6c689c23f05a12f4e04282f905524c5494f41a9a60a4b1493287050e1a19949338329015e0b843ad92c91dba3a6c77c84d517a603ac95081a91a261bcc13e82d11d9a084412a87c70ec61f745f18e4701a60aec1894be38102011c05241a985c21d6c36c8f0304fa0b44766821104aa1f2c3b587911a2a2dc40d481af017e0c2c5f14d139b9e344c0d78b6ea54301943ae92a125f31d74023804903c92f4e1948ef909aa499c96492c524ca1c14386866500ca02bc170875b0dea3bf407086db1b9e344c5e984510892031477f8ef7032e4be298ec4d109aa3cea98dc06501954c663b593178f2202fa98ac08105f20aa41648280a61321f44064bd3a4ce0f9c1f583ed06ce0c543ee87630f1a1f1c05f825717a54c1e3e78849101d499602f80611dc92f4e0d88e988ee7085412a40afa58a0ca476f8bd324ca02bc06692ff260a3bcc98387731e1e4bde06f8eb68ee7011c10a92671d3a020417592f70f921f3c3b387732612203c7899313a5ea017c9438f0d0bbe4bec29693119e164c3e31c930d881610f297bc2eb25ee4c2e1b3929aa613020497a87d510364a1c786868f0b620a7c24482af092a02a2943c081250d4c1e711930381ae3ada97fd2c524e54bf60b68074a4e71c44382838908060f92932cbd301024b1476f832926064c14779877b019249cc93292fea4e7085497a82eb00be499c74e927304aa18a431c8f0b24424bf478680bf0d1e1e3c3b3881b25f63c4c2d8848b080a110a939d2f505d6017c3e5876b0f2249cc05f530585f21dea981c07b00fa3a74779926905f24c0601682aca5ff3a1497a82eb00be02fc3c8876b0f960db497bc05f04a61dd41078ef305f20ab2932c08124e52f4e19492f5258a3b7c175805f253e392493b80791de6499497b8bd3017e0fac06392739d6e07a40f58e9d24e63a1297ed2671d3a07d478992fb8aa6177a5e9cbd3042a01e4175805f0f1a1e3c3c887630ece1dac3be87d50f961dd412a862d0c723c5478592211e1a1a3c14f82b91d9e09f4711836d006e01b4742816d031e05a42a48f10a5ef4bdc72452f9809a01d2932d2c506523b7c94f92771de60854175805f06ce094c3e5876b0f22392403c92f524ca02fc97bc0d11d6d4bd626884d525e73c349108f0aa4cb49949338e9d03d23ada978c17b24d54bbe9108f40a5db1e840a952eb9d46488475252e981ee4b42973c05d01b205ec05f878d0f221d8c3b5877d0f424b96036800302a54b8e049830f25c31e2496fc88d0fbd4b7604380caa5b74b5405f52d1a5a202fa96cc87d0f414b5e06e83f924e14b563d092d390fa1e42968c7930c92054a967c7730fc94b369658eab03f239ea965c1f103ea3a42964c07b00fa3a6a963c0e101b238b2962c2fd0ef51fc602e835902e60e8c0a992c10fe14b0e40d8486a583222c3ce526b80da02fc935877c8f5f21943d752b384460ab23b7c36707da4aca194c76f06523c5c957c2f325470c8c1f34329a55e4a8c04083290ede1d6c18282d105f24afe156802301954af616e805f017e49c43c883ed0ed60f943e5836704a5)) (q (ReplayFast.packedGroup 6 0x1c44382836d071e0e5c770826d04ea0d7c63647f58d9a197208fc11f1a310ed643e87cb0ee90d061f88cea823f1c44382811f26aa0d04933929b07120f9c3fa84028683047c6fe935506821fe444e888f077a1d2c1f38403066237cc3528758823f047c1da881d1d3d1fd6386875b090f09b49af411f876a121c3fa935b023d1fd61b3929b24ce0db474347999e3a1344795477f81061fd208fd26706ce4a6c743805d01060abc3828ee126ba3b44137821b04e209b471282ab0e863c1c9ab817b1dea036415a806d1c961dfc0ed888d1cd61e64079811f071e0e4c6b0535da4d21c44117835f06ce4a6c04182af0e0a00b407e82ab1cd63bd41ac82b1185a3c1c1cb827518db1d0c636535b86ce4d6694d83fe890f0d9c1da8e9f26aa0faa1dac2af079a4d641da83cf14a6358c2438e9b05520bbc1fe448794a60abc93384870feb0aac0169268890f0dac74143b5a6b20f341578a530fea499c74d8487041e0aaa1a0c3bd0e960ed41e69359076e0d0419f8487103b499c3fa4487855e1d6c74d808505560aa400d8031043a088c06282d905de0bec2498e971d323a747578ea50576017c129807f09a238ec3e780a91092125440e848708123a8425a8ea70dea1b6c6f95359a6b24d6c1e68cdb26ba3a5c1588e9d0e221c34382875b070a4d7e13a8620a6bb0f343888705070a09b474e83fd07e2358a9add359079e358c9ad83cd07fa09b41b48e98a6b71c44386875b06be31bc3108681072637d29acc3cd26b20f3c1ff8d62a6b3499c1e687f58e221c141c38cda876b0ef4388874b07660ed419f833d052231bc1b0835f26723a7c9aa93591c2e1fd41f35359a6aa09e43bd411f8106076c735811f038e07020edc08303b54d5e04180370072392c73581db81fa076c0e147f580b60fb42018e9501ae06241d187f70fea212443287850f9a01b43ba803b1d3209b474b535586020bcc021535382ea05c47305351911e1d629a7c301269b1b9c366534b9d361a3c7525205a40a385a9a4c0f7253d4d1e182934580864d0e180877aa6831c3438286d10d9a19e4330533f85b60b7476e533d89a6133c961533b81c62f8a99cc0fd24d14cde99b93391c6e072471d5339839e072c72f53379cc23a540e68e409cc7398c0b78e7e8c6318c473d81e91cf94c1605f8bf50fa90c36982830d1c8d4cd62fa855ca6673bec9108ef8a663021417c82a9055a0abc10792bca65f123c2548495006e0252996c2150c720962995c0bf10c21dd2992c87d0f954c2e0b88152a60b0aec15a8ecca5ff1ef43c0c87d0f0108d602f8234a5c305d410252c789a21354961cee724423b9294fc05d017e4b540ad526f8a5a14dc2ef8eeca3eb038405f4e05913a1fe26ffc62d0c723d0a5f3c36d19a112a60439221091e393c2548f3c8ed7037406c8e1a8d87084412a463183d607c474a43af8faa0c4696f83128087010c97f430d8562390a11ac03900d906a6388870507120faa021d2c5046a010a057cee70c723cea021c1a924ce0ca405782e1258a1d6c964830d075e18c41888ee7010e48849328ee509aa1dac36186b710321bd494391fb1c8a123c77182b5008612541898be5a5c2025a51dc88d0f1120666ec8d1b052a06c43b1d26f06251b0e96280af0ed60ca49108ee50c563bbc36187628ed7038406987679dd24a1c722476386524b149108ee509aa499405782e10eb61d9c18987dd0ec647d45f28dd3253e4a1c37a4767a4423b9415882b51d96391413e92871c3e115477446c38db63ba4943929f1c8a0ad45fe431186524b1493381a9075e18c418692c9015e0b8402f862d0622488497d8a3b1e9a3d2c15884d703ea3b5413e8e2b01b202fc3c8876b0f964c2c3ba4311865218e410a805f015e0b8479d86c310320a7c3e987d50ec61d9c3ee87c90eea0d9c1f283ed06220c3c36d80d31e7a4a1c7274819865218e405786bb0d6e37fc943929f1c9e2f9c5d880d3103137fe057875b0dea3cf46ec8d1b01c220660d892bc8d870ca431c862d1e8602bc170875b05620ad47698e4f04fa4a1c37a8f3d258e132c36d86c3052a346a361c21500be374c68b932b03621d8c05f87dd0f220c543b583ed0f960f9431ac3670ee918c674c8ea50c72488475143af861a499c96481a90c5202bc96283290d1e0ebc74c862d0c723ab4751863105623a5c13e8e1700ca47fc2228ea10a9211947544631a4ce18b4756821500be0b8414f87d30faa1d8c3b387dd0f921dd41b383e507da0c3c06c8bfd0d86385a1d7c329061a1a3c2689267259206a405782e1258a38149618eed25f64994772862b08163bbc1d782b70daa18c418987dd0ec620648fa848a8c63037475943af8d1e4b0c77692fb1dca18d43188dff0d1e375c2d983af075234628fac78d0fa60a7c150821303623b2c05f827d01b2387a702c329061a1a3c0d480af0c6e18cc31c9305264a0adc1598dd70b6638141d7c74b10ee0ebc68c4e059c0a4bec70448778e061d648fa8876a6571e343e980bf03620a8a994cf3d25f63d42993ce4f25f6395a992c68f26431d6c6898bfca60b0ca4186868f258716c46eb4895912a1d62186d267259206a419480af05c24b1476e8e9b00be18e477c922125f64b0c77d8f0109a207d42d880bf0f1a1e3c3c887630ece1dac3ee87ab10361f2c186930504a60d9c1f283ed062a) (q (ReplayFast.packedGroup 6 0x50ce27580caa57b01943ae875b257a021c247942d09263bd420783010986032c072877aa57b01ec77d8f1d1e8e021417c8ca905520f9c06d82ad1dce0abc10792bd06463c32a09c5b1036201ec3ad83ad28264ff40428ca905f60aa4156820f043a50b4a1494318d9a032c375942f81ce0b5aa16c08505f650ae1568031092550a602d8f471dce036c26482e9284f1b44a11c62924f1504e1d6931f89a610d42d8807b00b6508c26c94251df63ad4a0a8087091e035c01b8495263e0b6416f94130d9950963868705010a32a417d86cd0da21b9c33054238b621d743ad9421010e123c2498031081e130c0448455282a0bec156542188aa3d1aa0fc6cd27263c2c3758f3ca83b0eb4686541b9ec614dc74954198a6e36daa0bce5b250e3d629eccf251e3e392c2d893d8a82b3c047238efd0b624a1c77d54139de61bac77e54119e8a3af498e84cb039612a2a07d3e727e11e5e3cb80bea81b0eb49f4540b9d2216c474554099ec616c45ee54079d2613447455405a6c63be49c99400a807500c17282e71e364e4c7955403a6c63bd477c9393271d500699984d11e094fee9c793faa7ff3c6c79292210b623c729fed3330b623c029fdcef505ce3caa9fcc2750de14fde24a848ea7eb05c40aa539d80b605d40aa4ed988b6016c13682751db24e7476353f3823e4d2c75753f18d1e122a9f7c5b116d14e3e172938ea7db103c30f53eb89263bea9f4c68f1a314f9e17283ad001e00440dd848305454f961d68ceea7c748847a552ed82ea03dc43e92ec8d731ae46b1539d83124e729f0c17525654f7e0ba935aa63b4c747a284cd1e9d4f760e583f516a14f6e3c680bea7b34a1c78e53d787ea0eb45d253d5a72a0b7c77a53d3817e1d8c3c6888b0fba4e2c77a82b11da14f4605f878d11161f741fc8314a79f4b2474d93cd842a49e2975c4cf09a64baa9e5cf150c8a3c2a9e4c4cf09a63c749108f1aa78f4f1c17582ed1dc14f1e77882e91e554bbe9778f4aa78b0fd46a853c39dfa111427a86ef0cb94f06156820f04a94efe03d8ee31c8a00f40e58094a77b18e43b953bb86e60dbc43b53b98d1e342293cd27904a94ede3478dd6a76b21243e78254a767131405f53b182f64a429c2c4d109aa4e129d6d3ad04ad4ebe3478ef4a75b486c18a53ab82f64d6a9d4ccc5274f0f3c68653a586621b329d1c05b27394e861d683d6a73f1e043f0539d807601b29cdc17501ae0b7494853998c521b429cbcf05058a3b6a94bc05b252d4e5617282db1e0d4e4e32b86d0a72300dc01c8e4503b639929c7c2ed1e094e369b1875b0da61bcc32b8ef91e163af478d82e501b24e2e1fa8314a7130dac78e529180b64b9442487cf04a600340029290a5cb016c3c287a525c92f8626b8be090c3218412b53879d8e1ba476453859d7e488475e538390ca200a9c0ceb5058a3ac2952c0bf254a082a94bd2970f194dfe26780bea6fb3c1c1b88e84a6f707ac94e8083038a03f43ae81e701ca03c40e382e3042a01f40a9879d0f46222c43287b90f261f3410380bf04b2178404181c500421aec06585db05ea2f847b1537985e60faa5fac013017e2fd43b253778dd21b229bac2f50da14dc69b88eae858b0874162537380ca15140b35371875a3c129b7c2ef1db94db64038810858f020416382a8a62b4c5405f536b8f1e02fa9b4c2f50de14d9e94e8630a6cb3bcc1d68f06a6c7021465442c5810a0b141555361a5fe081241dc88310751fd638687050fe94d763c0878aa6b703dc0a9535389fa17242db534580fa0a725cecb9d017d4c8693480fd03cd1fee44987faa567016c06b81eb040a054c951d2d90f7949f693480fd24ce4d4c72e81811cf948e693e8386a43314b42ec8eaa9d1f1c4438283849c07192c2224bd3810203941658bd29953088c17b82ac8ee321243b84c6d8eb2220444988908387006402381e703852e7643287929107220c73e818b1c29220e0be81791c3520ee7478ec302ea38ba415c6eb0d991de63bc88309053224c41d481d910a220a243c795017d0d0674f92671d0d0c46449882a838304c41b0411f823e0d44243834124ce20a47438eb903d60174783881d0eba07140e0802d004200bc07e81e7173a3bd41888c6d1e5632a42688cd989263c72654c2db00fa4b5a636c75b01961b3436880e7111f19e437c43119e0e3bd416d807d01ba20742498f1d111e0bfc7708c57042a18a414f86c70faa1b4c188488f9e0e3bd416d807d111e3caa5ced2671d0e07ac02e877f055a028c16c82fb091e3cac78e807f111f134496b4829a4ce223c41487110e0a0e1a447c7110e0a0e1c5514341890e3a7c1a0888f15470fb43fc8d18911f121c74f834106a220a61fe88288fa71f4c90c830e86830d0424387110e0a09841c2434186a2047c44783411d31223e40e92b3264120a63fc8cea86830d44243824f07fa0d0240ec75b010a0204169892686830d4474e84871d3e0d042438e9f0e221c141c287f8890f4d141a8c11f06a24d549518bfc86a33464388870d0e0a1d6c1a88e9f17fa0c8c3fc848707091fe666d83cf1ac50d46933835106462ff21a8cd630e221c141c38d1906a20f3c66d43518e221c141c38d191d0e20745ce823f197e380c1dc87110e0a1d2c1af8ed118260d641a8839d07360ecc66c8aa30ff21d142ce889d0ac632a44149238903b) (ReplayFast.packedGroup 6 0xc410782eb24f218a422180ae911f016c3ba47d7875a07d417383df0b620cd61b48ee6852f0cd414b877b810e48842498f41081e113c79a42b7810e124c01294290d990a5e19a829700f6016c7a582b70ef60b6417a82ff06020bec7898eed1e4a3c0406c821503e61f5c7a0888f09023462447c05b24f218a436391ff0dce3cd42338f608faf133493c86290c5e1b1c3738f608ef70adc19a8f4b052e01ec03586cd0dd61b9c78992bd1ec23c043bd81f325963c941f5878986f60a223bdc2db01b21b44314805b08b63d049c98eed042a1dcc93c87cb090221f43eb82a2856f0cd47a585b31c120a5c03d805b0e963d4406d84c50ef60b6417a82ff06020bec7898eed1e4a3c0410a81f324f202fc314878f0f221b1c446887d0da61f543e5876305461dd415b82b30d224eea3bdc3351ea21dec78087890f1707a476247898da218a419a8f4b098a036c03d805b08aa3d049c98eed05c64f323bdc6cd0da21d6c04282a9055a008c065832d111d0cd603d81f50b620cd406382d905ea0bfc18082fb0ef61e2477a93ff1e3a3c1c24784a701b2116c98c8f270c521b9c36347898ef60cd417d82ff05ea0b6406385b103ea0a5c03d878b2442123c94384a7287e510c3c486e71e6e3cb42338f429e6f116c2278f368f13016c363862926323b943c48f0aa633016c26993192881510e06c80cf1c91510602d87cb089e1dcc771543f8b6250ee999934f889e3bda3c5c2fb05fe0bd416c805b1df63c3477387890d8a1b9c7a6845b1e7647fc2338f2e8f130854363862904aa1f2c43e8d1b0fae200414e830907b51dee19a83010ef64ffc22a8f1e8ef70cd417f82f505b2031c2d785b103ea0a5c03d877b0f124884249840f0f1611543f2c4611e591e2e79e844f1e611e2602d874b1c0e3d1c7868ee701b6132410a80bf24f21e343c787910c52222c446887d0d8e1f743ea87cb0da60c4c15182530d420acc30193ba8ef70cd417d85b10ef50cd62d881f500f6016c19a87890d9a1b4436986eb0c524af4a188f1d1df63c341f380d905b60fb418a87e10fca21f442487cb0f2a1dcc05f8ee709a64e4c79d47898eba1d6c36686d10f16021c247878909251e2e36886cd052e0cd49a785b103ea01ec3ae8f1d0f163d1c1f3943b287217ec75f943d8bce2692a1dc75b0df2191c0d45439a5320c829a7c5b103ea01ec366934f285a3bf422a9332a69f3c747a38efb07ce036c264808519520aa4773832b26623c3219ac5b1052e0cd436686eb0dce4af49a79431286f1b3437592bd286650dc065806700d24d02a1bcf0d0eb650da9a7c5b126664c7e22d8f02a57b02141568023263d0cd63ae875b066a021c9a7848e8f13009420792bd01950cd619a82e50f1216c40fa807b00b6502c7a380db099202fc3c8887d0f961b4431484551e764e4c7738371042a09623c4c5b1052e1d6c03287890d9a1bac98f94291df63c34a1980cb286f020472882d3056a2452a19cf0d1df60f343ad80e71d7e100472882d3285f0ad49eb5429810e50cc247531f8eb6021415482ad01960874a17478980ca1d743ad833505ca1e24043848f0926032c36686d1081e4af695e84c28f1316c40fa807b00b63d1c06d84c9017e1e4443e87cb0da218a422a8f3b27261dcc77343358b6207d403d8335285a1dee98f9332866b3bec0428ca9055a083ca144297836206bc0d98297066a1e2406483010ef63c923c4ce910f123c941f583e706ce0fb49f08ec4a86b1b349f5c6d306291e261d6877b1e02008c00f82ac866b06bc0d8807b00b60cd43c484d927d60b6417a830105f64f6477a93c91e0e033c01b82b5262a024a9f5c7890d9a4faca18c087091e124c2759413804a032a9f5c7890d9a1b9c19a85b1052e3c747a681a92726116c79d4789866a1d743ad8789010e123c249840f098602249f5830127b211549ff53eb8eb61e24043848f0eba4d3e249840f0986009436686d101964af6072888e8f130cd42d88297036606bca058f1d06020fac1f3836707da4f8475f43358b620eb4a098023003e009406482ad27d50a5e0d8805b00ca0a5c3bd8f2506020fac1f3836706f60fb477683350d9a1b4436986eb0c521e24789433586020fac1b383e700b63d4406d92bd066a3d2a95ecf5100f6131495e94371e014af67a884c500f60214154933106463c4a3bdc07b0eb60eb4780808519520bec154942d055a3bb47a5820f043a0ba43bd94311ea11dee02d80db098a509a14bc06500b616c4a09829727fe0c041f583e706ce0dec1f6877b269e1b3436892210da61bac3148ee71e1a1e2606c82dd27591dee0329413052e4ffc18083e70b6206c403d87890f160cd604380cb0d9a0cd43bd478b9e8e1324a1c4789852e0194a0985b103624af49fe84c9285a3d1a14bc065282616c40d981af036201ec02d843509a650d4a1d84d9269e4f6478e80cf006e021c2478493092a101404a878b0f1221f444687690f1e004c14b80bea69f1c343828301269e0fac368837b0cc150ee0d885b100ca504c21a84d3286a01ec3ae875b2872021c2478493081e130c044943b060211549ec543b8eb601ec0d885b109a650e4043848f0eba124c20784c300ca032c07284550ef63c7aa1cc05b1e3a3d1c18080db07d60d9c1bd8ee7286f0b8c995543580ca4af4a128efb1dea021c24783010d9a)))) (q (q (ReplayFast.packedGroup 6 0x16c05f878d11161ee49108f2e8d1b07d403d83ad0d1a0bc45bc80870d1a124c20782f105ca0a349108be100b61d6c05f88190f261e5443288491006219c44783df07b63b8c94382d317624eec360931906123c2a9ddc75b1a321adc68d86f30d060e5c68e53198d820c242278f088d1b019c043868d257f0334065468d85ca0a349108be100b61d6c05f879310ca200c346881907b6223c771928723f650c41698d1b17620c24784844f1e153b8e1f88f0e911f48843ad84d90dea346c36d84551e1520665f082e500b602fc3c988651006223c78b4767856a4fdc35f468d97c2016c05f87951092219c910875b095a1a3468c87670d6e4fe468d47678d821b4ca22468d895a48847a284551eb1094624881b3052e2064128876701b2033c06d93d905e61a323b3c2970366124440c82510b5e021c249840f05b248840fa807b0ece0bcca0993191db718e42278ee28ecf3b6c9ff425185b21c14910870d0cca0a345f081f500f6016c1e683ad0606094405f80cf01b612a4a0b8d150c721d9a128c2d90e0a1c3433281f504a2345468c86b7063e346a128c79310ca200c1288ef0903306cc40c80d701b2036c3468e07895a3b0240cc491052e381c2d782e7036648840438be103ea01ec02d80bf0f1a1e44445887d0f0e1f2c9dd941310324afc94391fb091e1254a208639277e3aca40ccbe100f607d42d782e700b602fc3c8887d0f964ef43ad84d90dea16bc173807b00b63b7c36d88191be5504e0218f1aa7770a5c5f0807b03ea124470385af05ce016c05f879110fa1f2c0d992210eba12b4a0993bb1e6f115475e85fb1e6d4eee03d81f505ce016c05f81af277550a60c4820aa8274afc79e53bb8f1a222c3dc8f2f88aa3cbc2f38ebca69f062410244ad810e12b295fc2e700b63ba478f82150c720fac1b382589e5f3c6c1f383ed04123af2703c297036612440fa807b075a381c68c870524421c343328d150d6e346c3ad94310dea346438292210e1a199468a86b71a3626c4043875d0eb6123c24980cb28623cae20780e50985381e70380cf01b6505a703cef105ca2f8402d80bf0f2621944018250895b03b4a098492892312440d98087095a381c17c849327fe103c76dc44f1e31381e25681b31bf3021ca1545af86523caa256c1b3010e124c207943e892306cc0438493081e12449b1934f27f912460d980870922124c01882d9019212b417782ab0b5e2de606c80db0d1b510c9438f0e8b5f0abc14b8705036648843868665010e124c207802f091e16bc5f081f500f6069c02d875d0e1e02fc3c9886510062dc434684d9250e2de468c83df1a2a0d9c35b8d1b09ce343c2e48d050ac2155c0b2819503c64cdc59f4b7980f6016c05f878d11161e1c043848f092a1d2c0d783ab074e02649978e451bf2392431c82188d1b1d743ad84c30dea028c34681af1a32345435b8d1a96e33d142278f38895b0a5c9fe8f0508aa12b40679414892306cc5b8849126c64ff45bc91fb269d2de69b184551df92dc604380cd019e036c95f941489230a5c1e693c70366021c5f081f500f6016c05f878d11161e1c248942b09591afe01b80968d1b2de45ba86b716e112b614b8be100f607d41e693c700b602fc3c6888b0f0e1c140d992210e1a199404393fd1dba18e468a81af08aa505401b93f701291246043807b1e0a0aa415682af006208742488edb092a12b401d80971cb506ce2d886bf285216c40d98efb0d7e0b6414b8be103ea01ec02d83ad0d1a0bc478680d9017e1e4c4328803111f0fc41ed47d78bc2174a346c5b103663bec1d68ee706d20f343888705070a3202343c5b11dce08541d68d190d1a1a1c70385af03ea01ec3a5878f0f26223443287d510060a741ef83db07864eea0d9c6bf05b2031c14b85b117c207d403d805b05f232a41778f1d1dce3c3406c80bf0f26219440181b304a30da41ef41b3852e2f8403d81f50d7e0b6402d85b105de3c3406c80bf0f1e22343b280c719523b9c7a782f91e3a032470385af0e9606cc1d583a7043218a405791ff1e5e00f422284430a5a101423280131e9209442a4929f2815086605f87951092219c3c8887d0f9649e412b86c104320dcc36a88768d7f1afc14b85b11e9e16bc5f081f500f6016c3eb8efb05ce50cc78e83eb06ce512405f878f0f221e4c446887d10ca1f543d087cb1006511c447544981ae3afaa19cefb075a26cc4d880cb01da50caa22cd190e1a1c1468d82750d6e196c68a47d7852e16c47a78be103ea01ec79a80d9019e3c341638e508d7f0a5c2d885af17c207d403d805b1e8e036ca2282d9017e1e4c43288030d7e3bec3eb9429a6aa3c723ebc5b11e8e3d3c3ad83ad0fae0bc4a1447d78b621f5c7a746bf97c201ec0fa8f4701b6016c16c80bf0f2a212443380c71e9e381c3a5875b05f232a41778f1d1dce1bd478686db0d7e346c360876307560e9c31b86330d4221daa22c5b11e8e036c14b8f4f0b5e2f840fa807b00b63cd477d82e7017e1e3c3c88793111a21f443287d50f421f2c401888f288a3c741f58367288f0deca0593df1d7d51161d692caa8531bd478686db1a354b2e7a3875d0bf63afc79bc5e71a1d223e1738ee71e6e3c741f58367111d3cde773821505ce381c0fa807b0e960eb414e82a307b60f7c35083c30d1a4eea79ac05b010a32a41568ee70046) (q (ReplayFast.packedGroup 6 0xb9403d81f300b602fc3c8887d101a1e3c44687d50f5606cc9f3845504612f9621a870d0e0a2f947a78ed585ea1b343688dfb8dd219825f2c21705ca01ec0f9805b017e1e4443e880d0f1e22343ea87ab03664f9c22a82310bb60bd47ac87c38bea11647af423180b6177c2ed852d087a116431486d11eb217d47af421783e606cc03d821708ee021c910848f09261254018840f04620a5ca1682ad05560bbc1578dfb17ba3c2c79684cb007a12a45f287c29bf7488426a8b7087df4d7404b4297810e124c2078477287508c62ef852d010e124c2078405004a00c491083cd00b608c4654942d055a4f1c17780bf0f2221f44068b71052e3b54772429780b63b6c21e423188ee08c4999421783e606cc79793df042e135498e84d1280201a497d80851952501c96383711d7e4e6c78682ef0c6d085e9ef82ed03e606cc03d805b017e1e4443e87a1042e4d8c1288ef925f63a0c2ef80f70a5a15040aa817d1dfd09469b182318bb6116422a8ee2842f4f7c176807b03e6016c05f879110fa1e840d993f904a20a5c10c82171e764bec9ec8e8a842f06cc0f982ed00f6016c05f879110fa1e8410c85b3042d086602d8ee525f63a042ef80f70a5a15040aa817d1dd5085e04282ed00b602fc3c8887d0f961e843c6888b0fba0f3438887050e9608c406485df0a5a3b5497d8541071a4fdca0b82ab055e0c3c18983ef15461adc93c8257042e0dc46fd8218a82f1e4443e87cb00b600c41078255282718a422153f780b64df47888e8502fa056276ac0850f2221f43e5878d11161f743be82ed00b63c2c3e182af055600b4107821d04a63b4c1b3837127463a240b681648f870bb418783f51d7908c6042875d05520ab4157820f043a08c42ef85db257a2062118c78d11161f0c769803b04610a5e04282ed00f607cc02d80bf0f2221f43e5880d0f1a222c3be84351daa3b9c057825504ae083c008800506ce0dc4156843d00da3a2c064852d052d3b5603d84910bb6116422a8e439dd617d477444918816016c05f879110fa20349fb4251810a01ec02d80bf03660bbc16282c705520ab41578023041e094431b84911e7518de3ae85df0bb6032c2a080ed0bfd12463c7888d0eca1e34445878700f6016c7698e4f00761242128c07b00b602fc3c7888d0eca1e3444587871c8600ec31b8ee71c8a102c128463780b618da721c78f111a1d943c6888b0f0e01ec02d8ed51c86102c01b825184a2024a9fcc2ed00f607cc02d80bf0f2221f44068efb1dba4fe477c92fb27b23a0a9fcc05b08164fde31c93bf08794f7e0d98f2f079a1c443828f051e9e02146548ef127be4c7424092fb071a3a4c55180f706e23b2463f81af27c14f7e782808519523bc41e693c703e601ec9e08f4525f63a4c9ecc5df01ee0dc4296929ea783116422a8f5f1eb217d42ed53bf8a5a177a9cbc79110fa1f2c3c6888b0efa3c140428ca91de20f349e3805b272e0bbc10893a3055a094c0b68023005a0d9c1b881651d253cbe797931fa6c60bfc9c986d11df2191c98f4f2f8bbe07cc70493191e5e4d3c97d8541259a3b7477f8e83277705f49adc37125214d3e9958f3b1df21314a128f3ca65710d426684c71df650947a3531985be0ba476f4f2f9c1207cc03d805b017e1e4443e880d0f963cbc9748ef91e6e0bec9cc52e98bbe14b40f9807b25f64b3476e86d51d054b363ad82fb0d9a1b4432292bd0df13cde02d8ee51df2021417d93c09e5f177c29685db00b63b5c205843d0c52116422a86d105f63b8e77e85f51dfd3b5e21a8efb284a5082704c5df0bb6223e3ae870d0e0a0bd436686d10dd61ba433088198a8217fa36ac0f706e24a7a346cf6305ce135403d805b017e1e4443e87a10d1a3bb417e83eb06ce0dec35fcec527be3a42346c2e709aa01ec02d82150c6f18e493c429782da05a20d9c1b30ef606cc14b80d71d890dce31c8d10858f0bbc1634297852e06cc7b18f4b09a201ec0d3805b06e63c941ed8f0105ce18dc77682fd07d60d9c1bd8ec503124b34974940a8c6f0a5c0d98f6307b63c0417380430c6701ec02d82f307d63b141b381e926550f6e03d805b010a32a417c8eed055a0fac175820f06ce094c3e788490f2a1e2c05f4373852e06cc7b1837326c650347804373852e06cc7b184d100f607cc02d82ed017e1e3c44687d51dda0dcc780868f075a0854151437383663bb414b8f6309a201ec0f9805b05da02fc3c98865100616cc704874b0d1a3c4c15e86d50c660f7c1ed8d1906e60dbc1f7868b10ed18ce36a807b03e60bb41d583a7043218dc3198876857b021417680bf0f2221f43e5878d11161f74704874b062a1d8c1f782af0556083c10e927904a63b5c31b863306de0af443b468d810a1e3c44687650f1a222c3c381b300f6016c17782c705520ab472b82af041e00dc248c6bf012611f4128c1ad002506ce14b81b309220944346881901ae033c06d93d905fa381c962481989220a5c0d982510d1a16bc173808717c207d403d805b017e1e34445878710324b1478393ff08aa1d9c9ec4819852e2f8403d81f5092206cc128868d0b5e0b9c02d80bf0f2221f43d082f1095a20644478f1f07d6381c1b3837b16f306249ad8e8c911f12b4910875d1e6d206617884ad00f607d4173805b017e1e3444587b9035e206478f83e71c0e0fb49a7481985e2) (ReplayFast.packedGroup 6 0x176c0d58ed9286216bc265936309b214b403d875d05e250fc1f5836706f63d5c9a4c5ff0a823be474482e7269150fe0d681ab1db250c42d784cb2877500ca08543189b21d6c17f8aa30d9a1b4478d864707ce0cc437c4ed989b206cc0d68ed90b5e132ca1394210085509e9e39410a843176c2ef875d0e221c1417983eb0bfe15141c45411835606cc2ef852d035a01ec02d93ad9e364bec2a08e871e4603dc0f8817d272702fc96a81549db313640d581b30eb612a476c82d90d9a1b4437c86670c8a4f2c16e8ee49db306cc25484d903563b64798c05b0eb60c041f383eb0d9a1b441f683670da61be431486670c8a4f2c9d68ee49db306ac0d985df035a3c6c2a0846b1e4512a626c85db0bbe1d7440c8216835706cc2ed81ad0356115425492c508b2381a3f3c45b1e4d12a622a81ab035a06cc03d805b0fce16bc26a8e430952203443e8791017e07a40218eb88fcf11540d584350366176c0d688110fce133422c844f1dc6381c04384930602103c36694311e612046386870505b21b3436886610dce3ba416e8f0e8fcf11540d584350366177c29685db035a016c386870508b2381c18083e70d9a1b441f686d30c5219843738ed91e1e10f44088315100e1f9a76cc40508164a147a34e079e3e17d479141ab886a06cc2ed81ad00f6016c0d58d1705e2115470385af263a3b541738f571db202fa7abc1a703d218c475c8f3386f60faa76cc78d11161df476c4ed5a6c6176c2ef87050e1e3bf477a85f507d60dec2ae4e0785e2202e36686eb0dd2116c7ab41ab886a06b40d9807b00b6085c2d784d508aa4e4c721880d10fa1e4405f81e903563afc75c82f31c0d06ae0d68435042e16bc26a807b08aa4e4c02d81b31c86203443e8791017e06ac0d881e91016222c3c381a70eba11dc7998ed5011200dc04a847f03c62cea721c5db1c86101420592851dc54e4e16c82e705d64f1c76e8ee9010a03b495c4e4389aa177c29685db00b610f422c86391c8512a617082eb1dbd06b60d987110e0a0f340d680cd01ae036406780db1d6e3b541d68e4101024e4c7a484a91d7e3af4759806925f637ec1c68e7d1d9250061b8868f18fd4e4e0d680d7019e036c720808101b23adc76a83ad019a3d2479992871d813d2603382f101953cce21a870d0e0a085c3328ebf1d923acc34783729dab3ad41638e409cab39541638efc85433c141638e5a842f1c343828ed4835b06cc3ad8217051a0eb415084772442176c0d68f331e92345c785932f0952022415a82d317614cbe3ad84d909962f74775c2ff1dd53d2604381b30926103c9108f2d004a0a340d3875d0eb63d246fd8f0b08c212a404482b505a63af40f181cb15f53d269108477034e1d745ee84cb09520224a0881e3167d3cce0d681b30542131c4d34eeb9dd61b324d3c0870926103c4d385da97cb17d422c844f1e6506b60d982a10bb6021c249840f091e1254910821705ca07cc03d805b017e1e343c8888b10fa1e1c3d08be51e5a00f40d682191a2e3c2c23084a9056a025a68bc0870926103c012848f0eb60bc425680cb01ca481a0d6c2a1010e06cc249840f2442176c20285df0a5a085c172807b03e6016c05f878d11162f94796803d0f1e22343b28787042a1b540098e89035a15149978cf988d63cfa5f2c455134f11642278f330bea3cc2150c217075a07cc0d9807b00b62f942ef85db0a5a178467e82a11e7601a497d85411d163d2407b817d02aa1e743d0888b10fa1ee43d681b5134e3afc10581cb07ea3944786808105e218da551c2ff2725269e74582e526b63b9a150c1b3042e2f9467e85db0bc2177c1d682e503e601ec03584d1098a11e42408cf9134e26a45519401263a4fe47ac92fb0a821e743d184e709d2222c4328ec91076345c06587b90fb20bc410582a106123c5aa00c2ff283e0c14a004aa39352269c1e687110e0a2a8c6fd931d279a3bc497d8371071a31fa551c3cd0e221c14a1092fb071a2a8c2008ceaa8430f347858ebd0802505e1fa8ceaa8031d6c36686d109ce3cf432286f89bf71c3438282f50d9a1b4431b8dfa99fb176c2668ee297cb085c17281f3036601ec02d80bf0f2221f43d08be519fa503479d92fb1d16177c07b852d0a8205540be8f4899fb2f9410b82e500f607cc02d80bf0f2221f43d0878d11161f741e681b30bbe14b49fc938d043233f436a8f3b25f63a2a9c6c2ff0d9a1b447a1864727194fe62ef852d00b63d149e6854101ee05540be8f5e9e870bc4182941f27261b34374846d1e8533f60d985db0bc2177c296821705ca01ec0f9805b017e1e4443e87a10f1e22343ea878d1116209c1d685c704320854151847f0daa4f349ec86c70da613949ef84e719f94f7e9948e8ca7b3016ca1153cd9e8a4bec74946d583e601ec36a53c180b6509a5f2c21703662f94a06935d8bb63b8e22c84551e9217d47a34edb815e4f325f2c217075a1d6c5f28ee31db63d3c17f86cd286e3bae36886470df13b6e0d98edb05fe4f02771cbe5042e0b9403d81f300b602fc3c8887d0f963b8c77383690ee93b8e10b82e500f607cc02d80bf0f2221f4406878f111a1f543d5878d11161f7414683cd03664f9c22a82310bbe176c181852d087a116c22c86290d8e1b4c77185f50dce3d72771cf0f27163b025f2c217075a2f941788edb1e9e50dca104edb842e))) (q (ReplayFast.packedGroup 6 0x15047418eff01ee05f40aa4f419e823c047b19221075a4ee47a54f4380f6016c1ed82f108aa500c05f936303563d0c9d593809e873d0c1ed477b835601ec7b18f010ef64eb47a553ab8f26219442383db26c606ac68685d1075a179c75a52ed8932276a441ca2b01951afe02d86be895301ec02d888305ce02fc3c68791111621f43dc87a1275612a2441c05b11063ad474192ed0f794a8e951820aa75b102c9f8468d8d1a3c02254c4a91cf94e0677a8f1b0b5e488479fd3b71e391f0e0f981f51e4910160d5941c87b71c44382840505e60fac1c483db0f16287410b92fb0f852876179832917c213542689329095a4c7497d8f4a8f171364263942128990f6e20282f3253206ac1ed878b1dd203b4256882b01963b9c194808514421a3c76e478b87b6101417992990e0a1c441f5838903561c349c083291e7e07a43c58ec10bbe154c0768ebd0cca032c31c8a1c9e7f10149c08f3f06514e06179936fa74a0f9a1edc40503561d7426c94210bf60f6c9b78eb287b71e2c17983e7079a0f6c9d285ae8c67016c3194f3f85e60fac1b3807b00b60bac05f878d0f22222c43e877d0f964e04319c18900da001412943db85d601ec02d80bf0f2221f43e5938109b21d742fd8f3f0c660f6c780538185e60fac1b3805b04a61dd410893809e7f06ac79f536f9dda3cfe2f38dca90c3218405f478b83ea1e2a79ac2e30ee9220e75a84a98bce50a2202c40509523c7c07681ab105616bc4418f1b00d2488478e8ed301960bbca254ed3810a4ebc51048838b5e5044770482b85ea20aa254c40503561c4438281f309523b4c2ef85db1c12178479a8f2d24424bec2a0838d280e4ea444192c706e23312441c06b27f23d7c3ce88831d92222ca234f2d8bb64c7479e91fb0bea3cb42328f3e9e6b176c21a84d5263a3d645f2d1fb17c93b4e3e18be11ec6135426893e328a51f0e10b82f50d9a48843758f51099e3d1a254c1f3080a01ec02d84a91c124f1c05f879110fa20343d087c31c860864254840503e601ec02d81ab1c124f1c05f879110fa20343d087c31c861e3444587b90efa176c2f085df0a5a171c03587110e0a1b549ef85f51da64bec1c68e7d10764ea41054ed39d7a3cfc0c582072746071c0e58ed317a6393a3e1c5db1eb21f0c9fc44a9880a06ac2548ee901da34345138a2b01960eb49b744a983e601ec02d8405275a4f1c05f879310ca211c0d584a9086a4f04a0e9221086a01a40f9807b28b24f0c99982ef1e6951667a88f0127df03b4a2253c380d201ec0f993ad03561c3438285d51456174429685e127de032c17793c2a7df069c3ae80ed01ca395476081e303964fba9e0c1f300f6016c05f878f111a206c3ea87ab03563d649cb8bdd01da0eb410a93e7090a268c0dc829d092a02440e382af0156396a254c1ab0e1a1c1433294531db212a29d6c21705ea1b3403486eb28a23ba477e82e9042a4f0267cceed0baa10ec6e844a9835650749cb4405880a516467c8ee1080a06ac03d805b0bbe12a429693c70b5e4eb4a08c70d0e0a10d4a08545b911a206a67cc40519f2516626384cb098a38245ee4cf9880a13643ae85df0bb638249e3881919f1511604282ef019533e62ef852d08aa3b9436a8e890a8a33e2a1fc087091d10160d5807b00b61154a26943f1e4a3b8478d81f500d2488478e9459278e16bc05f878f111a206ca2284050022508c221545985ea1b34374846d1e4d513626484c525dd50fe0f98455035601ec02d944d278e02fc3c98865108e514ca1f8eed0ba2179c759543fa44201ec0f9805b017e06aca2c941d0f262194423878f111a206c0f981ab00f650faa2cc06900f607cc02d80bf0f2221f43e584050022110c314945786d20962a29c70d0e0a3d143328dd11a1a375c51386b7075a376477c82ef28a1513610b82f50d9a1b4403492210dd218a4a28944d28a607cc0d5807b00b60ba405f878f111a206c2368f4d1e06121424c83ad1cb2268ca2ac0e501955136a26945388da3bbaa28c0850552513e19680caa89b00440f9807b00b60ba493c544ba76e3bd2a22d3f1090a3bd424c82c71c9550fe26c875d0eb650fc2e884dd090a35dc99982c7097d50fe7a58f01090a0b1c24c8e56a8773b8476c85aea84f3b741638e44a823199476cc6391ba1223e72582c71de906b60f981ab00f6003c20581bb075a3b5a0d5c1ad0356033406b80d9019e3ae475b81b39c820bcc04092b88357223c0d992c50366223c9b181ab035a3c6c783922115464f543cc94108367223c76c81ab0366176c2ef81a700d61d74178942707d60deca1d85f501da20ec0d18f49010222dc0f181af114d50ee3ae88191e79509e18281ab111e3b64178941f0366176c68b81ad0f3250ea447c88f284e50fca2254478f72082aa22c6b5008550fea1381ab0366176c2ef81a70eba1c44382942105e617d407683eb25320e24065855302c2020475e8f3f1c9e078c0c581cb114d509e44786b5035606b478d942724421e62447c1b30bb6177c0d685af111e50fca20d3430b5d50fe0d981ad0bbe176c76c888f03561784296807b00d63b8478d8f071c0e3ae491092fb259a4cfc44181e91e3a3a1c77a9411090203dc10a939d0f3a1e8c44588650f721f6410381af05453b660d581ad1db250c42d784cb287e4b1478382e1282150fe0d681b30bbe) (q (ReplayFast.packedGroup 6 0x1a2c35f81ad075608c40d5807b00b61c4438282df017e1e343c8888b10fa1f743e58b7926663b7437a86d30ef70c541c293a88deb01ec02d80bf0f1e223440d81ab0d9a1b1c06293d909e6004494446bf83e607a475c41ad835a1afc1189395075606ac03d805b017e1e3c44687ab0faa1bd477083ad134606ec0dc800d038e0a7415782b5056239149698eca8deb1e4443e87cb0f1a222c3ee805b0eea1dcc1b386290c5e1b1c36986e7062a4ea479346bf846209440d587110e0a3c7c1d6838507fa4ea467341ad886a094411881ab00f6016c345942510223bd40f980bf0f1e116c227888d1e063bdc3d5881b0dce47ec0d686cd1dae0314346c485092a13ca345c3ab04a23ba477e8f1f05d2021417d82ad055207cc299c20f055e342a1d5c2310756010c1d584a9879a08c435a9440875709441188f0f035601ec02d8f0703e612a478b82ed017e1e3c3c887930f2a223443e886510921eac3ea881b0f42211c43385331e164bcc1d59363281e3bca1d5c0691e0e3c5c17681f303563b7c68b8f1307561754779852d0ba24af42f080c50a6b13d436986c10c521112299c231095206ac34593630a6512a611882511e1e12a417f941f0d9a1b9c22d8f14895308c478381f3035601ec02d9319017e1e3c44687ab0d7e08c478381f304a23c3c0d5807b086a50949b281bb0372116422780f101ea03dc0e38f111e1239a4742819500ae147c0a24251846206ac388870509b2094405e84c709961314a268bdd265e3cc429a922125f63c7477384a91e5d14d626384c51e76021c249840f0fc912a61c68e8b08830eb41b88c7a84a308c4128804309b208c43ad82510dea06ac3bd84a904a211049b193fb00f6016c0d5845509b208c43ad86f50ef614d40f980bf0f1e223440d87d50f56069c654444184a21dec26c82310eb61bd40d5868d04a21dec26c82310eb61bd40d584a904a24f1c0d5845509b208c43ad86f50ef6220c0348ef108d611847af8f39081a1104700c52d0a921b5474945358b5e3c6c77a86db244214d2685c07b00b602fc3c8887d0f9606ac93893a704a532a65ee8f0526e24f9c68584df0909220e2548f448ef71364118875b04a21bd422a81ab00f6016c7838f0b1e2e14cc0f982ed010a32a405f8edf0f2221f43d08d171e261dec4414d178bbe154c296854127ed220e0f9807b00b60bb405f87951092219c3c98865108e06ac2e884e30d811dee6eb86b71bb1094622a84d904621dec342823104a23cc499f82dd259a3b92128cf0b259a2a8c79882511de51dee26c82310d0a11543bd81f303e21f0c78d92fb1d0d1dee22a877b046206ac03d805b11063c6c7709221259a0b7478e8ef5017e08543c793d9111a1b4436387ab1036031c06286d30ec60abc15a82b11c963b4402880a9014a12540e38489052a06e2441c1ab283a08c426c875b11061be403d805b08aa1dec16f80bf0f2221f43e58b791df201a432284610886103477b4b7985f64b3436886291e6d220e03d805b08aa1dec16f80bf0f1e223440d87ab03561b1c44183ad0376342c007800d09be4f6424292c29107115436386290d9a0bec03d805b017e1e4443e87cb1e6e1914405c46d1e051dee11881ab0d7f3c2c96685328d1b12a42d7468b886a1c1438686651dbe3b6478b46858eb63baa29acf1d0d1e374a299d3651a1912a636d8dd887b73c4c29b8e8487575074783425185c63b7a118c1ab060a0f6c033936305e208c41d58533280a507c5f085350b5e134412884a88a6b2f840d58f41075a3cb44d186368a670eac1788435099a134c25484ad10564c72254cf511e8e345c2ed43ab898e132c262944d17ba176c5518d171e7508c61ed82f10d7e12a41ed82f126c6019c18281ab00f6069c02d875d04620eac1f383eb07da0d9c1bd941f065214d417380bf0f2221f43d0853301da12b406580811442078c34788ff1d7e072c72845359dfa3ad474180ed02ea03dc06592b30102072c723453380b62de476043ab846212a41ed82f126c6019c18281ab283e0eaca0e83a687573c7c2d780ed095a4eac06543a79dfa09460768882846312a41ed82f126c606ac03d843504620f341f5836706f64dbc194825101ee0e9c34685df1daa14b4173929e874f10d4382870f0b8e1584a0c425184620f6c17883eb06f612a49b181ab00f6016c7468e83095a0b9c74580bf275a516c3c7423189520f6c1789363035601ec02d880b27f602fc3c78791111a21f440d880d07560e9c3bd85db1a2e0944771840b275a08c21d3c07b00b60f6c9b182f10952202c9fd83a687573bd478f85af095a4eb478e43a7817e06aca0e879310ca211c25483db05e24d8c0d5874b272e3bf470085d5095a34346eb85350a663bec1d583a70d161a1443b44a987b60bc425486bf83e63d5a254c4d907b60bc49b1807b0eba3d0c1e683eb06ce0dec22a84a928620ca435f85df0bb614b49a446bf80f6016c78086bf05ce4b6a254c4551e860f6c17883eb06f60d9c1f383ed079a13649b181ab0eba171c25485fb0b5e2a8c3668ebd28724e062f38a1a9e870f6c1788067035601ec02d8455280602fc3c68791111621f43ee87a11e864e349c085af1e4a3c6c910863727573b4c78e538185e24d8c03381ab1e82177c2ed93f91a2e4e041d68d0913461a3c31b8f3aa70314b402d8ef90aa6) (ReplayFast.packedGroup 6 0x10d434582168ef71d743ad80830102021c71d84bf25da3a92345c3331e91174629b93f48a670ba476e41b385ea036c3ae81b309cb086474f41b390560bd406d875d03660a5e753821981064a740e2802101fa086406541b381b61d7422a81b315460a5c75141b39056036c08f875d0eb6085c91081b30106020475284bf08fe27b20d9c82b0462085c910806908aa0bd436686e903660b9403e80db00b637ec0d5944d017e1e34445882709ca11b47a644e58dd21b4c41582310d6a036c08f847f09ca11b47b085e7270d11ee01c83a782e201b20d9c82b01b61d740d993631d360a5e041929d038a03f47a4821981ca079a0d6c0db1d3e3bd404181ac83670bd410b86d10d9a01a4322945110163bf20d6d301038906ae0fb81fb1d22499c75540db835a033406d81ab288602040218301257106ae06d81ad019e035c06681b281b70e9c0d581ad01b2033c06d8219052e11ec72585af250e3cfa254cee10b5e1c3438286651e3618e46e6447b835650741d342b781961c4438282b6874f06b406c9303035606b406780db111e11ec033936305e20e9a23dc1ad019e509c10c82a10356033438887052822514c0348a2b01960ade18e83850ba90a5e7878f1f283a395210cc297105606b406c81ab1e0e1afc14b882b035a036c06c82191e0e0eb40d580cd288602044d080cb05fe3a3a14bc1ad0463036c06b8ec0835b08c40d68043095206b60d58297283a06b2128c3f519cd06b60d682b717c209443cc85af1e4a488426a8f2c856f0a5c0d6868b0a66019c55182ff056e11ec78d84cd1e3911ee36682b703560eb4a1b8d09134611ec06584eb19e914ce14b81ad017602f402d806b0ba21dec9e48ee11e4a3c6c2ef8eb90aa615042968e87107603dc9ce879d0f46222c432877d0f9a01b43b9803d0c5214ca3bdc1ab04621d9e74786bf87fa17522e8c68b0ba20a5c0d684cd09a61afc7928f1d17ca176a35fc1ad09a61334128823103560eb435f89a719f91afe146875b1e964a1c1698e57056a2eaa345c297035a094411881ab0e221c1478f8685075a3ba43458f3d24423d1c26793df26520dc41c68c7a8d1706b412884cd09a63d1c4d38f508ba306b412882311e1e174417f941f056e133478645d184623c1c0d681ab0e221c142e88f0b25e6133c78992fb08020e342ead3a91aa117460d68251046213342698f0d134e3c4a14bc1ad04a208c40d5829717c210242e784d509a24bbc7968401270a48849e28f1c8b9f16bc20093c51d91102697a8f16852f06b411884051dea0a5c9998477099e3cbc7804297852e4caa202d42d259a4d3a10ccf0f1de60bec95e41ad846206b410c804287570c041f5836707ce0fb402d87750f8e222c3ee9434843308c49a181ad8756094411881ab00f6016c35f81ad26c64f5405f878f111a1eac3ea881b04321024202941d1e3e16bc78d92211e3a3b4c34793f10912003c0088495036e0a7c0e382af056a392c07380aa880b102410c82510d7e01ec02d83ab046206b49b193d5017e1e3c446881b0f1a222c3c381ab080a3c7c2d793ad1e3a021c94387671c9510162028409875608c40d693630356102229ac0671c05102677a83fd07e2354210cc6bf00f6016c1d58231035a4d8c9ea80bf0f1e22343ea87ab05fe4c7c10c86d11546191c3f38f1a84330bfc0338231035601ec1d689a30376003414e82b50d0a1b44065864701ce3964551845b1c9d06b635f81ab00f6016c0d693c7017e1e3c3c8888d10fa206c3e5868b0432101478d8ee10b5e488478e877327e218a42048533a3fe3c6210cc68b04a21afc03d805b035a4f1c05f879310ca211c3c7888d10360eac11881ab04323c7c78d8ee11dea01a491092bd1e3a031429991ff1e3210242428465092a111479184f10a5a15042f085cf1e4914ce04280bf0f1e223440d862924f2083c00882ab090a0abc24a87630da613ca10cc68b04a21afc03d805b035a4f1c05f87951092219c3c98865108e1e4443e87a1046206ac2998ef11dca3b7410c8ee900d23bb495e85d50ba2031429685e10a6914ce34586bf00f6016c0d693c7017e0eac0d588110a661f94064862911061e3444587dd0e221c146eb86b70ef5220e7a291ff1e7211942228e011ebd20461d58231035610049e28eb48fcb021405f878d11161f74430927906ce083c9d482ab055e0c3a299c0850a660eaa345c6bf00f6016c0d693c7017e1e4443e87cb0d161f941d68ee1277a16ba3f2c1ab1a191a2e38281ad0e1a10d433281ab0d1650ea346c2ab055e1d8a345c1ab04a206b4382870d086a199435f807b00b64f1c05f879310ca211c3c8887d101a1a2c7788e4319f11a2e0d5823104a206b434587050e1a10d433286bf00f6016c9e380bf0f2221f43e5878d11161f741d587e5010a4af4062868d0da61d8c18a82af27520aac1b3820f04a51a36382870d086a19940d58ed903560944345843500f6016c05f878f111a206c5b891fb1e9e102c34647e59db23c12299c2ad0a660aa2345c7050e1a10d43328ee91db23d620d6c6bf046201ec0d6868b272a1f942028f1b1dc208549ec86c723fe1b9c78c84671e4d1f9612886bf00f6016c118868b272a02fc3c8887d0f961e3444587dd075606ac7748f1f042a1dd49ec83670d8e4ea49f5468b8d7e06b4118868b1e361bd69668ef48d17))))) (q (q (q (ReplayFast.packedGroup 6 0x174c2c38ea883670acc0d680db023e06cc9b1883b24ce32a43f2883b271e10d498e836f26ba020c0e280f124ce4e3c06d811f00b601fc1ed80bf0f2221f43d085df0a5a49f40aa436f9076020c0e280fd01e2499c21a931d01b6047c02d836f00fe02fc3c8887d0f420f6c248868f28364fd473c449180b6399c2e88f0087b71f1c749436f80b63bec7458e711e9601f40b8853727250a5e7868ef30d1e3c5a0d9c2b3035a4f1c1b792671a1606b415993c706de1c149338ca9086a4c7438781b30bbe176c2ae85f508aa3b8c7ac8ee900fe12420d9c2b3278e06b41b7808324ce32a40e280f101fa10d498e805b0b5a02fc3c8887d0f4233f415981ad278e0dbc93385ad0106071407887110e0a0e346548435263a06cc14b877f055e0f6a2d6c70f0e0a10d42b0870d0cca01fc7a78e8b1e9602bc29b8a0c87b710d4382870d0cca016c4d392710c7234541e78860852f3c349be8e8507b601fc94f41b386de499c6548435263a016c0d98297134201f476d436f886a4c7406d8eaf1d4a3a645f2863900fe036c74e80d900b60da443042b3835a036c40582b300ce1a1417f8aa31d46020c94e81c5019603f42d642b3901606b415992671a1606b440582b30106499c94e8ca9038a008407e869105f603c498c805b0e96177c296836f1dba3a047328ee700fa05c40aa87a310ca1e4c35f80be86df06b440582b30106499c65481c5004203f4017931906de110c344436f8e96177c29681ad10160acc0419267253a32a40e2802101fa1a4417d80f12632016c314836f0ee601f410a87cf27b221243d286bf1d162dc61b8815a8d7f1c44382838d035a036c08f84810d7d1d2e0d6880b0566020c933929d1952071401080fd0d220bec98c805b0e963b749c88e811cca3bb403e8171267a49aa3a5c1ad10160acc0419267253a32a40e2802101fa1a4417d802f26320dbc34484431b9a085403e805b0c524f643b984cf0f9e3a4473b884906e205c49724691a6321d6c36886cd019616b437c86451dca342c344ce891a2e39ba2d6c75d1c010dbe7338d171d050ace98c80db1d3a3a947518e9901b20acc2ef85530a8239ec75481f727750ace06d8ea3259a3a6c10a811f0d121a4403f8e9d01b237f402d874b03563aac9759279017e4f643c886c710fa1b4c3e587630eea0acc14a872b06de34342d68876901706b43ae8b7101064a740e2802101fa202c34282ff0196380607381e690172dc49338d0b035a32a404181c501fa4c6440582fb036637ee7738dcd9d1639c468bc37102e24a42685c1f703da39f2654c0d701b23ada0d9c40b099a01fc98c8083038a03f4078926700b602fc3c6878f0f22222c446887d0efa1d943d087cb036632a467ece811cca49bc9fa4ca98106071407e80f124ce016c10a8013007239741b887748367020c0e280fd24ce399c74181b31db92dc606d8ea516e20bfc368864708b63ab25f2c1ed1d292dc60d680db1d3a2dc42ed84591d5217d44084b7181b63a6440582fb1d360854266807f05be036402d81ab08b649e475686290d8e1b9c408c4551d4d202e21a9340891f4e549ea8ef2836705c411a41ad81b6047c0d9848f1d3e16bc04181c5005e06b43478cd8835b123c0d682ef1de9123e0d9875d0eb6202c9b182f10432204441d84d9010e123c2498f2b1e91202e06d880b16e2021c91084931d4600bc0e24b71901606cc9e380db023e016c388870516e2020c93381c504320e34010802f01e203f41778be50bbe14b467c8cfd0d1e3b9c79d8e8b1ce208541b881711952055a67ed2671df63a0c0fb8b7899f3016c7498f051de23d140fb8371042a1f9c654c7a310ca1f34a09825897cb0bbc04181c501fa03c493380db023e016c0d589a116f24ccc7738e8b1ce208541b881711902054c14a87a31746219418d87cd19be1adc12c4b798106071407e80f124ce036c08f805b00fe13443478edd1cce3a0c0b8837102a61e8c4328793017e035c75a49a181b606ac04181c501fa03c4933805b1e0a3d8c3f3807d17c21e8c4328793134202fa5b8c0db1d4620ec034808505de0aa4441c3250195202e06d88831016177c29685db086a06cc9e380db023e1c1438789ed24ce08642ae82ef0bea08c45b884551dc61a3c77e4b71a4fa499c06d811f00b63a4c7828ef11d920dc49bd49ed886a4c7406d805b1d5e3a64752883b0c72102c162843d1d2e203c10893b49017036c4058883810e124c017840f24d2113c750480b8e0a06cc38684350cca4f1c06d811f0e221c3c98e84551106499c10c838d0ac20bbc14b807d134e1a3c0578f4b10163a2a4d3c083038a03c493380db03563a4ca0d8ef106e24a7c4d0c0d71d91220e382870d086a199406d8ea71d5e3a6441d80ed0c7202141778a43019508663ae82189077036c9f9482780fa4a7a40dce8327c23ad2408c0db023e3a9c75784ad2695202e29b8dc0852f1c1438684350cca139414b47e780b63a4c73c868b1de11f960fb8e931d161f1e3478e828d170dc498544e59e0a18e476e42979dba3a0c1b88cd48367036c3ae82f509ca20ac17a80db0eba0a5c0d9882b05ea036c3bd87c70d16085c3f280690c6e5132345c2f50d161b323f2c2f50d9a1b4431481b3105608c406d805b0e221c1410b80690c6e514419081ab0baa0e349338e9905d24f3a3e3c2f50d9a) (q (ReplayFast.packedGroup 6 0x1d743ad8e211dea3bec76e8e8300c603a41b880cb010226144bd8219897e11fc4b941b383660acc9f983ab25f610d41b780e900ca05c41da8f1d1d724ffc2d78ed30d1e032c950821916ca072c72543b5a5f610d49f992c9075a0ed4a068ee71d7e4bbc02f8be1283a4b2c3439433017e08640688e50876b0eb497d843501d2019476494091346032c95082191672072c72d43ab8e0a1c34332836f01d20ed41d58f1c876b1c143868665075a0ed47738f3b1e9e18e468a43ef863e032a1dac3ad0e0a1c3433283b50bbe151413f83ef0d1e34446ff8ee50c563bba1f7cf451ebe115c7b243b5875a4fa411a8f6287573b8478d85af0c721a3c2548d11035e4a845b6436f80721c343828e1f1c4a38ac71a83ad0d1e342490292fb0cca0dcc71442b7876a2002159c82b05ea019401c875d0eb60acc08f8ea51c2e3a9c74a80e9042e032c97d80810ef617ec75584bf08fe179c4ee42b390560bd40d981712592085c36892fb0c520acc7768f4b1d8a3d4402f8215098a037c93c42b390561d7497d85fb086a0bd40328039056648149ff85b101d20eb47a38ebf287a032a159c82b0eba4bec2fd82f500ca00e468683ad1c4a3c7c75c80e90bce286c06542939e3e037c75c42358b625072118c0391c36037c71641b382e200e47108efb1dba017c0d98f0509a208c497d85df1df214b420584e5087a203c42482790f9e1b0c7664231807238840748e9b1df63bd40328f010b6228ac15b421981d24a8418c8be2836720ac77e82f5007238840748e9b1df601943ae8eb51c12032c2fd8f010b624e020b8c17105ca0b8c77041718a663bd206dc3670baa0cd42d883691dd902d63fa86c88073036c01c92c5016a00e41b780da816b00e406d82fd07d60dec31880b481b706cc04382b30366021c01c80db02e23a6c17c942a82e305c406d8e9d1d3200e402180b5016202e41d58038836706cc0b88039008600e49338301035106ce0b880b5016202e401c80db00b63a6474e81b3010a49dc17c82ad055e0f9c1f5820f0edd06ce06d80b5016202e401c883b07563a6a0b8c0b5017200e406d87110e0a0bcc0b883eb0712499c74a81ef1d564bec7518217277e27b205ac1b3016905c6910803901b61c4438282f307d612b41c4926710223a8a05ac03901b6047c05a936305fa0f9c1f583ed06ce0dec10c8231289205c4041929d038a32a40e380f11056206c3478328843300e405a82fd26c608d4962821900720f9c06d811f10763a6c16d829905263a7436694390656245211ac039016a0bf41f38235080600e41b7c2fd043108d601c80b505fa0fac1bd836726c6036c752883b259239ec0bd82351d3a4b9c2668aa31d4508d601c83eb06ce0f9c1f680db00b620ac74a8ea7098a02fc3c68791111621f43dc87a1041605642f085e7243102d601c87110e0a02d40b89267195206b61c4937882e3035c06d8e94816b00e4388870502e20b641f580b524ce0e2205ac039016a036c7528e9905ba0b8c1758e9d1d363abc16282c724ee20ac74a8e971c760abc753818900764e8c24c83ee82e300e40b8935524ce06a401c417182e200e41e680db1d3a3a9474c81ad09a251020d6c0db1d4a01fc01c805b017e4cc43c8883b1d3621f418087cb0c6a0faa0b8c03901b6016c388870505e60fac1b3838924ce3a9474c8e9500fe05c405f878b26de28720b8c78d0f22222c43e877d0f9618ca01cc0db00723a7c04181c5005e336406d803906823a7c04181c501fa39ac0b881ad19524d5c08f807f046a3b849b18ef5091e1a3c2d783a706de016c93543a7899a2a8c78d423581b600e41a0823506df07ac75c4235835a00e478380db06823a7c04181c501fa39ac0b88ca9046a1df4445879d0f1a0b7403f80f100b602fc0aa84cf0a5a177c7924039836600e2159c1c5005e124a0d9d22101b64a14017840f24d23a842278ea28073036c08f82b306de4d8c41d92670fca0acc1b793631076020c0e280fd035a32a493380db023e0a5c9c781b300b601ac1d38bdd1e763a2c7388efb007205c403e9297017e2f847a585df08024e142a083f5033a2b0a1d3c2b306de4d8c41d8083038a03f40d68ca924ce036c08f8297271e016c035807f07b60e9c05f931d099e13442408e791ec605c42ef854108023b240ce83f5156d0e9e06d811f26c60f6c02d878d11161df41d3868f08f6399a1d3c78d11161df402d847b1cf10dbe0d982b3035a4f1c1b792671a1606b415981b3278e0dbc04181c501fa32a49338dfb05664f1c0d681b306de499c3888705071a036c08f8491074e102426884810b9d0e9e3bf807f0106071407e80f11952499c02d80bf0f1a1e44445887d0efa1e843f385ad0ba24e4474083a71cc9174603f805b017e1e4443e87cb0f1a222c3ee8787055e036c08f831324e21adc9d4927904ae11fc002821106e2025c73f82c91c7116b602d8e851cd21a2c76f44918106071407e80f1005e00849338b7919f10dbe06d8eaf10763a747528ea31d3201fc268836f03ee06ac97d8e7a86df036404280db023e016c05f878d0f221e4c445887d10ca1df43e5884706de39ec1b8886104a61adc107868c86df036406d836f01f6397c11a81811d290dbe034808501b6016c1b793a300da3a5c01a803d043a00cc2068ea086df036c97d8eab00d205b40b3852d0a92) (ReplayFast.packedGroup 6 0x18c07583ad07ea03744ca8ceb19ce12042d880bf1dda1e342ed888b0bc21ee4104820b0392072c0b68e651c8a013c03a430d8116100406a931903e601ec02f84930bb6177c2f085f5053a0c341d68215095a1d9c2998ec307e233ac23f8ce3096a139c75d86c708c6112c76386451d7914ce02f83f501ba33ac23f848119c6139ca1186c6895b022c06a805f09264c6420085df0bb6178414e830d075a17d475b8f110ece0fcc675847f19c612d42738f090d8e118c22593ca861b176c2fa85e108024c647798eb51dfe0fd406e8767061a33ac23f848119c64ba425a8ef908963bda186c1f300f61c4438281af04121efc4328793017e12049a787f925f60e3214ec52d00be07cc03d875d0eb60b4c0f18533075a08542d684ad061a390415a80d3175a0a742409304861b173c1d684ad0eba078c1fa80dd27ae33ac59982b5061a120499b804b0daa38e40c991fc8b9f00e470d942f1c1516b61d68eb71c92072c1f98b328a6707cc03d8ef31c8e3ad40e580d307ea13961048b4b168a1efc2408b9c89531e4c05f449380be022c200931903e601ec22084a9075a13943b385b11d8a0fd406e8ceb090202fc3c988651006124a272c47b1e2512a604484d9282a1d9a220c75d0eb60b4c0f18441075a12a425685b11d8a50bc72b44ad99ce2eac1fa82b51c8112a675b8e491e26072c2d88b3888833bcc7238eb51e02072c1fa85b11689094601c8e211c46386c90283ad04a10eae23d8eec81ab110476e83ad01163b7c06a80630eba10040578eb301c6011c1fa8ce70b620eac776449386d24e82248c4c523e911ee2d887668883022c06a806326321d7420080af01c6011c1b783ab8bb6177c2ff83738b2a01d21b7c0e300be07cc03d81ab075a08541b7878f111a1eac3ea829d055e2f8c0d981c7037206d407b940a86df0a847878ec11ea203749bf42a1898a02fc07092f68367038c6e741ab8eba17ec7798eb51e023bf41fa85b10bce3522057c08b08021d7438887050eb612fc0f181ab0bb6177c2ff8545071a02ba0d5c75b05a61d742fd81b3075a06ac2d88b3919ea341c6738bab0122080472041b38eba17ec7798e471d6a3c0477e849907ea179c69140d5a63207cc03d80391c3e38b47108e2300be038426280bf0f26219440183ad03e600e43ae8e1b01aa0fd42ed85df274217fc1b885451c29036e13f82790e1a1d6c31040af8eba1d6c25f81e303660eb405782a106e23ba475980db1c890a8673e8e8d01b638e20d9cefd1d6a3b747238e830932072c1b88b248357395c7628f5101b7072c24c8b3481ab1d742fd8039240a38c47168e1b0bce341a057cc7f18f611fc63c408b8072022c04282ef055a008c05782b31c2d02be045808505de0ab40118039015e0acc71240af80f606cc045808505de0ab401182a9055e0b1c162828d0e221c143ad81f301aa10d431b8219015e036c1c683ab04fe1bc40d58f4d1dce3d3c7a386d70c5a37b20d5c75b0de21d7425f81ab05420dbc1b983711bb23ba436b8eee86df0dbc66d86b719bd0a86778837105410eae386870507550a867ac82a12812126464b40af807202bc71540db8116021417782ad0046035431b802d058e1d743888705070a05940c981e507fe4cdc06d8b30815f00e471a84d11c3e017c057436f997a334423f8c9a81ab01ec0f981b3263a4994045808505de0ab401182a9055e0b1c162821901aa0ace07480ca843303b406541b38116021417782ad0046514436641ab8eb61d7425f940b1d1a38e424c8d7681ab00e471580af8072387c7168e1d1c160ba4020849901aa025e98a809681171c34382808b015e4fcc0f981f10f863c747708ef50b5e3a1c97d868f0cca3c6c254863903623442057c1b31d3e07dc0d580af1cf506ce0f981f10f863a1c057d2fb042d022e0b892c90e221c140d9838d04324fcc15980af01163c7477085af1d0e1a3c1b680f700be10d465f93ff0bbe14b4941815a81171c44382838d075a022c7738e8b06e23202045c7110e0a0e340b883ad06de03a404583b586d211021b9c5b128160dc4776408b875a259c4b48c7b18fe12042d883db0d1e120c07b8ef11ec608542ef852d0daa056c3d187a110ca21f43b687d90f5a004c14e81b5006a022c15781c7014a396a057c2b304321c4438281b3071a1c3433280af1e3a3b8478d85af1d0e18e43478be6815f1c1410c870d0cca0acc9f9871103660e341d683731dce3a2c7a780af06e231f21b9c2b304324fcc388870503660e341d6836f076a1c14386866506e611061b58e8086e70dc47448e9307b60dca1dac7050e1a199463f8c7d0d1e3bc47a2862f04fe3d921b7c0391c3e3854a008e34856708649f987110e0a06cc1c681710072388477a8edd1d06017c07b8371056610d41b785df0a5a056c3d188650f9a09e4766821104a50eae13f865c86df4ff466242b38e1a1c1477c866509ca335210cc7110e0a06cc1c680390eba1d6c17a882b0566047c74f8ea51c2e3a6473d8ea700c603a41b880cb010208643bd42b3905606cc3ae82b3042e01a421a836f0bb620642ef436f90560bd43888705071a1d743ad836f01d2032c04084bf07563c749ff8f1f25da392a1d5c3ad12d2268c4d48999281611fc1b88ee686df1c44382838d0072387c70a8e25240a1102159c82b05ea1c44382838d0072))) (q (ReplayFast.packedGroup 6 0x25c1a08e251e3a3b8475c81eb00fe09e413f8ed11e4e0db41088171051a1dfc177888f064e034405a93c70b5e1e64316927882e301fc77081711dea1dd434787cf0b5e212441587951e3e0a4c9d940db857a175204bc02324ce1c44382838d01b6025a0e1c04901061d740e142c787e61fc2162ce811cfa0fcc1b48c77052a2e5215ec47f057a0dac65042bd9d0239f41f98369190508c602e805f1d01025e0d3811f24ce020c01c8e1f1c56386c70a805f05d201fc0f68371011638d4268868f1c421dfc16282c7055e387470580d10082025c23f8cc4811701fc02f803905ea20ac7168231098a02fc3c8887d0f96022c12c820f042a0ab4710408b85ea4e62011c0390eb6008c9b1808b1d3e385c74d82bd1d3a09bc1fe8e9705a20fc41588bc2857b022c011803904e6385a10ec2f10c8e4dda045c02326c64b24045821d1e3a3bd415e85af0d1e16bc9b18ef51e0e00e4712875b04ee09bc3798f271da20b4436c82b117f10af67838eb901ba07a401c8e2526c6123c17f8aa3074e3c6c03086cd0da609bc9e9421d811610040119363043a3c3475f8efb07ea4f9211ac15d02190876011808b08020874386875b04ee09bc310421da6c600e47108e231c360dcc1d6821d07ea0bfc5518ceb19ce1a143668e2908fe1b9c6718e33096a1134713408b804600e411a80230072022c15e802304e64d8c01c8e35281a388215ec02305e21b343748aa3105609cc14ec0391c5a38a42298e32846b09cc712408b84e638aa011c0231d32022c74f8e9d0e221c141fe8234852f12049e24251809a47f2011c0231dc2022c78382dd00be3c7403d8eb903d2037412885af0f3202fc3c6888b0f721f7414b83f9062a1b6c2ed85e11c0e063410542979d7207a403d8f0701ba3b8402f82dd0f3202fc3c6888b0fba16bc2008f1d0072389479285b1052e09f4768821107f249e418a86b71a950a5e2d78f070eb61bcc79386d91bb109467838eb901ba07a42008ee105ba017c03d83f906063c9414b8251017e133478d829d042a1bd214ec0391c4a3c7c07582dd00be0a7436982bc84a3037416e878d11161f7418a86d304a21b3417d8ef4852f3c1c75c80dd05421e343c8888b10fa1f74406829706290c0e03d84cf0b6249c44dd8ce71a960abc14a91f31de90b2617d86d0857b03740f480391c4a176c2ef92fb0bc2381c2968e8701ee05e40aa879d11161ee43ee82070626071c0e582af17c6392a14ec4d903d2017c36385db0c52381c2ef92fb04aa14b474387cf01ee05e442487a502a909463c8887d0f96094214bc4c50da61b743638f270c5219142ef8f1b0a5a4c32128c2dd00be1b4c36386290ee508d61c283f106d2325206ac3f1192902be3478f628047022c2008023263207cc03d8039015e38ac7738f0d1e9e3afc02f83f501ba03547a582350bb60a743df88650f261f8c05f86b9271508d675f875d1ca2078c11a40d5807238ac0318ebf03e601ec3ae8be1017e3544677878d035e222c5a887b925f2078c10280e325f902be0458401004602bc06a8251052e0af41f88eb30e221c1416492fb071a39f41b88c9485933b24759870d0e0a19941818ebc857b4c640f9807b00720fd406e82bd1de2387c96385db053a1efc4328793017e017493292fb1d010af606e83f503e601ec02f82bd09a202fc3c6888b0f720b2414e85da859307cc03d80dd00be134405f879110fa203401c85df0a5a1b5470a92fb261e38a215ec05f01ba0fd40f9807b007238d42ed85df0a5a0a743de87bf10fa21943d08793017e13349e680f716e10a762f080e3008e018c97e820a852f171c98c81f300f61d740f185db0bbe178429682971d663b249c28e4100be034c05f86d50f2239f443e92fb101a4c3c75e429783e601ec1fa80dd052e39140e588f109c90a5e0f9807b00be13940e58e5b09a21b5405f8e390f224c9c43e840b0c72203421e4251811610040118251053a0a5c1d580e3008e0b243b381f300f6037402f931909a202fc3c6888b0fba1ee423d83f500c616cc15e807502da082c9c585e1061b1b4c27a42bd89a2017c0f9807b1ea21b6c15e43038c723572164c47b1ec50a7601c8e1b240a4f12128c4010eba078c128829788f63b12128c3f508f608d472b40d5a63207cc01c875d1c463b7c75b84091e2e017c23d8f1301aa011c07185db0bbe14b418685ff04a20a5c97d8e8526fa03dc94a815a852f1c143878f0b0aba18e4989930703550946042820f04220aac1648ece8357017ca2b40d580be07cc03d8e4901a202fc3c8887d101a177c29686d51d0a4bec98840af81161004011830301aa087403180af010212b2057c08b0046100406a875d0eb60b4c0f18251092606ac0458401263202bc2ed85df0bc20a72128ceb527ba391a11ac1cb16a1087601c8e351c42386c34783ad282d06ae045840103560cd4220825126320dbc11a8eec81ab0a5c9b28d188047022c06a875b010a0bec15482ad043a0b5c01182af051a101498c81f300f614cc25680391c3e386c3b5805f07ea49c2299c0391c4612b607180ca89273acca178e4486e71d6c16980391c42173c711433589260eaa0d5c08b08023b7424981aa81ab022c388870501aa3c3477d83ad070a0ff419a83f118ed0c36031837281ab0354045931903e601ec01c8401061a387c76e8edf1d66) (q (ReplayFast.packedGroup 6 0x4b8a3c6c05f24f11e2e02f88608c7f01a431f477b80ae48223bac04925691dce16f938a8ee30184996476f8cce487a3b6c06904311dae0f5939c8ed307ac9cd476785c6315a3b2c46b242d01b602d806c8d2f1d3434b46998e9a1a6234ac74d0d291a4e3a68692836b01ec0da425380be094a14fc07d053d06de03d81b6837701ec0dd409380f2024a21ec061087906e603d81b884b3017c12c425580be095212bc05f04ad056e02e815a82ab01740aa415780ba055a0acc05d02b1054e02e8152890b01fc242448980fe122204ac0790129026603c80988eb313848ef435b8e3e0d6a288c71d0a21145638e85148a271c74289450f8e3a143a151c07d0545122e03f848a87631d441d845b98e9e16e22dbc74f0b6d0ede3a883b687671d441d9450d8e3a14323a5c88510f11c0e4428838891f224c24746f591262082009c87d00251b5643e87f28d9321f43cd46c391164f6a35fc8090ff91ae640487ee8d2320243db468d90a62142345c85310811a2642988308d0f214c412468590a6205a31bc8530f6918d6439885e8c6721cc42b463190e6208a2eac8731029174644e88588b9f227442a45b3900e21a22d7c84910cd16b642487f68a6721243e244e590ca211a256c8650f7d111e44684468927226c3ac449191321d62247c8910eb1120e44b875888f721ec38140138ed2004a223c7650025076e06b805b03b511161d681f305ca0f5a221c05f1e69110607b805d257510262e19240880b1d3c9a943db8e6249721dac085245d0a9604282a4815b020405640a9810202a21d5c0671b7109ae033826a855b021415642a7810a0a9a154c08505510aae04282aa874f01a4221416580ca05920b4c06502d105ae032816a814f020405340a581020292055c0810155059e0328166837f020c0df41bd810606f21c6c0690889011623b804486e71054909436f80ce47821a8c0391c610d0601c8e2e866b00e47164329807238aa181c0391c510b4e01c8e22858f00e471042c58072385215ec0391c210ade01c8e16854300e4712429d807238ca14bc04701c64ad2149c301019508c63e9829e842f1abc3b041dba6c201b20e2c8730fb5070e0e181cb0392405a0e1d045039a428a0d9c2df01ba0fd418741ad86d2025a0b8d2df0fa9036e010802f088503560348446817f212440240af81b24ec204bc2e900be07cc15b93a081170db4948404580461c44382804524ce06b2022c02305e60fac01182f307ce025c022875d015e078c045811f1bae34640d78b74815f1c14388838903664abc011408b80461c14388838925320bcc3ae870d0eb6078c04592fb042e199419493f30d1e3b7475a8e471df2072c31c890116c6086423f84bf16a5022e3ae802305e60f9c3ad808b1d2a3aac74d93f31c7620ac25f8ea70bf6179c24c8cf7052a0c8c5e3408b80460bcc1f380bf01163ad434793a50651022e3ae81e3011616c447f89a30396391c14a83231241022e78080af0116395a05fc023008a03a494c82f3019502d6403881e808b008c17983e7008a025e1919276808b008c17983e725320d9c02280970102515204bc0230072386c70b82f30eba1d6c0f18e0b0396240c10c8e2d097e12645aa40458072388470b8e1b03d21d74022868f010238d40f18e0b01171b340e5832b255a2392022c0391c3e3884171868f011638d2011c045012e3c341fe87110e0a008c93383871d164e2406a8f1c80eb0bfc065404580fe008c0d387110e0a499c1c3811f012e0ff40ed804506823ae4783805d03d601d4770936304de123c77a8ed10d1e0ac42d783a725ad01d61fc81a7068207ac02e807f023e0db416e8c8918ee120496b82af052a1dfc77a40458046025c0ed807f034e1c443829267070e047c1fe85d5090201149b1826f091e01d493481f7091e069c388870524ce0e1c08f83fd01e203f405f80b51d6239841f8836b0fe102d60fb805d06d602d205fc1f71d6e3b3c734836b058d01d603f92671cfa3a1414b83f50525011601187110e0a499c1c3809707fa076c022827d00e902d606e83f524e202fc63b8791052a21f473387a1016901d693381a7023e036c98c83b50462175424081c300c6020c3ae870d0eb64a740e280f101fa079c07180a30efe187c25a807502da0a740fb815325aa05c214ec2c51d05011620092670e221c141c6807f034e047c2ea84810906499c1189319052e020c0e280f101fa0a747598eb11cc20dc4108804504a6004c3b887ce853b020c0e280fd253a071c0fb931924ce08c414e80dd07ea02fc938878d055e222c3bf87b9040a05bc73182b11ccd0a761188edf1cd23b3c9be8211252a02d214bd2671cfa3a1473f81ed01ba0fd493882af05621dfc74141db80fe069c08f9267007238947118e1505be01740fb84010ed6386c0ed83f50efe0abc14b927085274d8c03089c51d122a8c1ed41dba4ce00e4711876b1c2a386c0fb83f503b63844079816f0072499c70a805d00fe4a740e382050f7a1efc43e88650f421e4c0aa80bf0a5a133c2ef8e3083b700e47108e230eb6076c70582d3056a2f0a10ec0dd00fe12442f48a7d0f1905c603f82a1017e3c3c06e8ec0816b03cc0b78152812f008c0d3809706a209cc04b9363007238ac71080b50d1e38d2057c0af1e0102d6551882b043a0a7204bc02324ce08c40d3811f0072) (ReplayFast.packedGroup 6 0x8ec16a409b9c06031c1f18e1f013623b41df871b0ea212441e8868b0d12380c06780c707c6387c04d88ed12de389401381650102020c0878195027225dc1e985bd1c2e25cc0d784fb0b72046481843d39c5225fc100912e87a3020404183a99c12382a08cc49b0a25033e04d8e03004e05940b580c70102020c2db8595032a25ec71a83e3019e04641d481af1c15046604188ed12de25fc0d782012219033e71a897b004e05942db8197032a05ac2c885950a8a026c701816d010e020403b808313823904476889f12ee25bc0d7820107a20f4c842902b2222445c7d48119099e033c9354e419c3e38d606383eb07fd25ee01381650b6e06544bd45b78b6e38d44bdc97b072627b44a84e099c12427c0e690409c6b38d470f89929c770f3c4e94e35804e05ac2db89a70136380c0b28e411c7606bc7218e349c7738ec0d24e438afe281a705ce0b221939064768977035e15fc71ac081010638d48494e3b872623a41b28e3984f2100a71ad115039e40e22dbc0c707d616da719c6671c63090c14349858d422612717c4f5097d16de0438023004e05943b083ff0d3616dc09c8e248b6f385c087871b0136380c3a88e1f11da25dc4b783bf035e13ec24886370d1607542db82010b8e17e44bf4e1f872e274a70bc97b072e26ea1d4c39711e5026e70f871b004e059470b816b247e380c063801f0102020c04d8e2703be043c0988e2f12ee25fc4b9897b09f615ec287868907522612717c71b072625244a1895312a213ec2bd850f0d12255c1d4c751010e0214041869f08fe45bc88e83a9092138b64fa857b143538ae3af81e29c5325dc2bd897e9c4f020404185bf03c53896712896f073a24e2712c397072625024e0c9c1079e25fa711c98d139a38861c7895e9c3f380c01381651c2e05ac91f87510102020c0ef813116a62634501895f067e1c741dd838f139a0ffc20183cd064624b41158a4e9c3b1de42874e1b871e24ea70bc081010606540ef4e15839e072481b4e03818e0fac7014897912e2252708cb550a19380e1ff8e029c17422c0e790309c1307240e590109c0f07348244e03804e05940b58e03248e26ba701c997072e25a23e7c16109fe148c8ff855c84571a8414a87ce845308a411587189c0301f416d84869bff13442058639087937f607b8d069bf701fc26786c29b9f0ba40fd93169b9b04d41b245e38bc6174a6dcc6ef09e535de24c84972025348e3bb888682fb406c0be90029a3301540a44d178cae09aa688c1f101ee06d2686c68d0921342e04282f90195342607980f72009341e02e939299fb01640194cf98c1e33de39b871882e30b6c1878171268933d631286af0d6202b2677c10302d533662a0838c99a30b3407280a8997f171405181e6997b307c1e38bb09953167c3a44c978bf217f42de84f2990316ec5d54b37966e0f146724c7f86d6438a63ec4f90aca143a63dd2630e9131e6191840298af16ec3b04be78b76148a5f2c7331109053607e81bc828f053400c814697c709241af4be18e26187a5eec415074d2f1e3588760975717fc201880507fd2e7635486f896f3120c3bb86e496e3039c0544b6d881e10ca5b2c67d0e912d8e38a862496ab1a242484b538e621d125a2c3110a192ce61248362956f09241b24697885614a22e8c6a126a2174434b4aa385060bfc3684a7d8e72158253bc739070d287619886f2941b13fc29349ed84860d924e2c6210e1a1d82208c7130c42187c02c84110865269e27f8524934310ac31249958e7205841c349678c6e1242478c60b0c3d213642685ea913b1ce40b085910ab5226e3068032913301ec03f85b909f620f444bc82d0a1d224e09e8528904b183441248918ba24d42447c31b289d223635487609117046c0eb432b8656100a442c67d0e8521f61db8e050f6121ee636873e90f30cf41db4873903a2172434c4ed019516e627d85b890cf0be41f5486580be203c984927f262e2186004825490bf01fc26886c28137171404d80cb10b302040f1447b8c6611ea3f7c2050fde024a42bc053014d0f7e1d683de90ab50fc942840f240d1e1e960878690a70b7c1fa8487017e0f5a428c5bf03cd212602380a6908f040c0de48418d66130241dc0c50d9920e61b5815290630cdc3748286905704240de48258c1600ca329c16502d615140d243af8562084c1d7464d8c9a194c38c48238b861d82410c419082e1c6240fc7a10865206e0a488198b86078a40bc4ff0a4520561a1835e9023171410b480d873a271a405d2c114ed20261b4844283b70fb40ed46ed8dda1d82403c5c10ec12016179821890071aac8fb4801828a053407f835e8ffb03a495a47f981f605aa3fbc05908651fd603282928fe718a41d347f182ce00bc90947ef94761eea3e7c7cf07611f9e20692128fcb0b7431686d90d791f6e94982568fb3154c1c64207a5fe081a3eac6af24191f4e2a992128f9f38149a847cb881a150490947c7881a10ca3e2c2dd0c5a1b6490e82548f8714dc0ad47bf86021b3a3dbc40d01a91ed607d8164875f0b6c1d7829e8f5b0db4221929308811eae1f683e28f47039c25a80a8846301f4158821304611e8620984110e311e76036928f08811e6e34384908f3313ec211850c8f2b012c95a4793a64a110a1c5c17508810e0e1c1870b07151e4606e92aa84630b6c118478f80f2)))) (q (q (ReplayFast.packedGroup 6 0x1ac449842c18e9a1c7c03f807d078e174403f807900fa47bc16086db090618c425049eb8d5e27aa7a3c67b24693d161b68f369e871c543304f4184ae4a340364f3f8e2e0e223fcc1690ff2069279ec0e701553cee15881b29e730bec3654f378422094a73ec2151cf93cd602a814a966f2cdc1dc83bf16853cce1d0839d150d3c1e1e483cb171d381e7838e0722293cc62dd85249dcf1ca43928dee830f061c7bb4ed988aa3c023b7ced90edd1d9676c8ffd0eca3ffa76ccee71db13cbe08592689e5b4a4c0ac4f2b84220ba4129484981c62122793c04901f6064c0a24f258e321e84308c61100653c7e5548a9907262bd278ec645074d3c6e11183b49e330ba41b4878a901707c40ba880b07153c5e0c480d700d93b7e2df8ede9e2b086c13540a580a60292504cf8f02f641fa4fbc04d256927be50489f70ade27ba504c57b0ad22822746c6391d193bd60328ef5089e115487b4f138b8214a2788c4fb0a1913de27b8560968b220427d8b449e1f08447494d0d9a1a17c2786c1c703793c2e2fa85d69e1317dc3b047ef81a21fba783c1cf039240e2782c06500d2176c2ac4f0383f214dc0aa4f019e02118423391ba9e03469423691a88cc707dc3314eff839e034404a4efd807e07340904ee1804a00542dd8ee09df7187c77cc7130a513bde7db8fbb08923ee277ac06500c63e74779c4491f453b562298ed49de3008400a814b0b36050a777c3710ed1081e0ba820700d93bb635784f28a230c442884eeb80d2019438987070ac11de63bc873e8d0b1a142384ee98e2e1c2c2b04ee788b2115422d91cc9dcb08543c64a4985c62922771c4b30d5213ca3e7c7390f9d3b862de84329dbf1ab43b04045808a0ca276ecff709363dc276dc025002a1abc2194ed99db211ac23691be9db346dc23791ba9daf186c7be4ed5889a3f92769c6090c413b4638987070ab91a1634288888cc70ba49ad465f8cc61c1c32f4ec9a00e07ac8014ec7801610f26fecdfd221e07348214dfd839e072481949e58ec21abc35489e48d2f13fc2e08696930307c46fe497d9d9225f21a8c3510d021d0c4c08ec69d9f1aa430f4ecd89f214e2765c0691d96115423090b09d9701a40318f8908923e1a75bc06500c63ada764c4e3130d3b1e03480631d8a47042368ff09d8b115422990009d873fc40bd90fc9d831cc43a14ebf822e145275ec4f90a193aee3998ea09d631cc474ac06900ca13fc2ae49818e6217721a8c3510e8a0d4475d80c30e5e1ccc3a4868309ea3ac474a89809d772d4c2ee454382fe3e5a1a8c54306a13ade7568eb703063ae60bb8f769d6f019475680631d673e5c0b98f7a9d5b06240c2817b20e93a5e12c929302b5150e2ee854314fd0d46756806306a23a5c0618eb309e2201c75ac0c309ea1aac2784eb380ca018c7594ead9d2e05b42d187310e86030c7568e9e9d67440c0bd8ffa9d6318a406480c300d2019c27a86cf22b646e431c91d29d2f1a0474b4ead8cfa13d274ac06700ca3a5274bc8df0b2e16742b1884b246a3ab474b89809d5b165c2ee8ead0e861cbc521843b142d3ab6034806700ca43f41b6915690971ccc3a1453b909614ea473c175030241f2456c8e711593aae469843b11893aa635882491d4f2d8c1af4ea180ce01941a183889d3f01940318e9f1f4605dc7dd4e9f831205ec86c4e9792fa25e474b89749d3b18243304e9789f214e42f5884b906a212a74ad15b06da440a749c2dd0f19022e0bd808a9d2315240cb81669d1f0844746c2eb04a93a2e00e8025005600c48f2852694cf29c4533839d14c93a2617e8f329d0f03143684e85881e1232741c1ed07e64a9a0ddc5b103753a060f880f702b539fe07f801b068a050a73ec2e304b11d9e0fb815a861718e403f868f042a1e3412a87670fa20c2c2d986bc9cf70e74627483f8c6a20fa456c8a31182046c45648e79cf6239c08b88f89cf7045408989449cf31c8c39f4e7789fe1ce438c4e718b7e17ea737c3cb1cdd2db6310861f00b22db2737c6a70122120c31884a49cd71ce42ab479b868e04b41b147598f361d62734c6b70c061a4a733c0530159399604080850d620462731c59d0e893986040808303bd1f5604380810fa915ae08a856a9cbf45241b690e69cbb170410b4e5b879a08aa72cc4df0dbd395e72b9027092e408a72bc499093643da72acd0d0bd9392e5aa8e029c93164c5a94e0b8b7a382a50dcc57143538263538e089033020404188189c8b04e44f64e438e2a0d7a705c6ab1c15390634f89269c7708fc1674e298b7616344d34e1f85720ac482e4e17a0960ad48a04e0b810e020427384be92df02144b78e0b0396073484d4e0b92de0204042900d039240f2704c6a113c5380e2be89c189f6143a2b5c4f90ad6143a4c2c29508fe459487483712295206e0408027002e020c40d81de92f719f43a3463d8c7a1c6204dc09b004e05940b5897b0b2e29824bdc02702d6026c4bd497f89061ddc36f487190e2120a4bdcb5314c1026e701809b079a0ffc476497386620ff24b7c081010a020c8179109039e4222476ce3b1325227e30487188dc7224434a422b8ea20ef4115409b9c6a026a345c4830eee1b8a2dbc69d0d46278a1e9c90f0d42255a1e8c3d1149a1a9449343d18d3a1a8449540cf8ea208aa04dc0cf0ebe02040428e1f1c4a026c4c289130233) (q (ReplayFast.packedGroup 6 0x1c9c3918ca6a61b183411b8624a61716146d053078af23332982c5851a6131066208c630af2311a620c5850afe3102981c57f19494bee572857915a12a1654d8a849c5f020404380c11c5d4be627c8e109b1f363c2bc858525f1363e6c7857f25f54c060f08cef033d363e6c785731b3d4bf6032806303414bee2b38dbaa5f315b46c952f78e4e1c8c66a52f58e36123a426c4050b92213234ac6030d6e1a52979ca97182e0e5461852958a464a5429452ef8cc2196c976c2630d994bae62e85c918a53bae2ed8eeaa5d330cc1e18b90986f1a9c61b4ad58b1615cc56a41e5810602040f252df8c1a08b254dd2df07da2a6c1c7839b154d4b7e54d92df192537563a7874d1ba94b8e3a7874d1a954b7e1c88ac0a5b74a1426052d3a5a62a7c1cd8c8aa5ab0bbc15352d3871e0e4455c52a187824a82874c393131d300635490e897f32fe4350869d18014b363339234a5970e7c78f52c987820f1c5e14bcb97961a7c350869d17994b1e26e85850bd52ff65fe86a10d3a2ffa5fdcbfb0d3e1a845e74bfb97f61a9c6c152c38d421a745cf52bd8266079a95dc73704ca182433a865c97d71a743508beaa573439c1c9839d19154ade9098660a22f445c60152b387263312957c393199d4ab617f86cca42f1d3c6eb4df38cf6482a6c0c74f242d2ff66f886a517f52fe65fe8df297972f2c6c086a717f12ff63528bfca55707fc72a4bcb8d461a945e552a78e4649e255ec39f15794a861e38bb8a533333c1c78d5895bf353c1cd8adea52f0f1c5845295826616a2946c3c1078e2f02873d0e71aad330e6618d4ea5130e845495287970e0f0c6144cb1872e32c2757ceaf18652a6e1ce8393073e2a6a941c4dd0bd549f60998efaa4f31c6c43d527788d2118c22b91a4a4df0e4464f4c818b363202932c3931931498e30682370c41497635486090ce2187a927c7231afd490639a8718a45f0e64602441d8d521072915c32705ad36d627c8db4a21b443457b83c31621487e1e083c9078e2bf290ec6010c3d486661983a11531485e27d8e10a41b0d4c43b52098af6225a902c1151531107620e848ca3eb3c3c80551f3910e18cc31d489b8c4e1884217889aa3df4da437c51e18cfe1be28efd3750df1474e2cb87310e8d3b0633e8ec092f71cc44bd4e118e3a3842380c70106b50c861908402a2df0e745ca516589ce1bc21f7c33307dd452e10081fd152145261c98caea2830144056511d8e161d0a88bc39d1785445633f86f0a21f1a8434f8b8289470244251510d87960f145c051038122124434384a2883b107420790e98cfe187a845c4330c4940e68008c47211634e2800d0392001439e1c78ccca1c70c9c68950b18e4a351a851c38f193d39ae53e8e6b02c216aa84fc6090ce21882592c39316492d565aa85149a1b1374686509d882a1232845c38f195942261c78b2e99870e3c6615085823622626fcc0c51bf141d61cf8ab8a0bb04ac019504b93d621cc7cb50498e7e409e392872719713d6654c8399183117b62f6922b0e7d272e8138d60912717042168892927b24f47ac89cb072625aa821c02f25092136414884c99cf0eec673504187820eec6764ab3873a0e7c5595039873a0e4c6425037873e0e7455f4c8987263222819cd6907362bd2818c32305ad409e1cd8aeea0470e5c615500198460e5c604496792ce30a2606c39718193fde38287609f7710749f64fa996320f146154d63873a358a7cbc6691cf13e1e38987070aad3df6337873e9ef7182433a865a9ecb0e7469947018e02143a4b3c397181d19ce33986091ec907664b381d89ee3216c43686de9ecb1cbc32d4f638236045c5394f618a0e1c623b7c5610aae057c2d547658ede1d927afcddb1bde372421d85c923791fe63fc81a290f30eec43c4f59873a0e3c4c54f578d6e369a7a8c43b0c753d3e39f872518a53d2e34e8f4a991f0e746474d41873a3502125c42f04961892758c71b0e3a311a60dc3c907822d1a5a1ceb118360efc5884b15962a0f241e08b42962b2c541e28c229e9b138c3724f4b89c62de2101c20314c93c1617d86f29dff42741f8909e9dfb046c10090a69db30314156802d0379305607e814a951330bc60a839718e125d6500839312e92a1654b8a89072e2a1276ac3bb07920f04599487d867a21f40eb4c8f8726323a4aec727183124f649e895d072e24d2758c3c507722c3a757c3971831387e3a68c6e840f035c103430b85b60c2a3c7c0d30f1d202e06b880a93cb06a44f24e179c3e385a6e7c05f1b9d178e26485e28f9f16443e74ea381ba4ada1efc2e507bd02be16e80ae9d3303ac3ba4e6989b23b62720c3bf249d03d607a8efc9b73116c76a41bb83ea06ea68bc0ed1b7120e60fb88388ee703743b9477185ce1dc2528ce291e09292e01f8efe93d71a74734493185fe345a161c07b00fe3a949108ea300fa3a6c9b18e99285a3abc3868705058506a60648065004a4a1403381a900450b061dd82c09253163c75846998d4e390233cc7511365199633c83a6858301ec03e8878838b0b040e286a9149507164b182c10d520712161c6390cca29120e2c71f13d624c4358874d0d3624a4241807f00f201f40e286310c6a0b0c2518699045e108430086030c4619d45224931878e1ac4354892885830b044b145d18e3e1d441dd8482858329444f5869b0582) (ReplayFast.packedGroup 6 0x187a62dc6a90cfe498c2088c5b24ba427c30487c7048a2db4898925907ca008c9c35131886610340158025244a49641f2834d00464ba42d093a707ca45dc8949130a2ef168413c826d0cbe1bac3b2512f9b92159c6d8505fa0be34e2894d12922ee0fe48974c5b8d5219fca0a8a9b18b64ae420e9261a4c24e1c13c826d00894ae6198940e98b71aa433f8c5b27e1259e95c896698b71aa433f8333063e4fda54dc6270c42182c2194a8598b62a6c5425417872e0e7460c54158d5219fc122931928270134145828705e20ccc00a80170195504635484312631503e50e940da7561002468c5850b162342a05c7150e0e0e1aa04c60d046e097411654078cda270aa02c0a903cd500e9c393f08cab195438c451389f6144a012c015004a10caa00c2610da11f1e33f86a9213e182413293fb048a1f1a9ffc3e727514ff69e786f901ce4c829fdc7370cc14c1e9819306a76b10c49da53f98b860794099881a9a33079c0f180fd1a314fde27886d10de136d66da8d68a7cf50fc01150598c1a41629cac0c309e14d3e39c934ea68f048c11a51d19dce4e5218dc2d505ae0c6c156424d849a474282fc5671a8904a60f381e30252417a87bc57f21ed4a2e9458120a2c319b463551438876372289ec4290a0214a2845c6a70d42349a7b0c7351ec1417e0418032a0b31aa48454d0d8d4e3432735c08727cd1dbe38987070c1a39ac2b0809b0edd413e827916120be0ae48a1504fa09e0ac415d9058a09f413c15a913c85a70b4c9a38022a7eb0bbc15453f3852a0ec29f8d3cf1d0e1bca9f6ce87279d4fae02c861e941328240c281731f494fa60818164a6434c840f153e7881e00ca67fc5850afe33fa9f2c48d0c16103c31253e3877a0eec5c853db9b624f6c6f2508b803600c484553df81e605529eec6a90ec21c441af53db9bea362c8878ddaa7b30be415653d7a50a008a20dc41b09194f5638b8360a7a714a4714852b0e121c5c28191e50b36086c0b38388a7831c4c31253038b0a4c0a758c71f1d614eae18086d0a6eb4f046014db59a3a0f3c67045598ac615646c7476f8e0e1c4c3b78db49dd74eac5a24db59dd600ca6cbd3751b6a365a7afc5d91ebd4f3e27886f8a3a308e49dd91d0a79b1cdc9db8718a79710349dd53c98ca6066a56ac58515a94f1e1c493c5820e1c629e1c0c507cd4f066fa82951a3947460948360a383470476291d0a77b1ce47b04e439c8618829ddc345068e00ca9dac42927694ede1a493b6a733019c06493988f47014c3d153b997da15e45ec4835906a14e29dbc34b006549869c386f324c2008a9dac13f27654bee38686209b3f13742f845818b024bec2c38d9ea7671e6c1b183450065443e34f910ea76328d451385c9142d4ebe39c850706961c629d6c5c323ca00cc0958524988331041ce93a4a48b4914985c57f26153d7e7af8de4a75734b42118d3aa75305841c1521982620d92819d3a9243240ca9d4cac31ad20e7c6195219873a48629d3cc41274a0e741c79307a60e32b29d2d3051a7215e46ab53058afe4c12922cdb10af237928bcd2f70e7d2d166b48d5d1a7635445a29250a26349146ac512987e20fcc8944aaf879e2aba56dcae10b922b6a895d12b07e20fe4898512ba2f20fcc89553a1992a0e84554539d89ba3622080c0ff02021c629cdc34b070921062e28840a48b351c6968d511a761724922539389ba4e4a9ccc06507ce0e0a9cbc57f18914e563918dc0a727108c2bc91aca6cb4d9469d5391a1d225829c7c573189d4e362b98d46976f2edc5c250f78ae634ba6c6c57f0ae63632879d0f71f3a1154879538b82ca1572858c73f073a42c29c4c7251b8d48be3938cde950b1cec54283a1245d4e1e2df8760a70b03141f45033a06631d26d9c2890f2a0a0a647c4fb09f236ca616c2f307d1304e6168397073a304a616cc8f18594e061ce8c72a6ff1d346d5537d9a6e0e5c6554f518d6e3d429bdcd3b18920e3c65753778736311a3a2c59f0e894dd627d84fd1b2513a627480caa3cf170c292483f907e479a9b8c39b15c9184639a87190c1e18429b7c57318954da61d08a90a5e7109429452e98e6a3c925dbc39d176d316e54d92f295bf2b7c62d4eaf9d5e0e4c1ce8c94a5934b249745365873a3122873cc751ad20e3c6704cc3998634aa851c73924a532268738c62981b32241ce8c0c991332246134cc3a14630ea43fccc318b520d641a887ea543163c3a35287a5424a1a56ec39115b91d2e19d872d0e954d860d381e09ba71d3c3a68dd2a6bb01a40655357904203528d5c5db0ab5419621191ad23561264832449f89be127a53cc8750bd514ee29d85ea88ef11dc53c468b86120f0c34553538486188a9a7c5050e3121c61848870a6971d0c3a487310b45491621184dd0af2491478848758d1a21d29a4c38f1aa14d0e23f89ea90d70c2437045cf8b9e21aa8f1c4df23c54d0605480e508054cfe3928779244d4cf621192269c07045c7015337871e3512999c6090c454cc6354909ea65f1aa4313510f89f611fc2bc842309ba143424f8c378c6220ba5c5d10f186e2e2a996c4fb23cd4cae00d803108654ca60268284a64f108c927531f8dfa384267bc60919ed485e3a69216a63b15fc6c053198cfe09143135315884e1892989c66f24f14a369468c3107862e3a2c0c58125f54c463529278a61f))) (q (ReplayFast.packedGroup 6 0xdfc30993c6a6a307bc0f59080837f16ec0df52ffa73e0c3a0e9c5bb038e074c4fb81cb056e39ce2598402837f06fc2924e6da5fe01b215bd29d056d12ce3b084b30dd9383e256820a8ddb1bb4543c0ed09e5239e2cd81a48c3b041c0b541d38b7627dc2ff851f11ce1ac44fb85bb0bfe147c2c685990b36074c543842b0c392a1e0e581cf2545239e0e794468c3b2b2c0488a808767115483c41d393ee073c2dd85ff0a3e0af43b085bb0bfe166c28f858d0bf61f2c4fb81cf03a639cc73684551c1d074e1ff83cd0396073c951869b0e36074c9a88e052892239c1d9861d150d0ece19f83b28c3b18741b248e781a2239aa24c0d10726239aa23c2bd0ec14a8e0c48eb928663de2473c1cf0396022442883ed0bc25104a1981bd01e2239c7bb8eb92545510e1538f8091cf073c473845520f205d495148e791ce4a8c83e5441a11a424422a8f78a87b060c75c543ba0e605d47bc4eb99d5a3ae2a1cc429006550d61bd83fa82e3084c1588170a517403c8048231201905be079816e93ef27dc074840282df07ac0b781cf007e4a2c10552a383d64a8c0a9527180fa0b6c158927093ef16ec4fb859b0bfe10aca1a543785b60c52a1ad25909e550661b69418a867040c0b3543180920522a17c41501a950b600580110f194c8e35493229ee318247b8542b852e0a02641d42b19060e74603542b872e0e4c610542982c2068aa01c13906c944769d893b72145144641b84210a212f263338bc9179e2f36121911d06bd2f263339403179219a45e69427848650863548e42a83f098c065540fa77600cc0928360a807090c998866f17994ec6307843f0cc1104e354824324c6480c31083630826015c0928032a6d71c2c1af463b892e1b7a23dc47b0c750d4e27c8352a68b1cc453f46858d0a1cfa991c33126453dc633a862095470cc4998867f15461bca3cbcf470d02212c2a8c36f050512167b88692816b0164735409988161334030807f03e21e5c9b580b5143e28ec2429345035e02622a6c5510a9a08a288dc64b23fd3ece0758063019526c604282f701951f0e0fc87c292d703ac2fa84f092c30c44409490b8d56201a45cc8b907220e6c4b548b991620e3c45c45a5a81e16944b0839f283d169650b940f280620d44b0839f0726043c3928a350e76158c2ee806900ce019403188df131e0e244d883390776509c2d281332842242c9d88a27035e446c7d984551099509e033806310661a2435c888906b61cfc1178667050d50961c88978a847138c74f540fa762503aa0fc8df282f0194031819a8eb31a8c3ac540392c2506c46f839f07222974925898e906b508ca01941f12c2505c50b8a2721d213f439b8a43106a4942a11ca350b0a505aa10c06500c600840de81330335507ea0193b08b4b28d403280630b4a281463e941d821e066aa0dc06500c6068aa0cc36b2299505e52e940327620d42a0ac44f235d503e1a88a5ca8071cc4a018a5ca80b046c28a540392c21ce48744ea18e723a829efc06700ca4c6638a870707113b561a1926c9c3b1a044254a319c3a1cfa500c52d13de28042b28a3096873b545a143df83e60f7a057c36d015d4b460b793de8e8f1cc43a348418146210290fc6a92631443690f910c84971acc12549a18d5e26823a2c7330e89214e02e92d0906307b4429479185ea20c225ec2dd0f2112ee25e875f09753cae1b48f2aa7bf07ac9ef53fd8f9a1e0c036800504a9260603d8980a7f308fc76947478b261d1a9dec24905ad4bee02b8432a5d31aa433f8620a43b166c79852118ea20efc247509f8b3617e26f8c31d07f521de8ef86f086a72254416850f1c220d4c210921d10ed366e2bf85851b35316e62d8df10d46360a62dc69d0d3e361a30bc6a90cfe185c49ec2431c85185e62d909f127a1aa433f8c5b0c2e139c70586f90666484296dc081010e130293ec163074e157291cc73704ca3d7e0b183888c2f316c30b909f20651dbe9db93bc8c2f316c2e2867f0d52185c215927c8c2f316c84f893d0d5219fc30b861f0c161c54389925d24c6316c84f91770b8a4b6c040803302464fe43b7810d02ba057c2d080d51d5e3d7a3b7c1230d5219fc30f917702064bec305925d074e176c3b7461798b6427c30b8a6113a62d161ce89648c2f4ba430b86090e2a1c4c62d842708421aa433f909f1136048c9fc9239021a05745a252398e0e1c5408192390c122d129fcc7070e26158c6c7815f23554d560ae8388a5d3316c2e292e910b3020c42c53219c4a2982974cc5b22ee1aa433f9263084e00cc09185c503c2316c8bb86a90cfe498c21380330246040c97492fb8b42067a974cc5b22ee1aa433f9263084e00cc0848103213e4bec97493bd246229da974c5c507ca008c3b04b45968a505c9748ce0a5f7316c2139284a5731c24385810ca4634d541f351778d5210bc98c509f8b8a19fc354833124621be430f84b52641316e354867f18b608fc193909f0c421c34a014c5b98b610748bb52618c124e9a8bbc6a90cfe49649c3926125f5316e354867f18b6170c8bb9263282244c495c53f791ba27341cd895ea7e30e841ce88aea57324f42e193f900664eb409581e10206042495c8a850b5250149e18a76a573170c95c53a78e6e099495b52e9871e31d295cc1e70336038e07180a8927b4e6449e517786624ff2898c60b0852) (q (ReplayFast.packedGroup 6 0x3886527898d018e02140148e35139a38ec4968e2104d609bc9988a57061226bc1e7829522bd388671a898d0cce0a0c4e682431c4138ee04080851c750f8e0638e3507c53b5e3858f429307031c36880c7005209ac0438fc7010a260c7e4862b147905be04d80c7005209ac04286d102de260c3178a4693073f043478fc882df031c014826b010e3f547d08fc702de0dc44c14eb989fe16342ae4e8984ca198438a83849cff24ac5268295135939ce1d68fd29cdb3fd43168fc49c1b05dc7dc4673810a3f340438feb1fea1a3c52786731479226e357889a9be300c4017834c9a231abc30f485d847648623a5c69f0e9a1c7c27e847f0e9621743494b698b8210ac77c89a095b71d3434f848e95730b54537c0e5014d29b61e5848e94d71df40364a69896a215a51dc26b050127de625839d1a7927be02381a4929f0e744a748e793de284a451cb5b022e2c7244fc31f04c20a2244ecadb15cd18ee35b863b13d5202e19282d68f77137c5bc47818a820dca3b7c10100651cb602780ac8dd31d4493c46c9873a2ae22d8c23f0d620b5a2a6c23f0d62188228cc5c10856148a245c76f006511f6354911488f311c44b08f10887319ac7a8441b83e207a40fa90dc87ab4bfc9d143b389fe038e39c81610ab9011e02380e280a301445b84303a7ae103c01142d389fe2272162ce290b76163415bc0570a450a4635893f8851f1ba479c420d8d5e189a103c5c30a51076e0e781c92059074e1b48c92837f0ba412b41b985f60ab20dac2650505060638e848e82df05bc8aa862b22b105be317862d236903e607c9014807300e4805415581d6484c01580cb07c237c207fd01b2126072c85340f9a142072c8464039a10e072c84c401393ee004c28f80f9012600e2068c3010d99025625687e2812705dc0c4818d1f4900e607c801303a603444fb83ed0bc208343de87bb25b228ec0b78039012603fc04a82d301fe315a090c06108721b0a04ac5bb0a3e17fc076812109e6125404a80030ec20d049b382c5060614c40aa41218bfe1bbc3b083410606115c14e40ff8b76004c28f85ff0eb639ca049c5bb002602240c040398b76004c04480392672078a01cc0930072103400992150a3247fc02b81d30c121c6408080690242050c45393ba8127004c28f81d301f227dc0498e270346229a049c5bb0026147c2fc87e70a5a47fc206921507da17840e980d1041a1eec51d87bd25b203e428c89f72672024c07880ff036a07ac0aa41b5858a227a049c08903c61f9c206921500d2015c0688033036a07ac04941b5881a01a402b803323fe48541628f25034639fa049c52d02aa000c07b8093056e153410f8fad05723eaa0c0c12b24d2078a0b7c5bb0026147c8fd85fe8243004c28f80f913ee068a07cc01313ee16ec28f85ff01f216ec28f8e730bfd03e68fd80231d12011420140f584520a9a009c013030603444fb81d301122144009803f0a1617841f6816f01f2239c714820d0f7a1b2409080f501e2059c0de8f9481f317841f680d1002600fc0e981811cda0832009c9f711ce38a40e985bb002603e42fd85ff0f9600dc0da818903b506d60f481eb288250cc1d9907c81f316ec4fb81d31c52239c00985ff0bf617840da80f91eed06d67c687cb1f12114c7c984c700c2034403c83ed28664dcca20802d01e207a410487bb0f724aa451d86c3036a06e404980411dad06e616c82af0522510a07cc9f703a6239c009808910a203e40dc842b14d106e60448851114e228c7c684df064229ba07cc14f1d71004e4fb88e70112214471481d30bc2004c0d39433037e17d407c935103723ddc7c88537254629aa0dcc03701a20fb410487bd0f023c5a07cd4330fce3e2483c803703d6081a009ce290fce03444fb88e7011221440e9807907da17847bc81e904121ef43dd87b9147603e47c48037012a024c00990bd23f641cc85b4013855e125402d81e90b7617d47c18525217641e420d818b01ee42dc536847d08f2004c361820f051e0b6415390aa81f30fb406881d30bc227dc71488e71ef207a410487bb1476516c954808910a20f541e6872d01f217d47c190c481f338347c891fb09a63e2c20585b1091606dc0dc800301f208ac049472d87aa0fb406881d30bc216ec4fb8e2911ce3de40f482090f7628ec95487bd25b20af40448851006e02540498b690bf216648fd872d10164e7c7c2816701e206da405d08120e641ea396c6a708b6116468880f7101605d43a883bd0ed61cb493c8a7096d338a42ef43d580c20fb406881d30bc227dc71488e71ef207a410487bb25521ee4044885100f22da48418f7f0bea47ec8628459215e430c83f84cd1a22202c1ea86c2a18b3e3c7bb81790a6229aa841d08301ee06dc8fd8f850bea425c7c784571f25425e22c909588b6432a841cf7708b6420a5b4c1d313ee38a44738f79011221447c18f7f23f62da47c2cf8508b63e442d88f8a9f0b43342d890c49f0738a42dd85f50a4a140c0b34f7f87da03440e985e103d208243de878113ee3dfc84a8f909eff01841f680d103d208243dc807909a61b0c84b8f8505be0ba47c182751efd425e1f680d103d208243de8781212b00dc78b50738b6206245364f798fce0af404488511ef2423422c845b2126425c2fa909520e64e7c1ff5073a87641cc29b8a6aa73f05a40b3837b06ee) (ReplayFast.packedGroup 6 0x2b3a480c901127a0e7c1cd8d2a927b30841d08c3a819f0ef419f80ce9267357468a83cf19a924ae5e18ba3079e2ec2493caa9155e2b0a2a1c5431f7a05ec86d4543831e150a492c0d725c1248e78a828a9243235c5694915a76e29da486c6570719241e0c4817b21a924065658a8b073a2ac247fcd77216923de47b90c10936406247bc49d092e405a479d04f01fe44a457e48ef83d614c40ac48e982c21682472c0570295235e7b19205163d232e6578d03079e34ea448cd0519720f3c6a3480d9d5a50f475944ab88aa11247f443d388be46da148c4ab1d09047e7fd845b237101de1e988910d42203200fc11f0d52199c49e801f00ee0a4471248b789fe490200fc291003e031c0158667116e182413293ff274d22de03b8291168a501c03b48ab92860e744da41d583aa2522148d259023d079609f81e4838710846c0411f94561d3c03b871b11560a441e888b7092a047c4ff892b09f6070c4d68907077a3984713810f241228ba45fc9d312760ef448748b78522047c4f3892b116e27241e188ab13fe0a441e88a2b00ee199c336857f147e360430484211a2122de08f8e3500ee031c3368a3f115f1b3495d48ab825228ac03b866f0522070c40c8906852301dc333866d0cde0a4451f416f82de24620f2c5c303c922461ce89189037206c1e48aa2903723a41e5890e8de31bc42b4857b14151bc64f9856f13f117c627085f08c6f031c36841d5873a26da07cc4f90ad2143a00fc0f9003e01dc3378a2281f303e400f80770cde26b207cca5313da007c51e80810106199c07c811f12b6241c1218e2b1c85047e337807681f3043c3a7801f00ee1c6c0138017038e0efc0d78143028a39941e88129038619a424886371c82075c07c88bf012222aa07cc1290e9e01dc33380f903fe07544d1811e83ab39944928923123218240099352838724ac73f81c313cd04a63578a5a81f31c6c0fe84910c6e075200fc6f1144201dc07c8017010200a400f802b103604a42df86f1145a171433c808303be04fc087871b1cca26a44fd88d70d32249c1de8e4a8de326cc40d8e65126603e400b80810052007c015881b0252171473286990b7e19e404181df027e043c71580770e36199c1de88910de222fc4eb8e4b13b9224638d89f51c5a2d5421092028de30a541de80f9002e0204014801f0056206c09485c51cca1a6433c80770e36224404080f9002e00a400f802b103604a42e285bf010638ac060866723e21ad427886f09037206c07c416f91e6047e4e389bb136a265c14a81c282330204042811881f322bc51e8027002e03e40a1890081f303e435488af1cca05bc08f890c839f1aa462b411f810e020c08f8bc9124e22ac48a847f035e3a9488881ff18ae248a08fc0870102073c4658091023e22dc4d4847f208a39440ff8c571349047e0408083035e0a5408f902b11ae07fc62b8a2c9197266414a89e2839f021404181c3133222fc0d78e9b221207fc62b89dc8387021c04080850106024482b902f08fe06bc4d4416f8102021446588ff13b62484048816f207a391c0ff8a1a81f322bc51e8027002e05144808e6501f223fc490816f12dd03e651e88af002e009c0a28901010e021407c88a711de23dc48188e508fe0a548568183224d03e6040808312de070c0e780f913f6278c4d48927022a02440d7900481f303e423f8bc892032544474894312ae11fc0e148af947a01dc39d8081004e005c0418e0b0d56240445788e90286254c2c480ff14b616aa480c0771c16234439d866d0d56382c0408027002e020c52d81450b5603fc5e8890081ff381c07f4bd184864cc20e7c8cb117e11fc46b41c3810e020404181c317a244440e7903497a3021c04080830386423a551c3c711c9296e2e0842b25b5294e4b28a3d80ee0e7c47049d387760f1c48a49cda7e222ec1cf89408d33382434c8bd093473b5471a4993872226324c1c02b242501de530807700564b341d3429b8102020c0ef808505363e024b4c3270de50f8e35991f680ef0f8c76a80c707c625a4014826b00ee01ac71949698cce48d453048a18e161c5432d45b1864616c23d7c265051119ce04884a487c7298433383e313a6259433383e3018e0f9c339873317ca3a2452d866b148d19ce1c789928817199c22d8f0087c7212c71a429b810a25bc84d907702ea229a14cd03f039a442a0dbc6af1c5d05be4d18295144103e614a89a308fe266207bc6a9154501de333807710962982069c62f1fe902660e6903a80ef199c03b80991c6a18242a680c701820cdc9988243246a388a04cc3e300ee026406386d1130605bc33940998102021404c86b1047e0b5204cc0c7005209ac042866704f202645e6898d149e24b44d7809b07c638d414a89cd079e397a04cc0c70182199c71a83370d52188438387431c4501de06383eb00ed023e6fe80f880ef021c0408077010a020c71a8969147a22844c68a4f139a026c4d78a53079e3ebc7e58f6b1faa3f3c7cd8299052a0a6c06984cd081607c407b809909522fd423f87af011e06da51ec9690cce48d45238983818e1b44014826b130639b20b7c16f130628f2529c08501063f347398fb0930718bc4c149699c423be44b4899314a638ec4994a53879e294c0408085052a414c8af82bb22760e3c121896492d33be43338969179a386a77cce3513a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18480381eb02ee131c06f82e920160dac1f983d70fc61e9496c80bf0b5a1ef455183a3040a0d541ec807b09520b7c72843d983ae1ec4702887907b11f8e80381eb00c2054c0038d090952020c16f900f01d23d221ebd00701be05dc0f58649095a054c10280f11e1a34221dac453203d0ba61b5821105d2094c3e693250c924c5c113c00702a506ce1b5900702ee07ac0d9900b04220ba412987cd0c920564296853714a506ce075836b200e0fcc1e6814f1cc2404c1398277201e0fec0d98e6d044e502c5ca82b1076a40320d9c0dd05be0dac1f9822f02ee07ac15782cf03660a343f087dd0fc64b6436a87ff095a11041d183d7040a0d5443e4e6d845e3b8c3104e6184ee113480f4e5f86d6400a728c273201d392e80f801f0195391e00f82fd01951f6e3ed81589c03119c1d3840d202516be031808505f6032a176c01f0c5a0a4c81040e1a0421b6c26580e10c520b6429682ed200601740fb825920160bdc80685af1c0109660fb805d06e2002498b929f264a003412c4009800e002474b43138db6038416c82fd05f2402c80689972012292490d831285db10fc1764e4180fa08547494e3b85b20bc4179900b202208541b88e3384b24a4c7404e2fa042135426890152442405a716c46b1ecd389636986db09ea4062711c1eb03da3886801837b2021341603e8657202a0184323901f019a03140608d051ece03ac1599019200e403c26386dd05b60ac43b181ef203a27ec228901a9a0b195c6824e1b86f605ac704c1052789084e10982e304a9381e0748f6701da37f622a90189bf305b40ba816520051eae16d82b10f560f524edc52d0a6e276a6f9c2fd04460ab26c0d2c11aee0d9c1bd900302f605626bbc3ab06de341680a864719fb116c80f48219e5e0be41f58e3706ea0df4192c8210e3219441d3421d80d2342c066821d201e03a47b3832517eb022c8054325864a3c6a10ecd0b043a37e480b421d9a160be410e901b0a82484c01882ac843b01740bc821d038e3b625e4c52d05d62f445e4862d203e09f47a2900897a31f34324836d02b12f26175836d04ad2d1600682548567018c1594acf90a2211a565c45508b240642fa901a956303b45359018955f07b416f86c293ff05b406693a313fd28861f981ed00fa0b942548e832706071c2228a20954701f4172931694b7191c365437f86fe06941bf8f6702c2296c80c84c7202a2a2e3f38a6b88c2404a52dc37f1ece02cc05e816102da28bc80a84d314a73c2c80e4a2f86ce38dc3f3838d2426404c3148737104200f41bc8f4120150dfe0cb837e945b0b74171900f27de40321bfc1611c6e28bc80c8a2d20220ddc1bf8a3d202a135451fc95b0602408251ec821242528be0b084c7098a40541b99016945b28b407581a4945b0694803816102ba01940b683670176406c1f98155202a133426a90172042021c06582ff05f60bd4805900d201e085425ec4bd012e288e0e38a21837a40120aac15524261f9c1c68e8b21ee37cc82f4a1b8f4233f24f9c0671c6e4e8c0369009006a086c01e80330f42404a3dfc061098a01fc06f845113e6406c80e827f201e27d44fd93170d864c943df49ff8c3640224fdc1eb03d2400c80281970a8a50ca4fcd01b032e4dca3efc37b20151efe262807f04fa40243ef90150f7e401a3efccd90c52192c8fa47bf84fa4024262807f0fba27d413b87df201640841fc8f2b0f7e3c3a4f9c07f08a6407c13f900f13ea401c06f84c700c207bc24386c324fe27ca4fac2dd137527ce80381ef00fe114c80f827f201e037c26387dd04fa09dc3ef90092016408410883f91e560b7474987bf862a404431486d30f7d278e1fc820a93bb400c0cb901a93b705ac80148ef91de402c4eb84591ecd275e13b89d388ae407a477c17f05ba0db479b87cd0c9223bc803480f880e18e4407927f1d1d272613f900e937709dc80547df8fbe1b02189c2b1062526de2269012936b01f477245e383de07ac80e85e3200526b60c493fd095a022c1029003038e26b403d8847200926b6361878d0efa001478b49a980fa2696685900c9347095c3c592b1000229aa4ccc2eb0c72135435a824f086a012c13e80eb203e197c5228457256a406c0cb9007200603740f5836d0f15265e229901f08aa09f47b3496f80c603ac1808293003e4d3480f495b899a131c80b9019010e3eca4abc4a720250aa606e9006841f1b64316820f00fa002480687c505f20abc154420f85ba017c3c68763041e085415782a52019254e802895183d2401a4a4d01d128707bc80340af815e400a431d00302fa4d6a360c4551ecd16be2d786c08fbf0b8436d80e104ee09f480590090c723a3c99287e10faf0c54332c3f9200d0486090816902ca151400c901b08a2116480c91fd1ecd048603d80650cca3d9c0cb901b200e114422b81e92032407c075827d04fe342c8048277201e4034158900b05ba03747518a4902421f72332c45908aa406c80c85e38a8a3c2a14fc215053e3a3480a429f842a0bac13e9009056209543148bdd202e1a3c14f8a1f0fbe3a8c80342ed85da132c90983a70a5a154c2a48629203a406c0fd86c10bc6139443144078c72101c26a843c8c8714b42a98665203a13d426b81fb0fad0b2e16587a28c7b190c31e493d927a3f9c22a91ac927b11242278ff88b0316042bf858b0b0a) (ReplayFast.packedGroup 6 0x13543e990148243017c15481ab017e040c802807b020e0414113802f090e49fc09090110356040c802807b005e1f4c4b741218552031417c820f201a407c10a829f1d1a3d9c09090148357040c4a941219c6e0bb42a9901f0442035205fc0bf2086405a05fc1ab202202fc0b183ea817f048480a863d204213440138021019603340d59011017e402c0819005044e00bc06a862903ea25462ef901c824318f481080bf201618e4090463d804e008406581ab2022041c082802f1c6e4eac36686290c9a18f480a901f0242405c24684eb08a64062090c0270042032c06681ab202202fc8058103200a089c26681f5203a254402f807b0f16121c1b3927f024107d603d81f50f1638ce1b383ea835706ac2228103200a02fc8058107020a00b471b8e330c52193480a83df03e707cc113802f136a3a0e2668e7fa50a405a719c6d1035519062a980d4888b008401392be8357008401392bf03550f7e156900c83574084081900503e602fc805805f00f6089c2228641090e4c5c93f930907be14b406d90150c7210f400881aa87bf02fc805802f07be18e406a901492df405431c8f188c83041408184d709aa134480e9015202e488ca1744458c520f7e0819005017e402c01682ad201a0da473e87cd27060f7a05fc64104ca008401392bf12de40540308103200a19041bd901103e60d9c03d82271c66408473f9019098e121c05f844507e6401a222c02d088a3a060dc900c9cff19041bd901112de40540ae81630042009c80380cb07e603b407594351ece062455d843b156938ce03081f300f6089c0108027005a135424380bf259e389480c80cb01da401c8078ea307e60abc22282a7201938961aa86c092df190408281071c6e0e0438c8163005e194406a4641820e04140168e3704d6190480a864f8ca2196438c40dda0421354030843500f625bc13b9007201e407c0f483f901ba121c96787a08c83008401380cb0c823d9c1aa80eb2031190601380210196033471b8107020a00b4135864f204213540308103200a01ec113864112a249ac22d803b1c1f407c682c2712011190671b816d02d21cd438c864119f92f4643c8152911f4064075888388b63d9a32ad00904e233f2171c021004e03ac065422785c60b640108027044e408417382e1201a403c4418f1a844f0b8c16c8021004e00b406582ad201a0b6c80786551a0a089a32ac3330d95193e327865485c70b640108027005a402c17582dd05c64084807900d054e223c3664bc985d614dc31c8e328fbf017402f87df20052776236901e93a7401c0f5883902a640441b393848a5f115480a422784da4022007d00b0422405474687cd0fa24c9493f864926da003c113901d0a5e14dc4ee4227a01640541088e8d0f9a192499284d505d605b402f900706ee406406f89d32036065c4fd9003262e0db411349d388a24052007c4d505d618e40b6805f200e10f4005800f13a640741bb901901be114424389fb2035274e0b6900703de3c0c98b900301ba065c807901b04fe274a4b7c27f04e6197a3ecc7d912d709d480547d98c5218e42af902086ef087480a900701d61f6480d89fb0bea13d44b590070dde403c06e86e720420b8426a827d20121b4c075806100c60ddc80589b1201a01f4158876286ef1bbc80786e720420b8413e900901d60dda4b5c0eb0fb2406c2fa84f500c6407c00f80cb12d60c7c807496ba03e25bc07587d9203617d427a896b0d560c14379496f80c603ac00f80cb0fb2406c2fa900713f6087480a82ff05f6402c80685dd0c5e2924296854517a2400a3ecc21d202a274c4e4827d201203ac10e9015200e03744fa827720160fe41bb902112de1b9c80884f503da3cac2f08e0f0f990dde80383f9042203740318e8d0f9a4c9425687e114a60c548068e251a16178480881ed041508768038063043a00bc00e8377203e09fc80787d923fa2f240cf901b07f2154c0aa816a8fb309fc8078415202e01fc2069013203213143ec845d20351f664fa900701ba33644fd86450c96408480586db00be4f421bbc21d081a404c1bb845f20310dde10e8417005e401c0318e371792406c73f90030fb2154c0b5815519f20fcc1bb90109cff08745e480eb003a4ad40a7819e97931504785421d80c60e9c909854120360874805864b203e007c234901901d6507a10ec3a7200e2f2480c8e7f1d02407c322902105d60872740ce7f17924064803801f043a0b6416e82b3201d08761d38629242614b42a9900303d606fc80880df136a2604806821d200939fe80392130aa6400c0f5852d074e18a405e836d0fb506fe1b88f2d037d2f2680392130aa6400c0f5852d074e18a403180eb1792408478e896f203e404400f83710196056417d87a5201a39ce93f8e7c9793401c80181eb1791037e06f90069cdb18a43674e6189a6405426b84cf2042405c20a8f1c9ca308a41564a5385b60ac475147a185c21e8243ed01323fe405206cc0d907e20b7c1ea82af05623c6c806487982ee401a3f2c189200d1f8e26a84d709a240543d8d01d0f02405a3d0c6d906290bb6034801f0196342c16c82fd05e64034805900f042a0bb412a87d10b66119c23687e5202640643478509a3f6405a1ecc06706f21c643d0810723ca14221d1c64707450f5e13a900e87470bfc365435584ee0ed20d9c1b32032)) (q (ReplayFast.packedGroup 6 0x37606e81f506ce219c806807d0022400c0fc80db202a14dc11380f110f2341a0fac10b2016037417e8011200607e406d90150a6e089c0788445253e042603e8df320190376085900b01ba0aa480782f10889040e13a901e81bb404406d901501e2004480181030f861e9c9b692d90216402c0fc853701ba4014084805d044e00b494f8aa30016403421e82f70c5209ac53b8a1883e318a4763410b841e07c480780db202a07d481086390216004480181f90a6e089c078844500124a7a085c0db202a004480180f105de0bcc806901106e2042c3e141f583e2403c17a825303ea401a129c02d00fa0f7a0fac1f1201e0bd42228011200607e406d90150a6e089c078822083e3004480181f901b6405429b822701e20aa480381f1204207d4110c1771a0d07d6016807d1d0107c61548011200607e406d90150a6e089c086c639020f2194a16843c81bb07c4808810d201e07d406e900b0022036c80a9003020e256c7b390071c661da2083c1f12022043480781f51c66043480782a9020d07c6086900f01ba402c008900306e20882086c10d204203748058011200607c4113802705ea1114159808b1ecd08860fa82a901ba402c016822104a60f7a110c0db202a00448018021004e131c065901901d63d9c777900683eb0aa4086902101ba402c00881a72572400c06d901506020bec808900d06e2094c26984c7203a40642ef85db0a0e4cd2086c0dd2016004480181f101b64054113863909aa088414f900f055204341b881f520210a7e11080db202a037480586390022400c17782f3201a404410a8e3b06e22f242968531021a407480d80df1e164062110c4450022400c06e900b06da043606d901509aa004480181f1044e01ec06e900b0c721e2a06ec02701ba03341548f49201d03760d380dd021a0044801822105ee0bf4178900d2022403c1b58252844301ec008900303e2089c02e81a701ba0434254864901b64054078802d04d60d9c712929f0f8640642968531203a07ce785901a821b036c80a8011005a13542699021203a0bfc135834b021a141c2ef41078022400c0f8807b044e03c443c885281bb069c0f982fd088a004480181f100f6036c80a805d044e0884810810701ba13541388f670d8640243be817b2745088614f81f305fa036c80a8021004e191c110901e853f036c712901483e707cc80f829f05520f5a14fc1f3203e0f5c80881f3203e191c810810301b6405426a825326c64032129c011200601ec02e83ad1062401a0f9d011034e036c80a80110042009c333810705fe07cc2638221911e032a0f9c01101b6069c333810705fe111480181f100f6017411380f1095219240818bd0820f4ae4450865b0e26043206dc10701b6040c80840db81b607cc80582631c66041a107c01106da400a0fac2f305f2403c80682a9136907ce008900306da041a0bed021203e1f8c1074157934a4042090c01120060084013880501da40447a483712015041e0089003044e00bc00c9213074e14b431481572032041c7b382e301d6401c95a81eb04c605b43ed900a820f041c807802f2426141c29683a70022400c07881210a8240740fc815b0c9205ec15486290022400c1138e3727fa402c32786570212408480284d713010486083900f055200bc1d386292426141c90a8011044e406c2ad817d024219249fe900b0c9606ee237901e820f055c80c8021004e041c076920f1c5d055e01792130022400c0ab901d0a82406c716821d02f2401a0d5d01d0a8205c6235901a82af037c01783a70c52484c283852d0022400c11380f11c6e07e4264929f00f60024802900b0212193a090c011200603c4296854102fa055a083c011200603c4017810705e20bcc177900b2022403490983a70a5a18a43b3810ba52639f2083c0112006089c078802f0042009c71b80cb0eda0acc06690191ece401c0ba81eb10a601ec8028109021611b431f901e8207004472f40bf86e2094a008c22701e200bc081900500f602fc0d5801120420bd418082fb05fe403c808900d20160aa41d6805f020e048480a8641203a4a1480b81bb099e49d2090c0bf0022408417f900b0602404417d900d101202fc008902105fe402c02f8103200a0bd480782a9035601ec113802f264a3a0c98b4107817e004481082ff20160bec80682f5201e0aa418090110206401408381051c6e18a432681f32029004605f8011201e0bcc17782f12022403480581210f9205c431483691cf905c609087c9017e004480782f120160bcc80882ef201a036c80a83690ee104860819005017e004480782f320220bbc80683ad05e2402c10a8227005e287c151868f1cfd004609090150022402c05f802f04c60e9a090c011201604847b3805b0206401405f82fd20220bdc80683ad055206ac03d822709aa121c96783f1055205c43d08e0e8243040c80280bf0022402c17e901105ee40341d69011200e0fd4154817104de4022008c2a9035602fc081900500f6089c0178121203a135c0088f6703ea40543f982a9136a403417c8f19202107d615486391e1e40244cb8999203100460d5805f0206401403d8227262e4c24243927f03ea405431c8e8d0f1600440028367087a49ac296816d02d107d60838105005e38dc0fa863f0fe2407c2a4820f88de406a0fac02f02be484a090c02f0242) (q (ReplayFast.packedGroup 6 0x176c80e405d85520c1480383f900ba40441fd814f04de40240d988ef2035053e808836b200e07ac0a7800f203e402c1c1862f12da3c6421b81be80bb401c0f58009203203ac1548305001e407c03189a900ba402c1418a2d0c5e0db44cc8a3f0f15017603180eb001e391c80f4009a00e002480583f900ba400c0f5817703d2063480a41e9801e407c36e82a9200e07a410587c1259e50dc3b98317201a40441578223054907a680385e7043a40720c6c00f07690176803800920160fe4007901f00220b940c681651c460dec80882df061e01720c6c00f203e065c0c64009801e407c00880092006114c80a8e91031b11a480d41558a92059a05bc2a90fad0026007901f0012017622990148013401c0f582dd00be003c80f86dd0552002402e901b27a2131426487b080bb003c234901e801301fc80b807d201a02dc80381eb05ba0aa41b98bdd0a5a18a4004825906ce219c808400fa00e003c801805d03d6055480c80df04fe09dc13e900f201640240bb89f507f20db479b87cd264a49fc32484ad0fc2054c1aa8315000e136c24341559392199c0909021001e400c80380eb02ee0ddc80e84d704fa40240f5805d00c60aa44fa827720160db479b82e9264a40444d49316801f199c007852d02aa406413e8121201240840c6901b032e1524128901504ee404c407900a831b199c0aa90190242408400781e9203a135c176852d200e06342f2827f201e0d543dc88450ba50d5615489e283d3401c1bb854503d10bb680381ef203a27ec1bb81e9831a406a0aad00700220bb40f480bc801f00440b3800f20320bb480381ef03d240748028acf0bad003e0aa9015032e406c333827d0242402481089d7001d0556008816b032e406c0b6900700c6087480e81ef05da40640aa83f913910bb64e482e513ea0c1480380df09b20044176901507f20c3c0b68197043a082c80e85fd0f7213241aa837302d6405c6fd87df07f626f21aad00707f205b410587b913ea0c140b083550d86017c4dd435580fa26fc806831390ce0fea187d00701be136400881670a92154c80d901d0bfa063426488cf119a4a92176d0070f7e405c00884492026018c0268e6b098e018406f8e3707f2114480d819704fa059c804854b0a7e49c4114900c85cb401c00885e70bd227e480e429b83f207ec710425399b205c2113c2211e910816806900f053640441fa81891c460d9c154805b00d600441fd8a2104ca089c5558abb075a40140de81c7040a1ef43e086d5259e094c1d2429b85b601f40c48e2306ce0aa4035801106f60df41ba829b2006066c97383f905ca27cc13288d485cb0d9c3be8783258212b40ac820b0a5a17842e585dd20390b8e80783f90312388c1b382a900220214172901106f60df41ba82e320050b96132900f05ca291412e826107f20624711805b00d60f3416f83fb054e2aec157819b06fe4b5a172c25d04c20fe40c4836705520a6c80882df054e0abc75183d50fc2402436a8271074a19b480f429b87f206247118367055201ac008837b06fa0dd4801819b25ca4b3c2d683a504a60a6c171c9f30efa1e0c96084ad08820a7e511892484a70fe4154943714a619a4707422786fe066a110c10301da11b480c42198f564032107d00303ee218a0bcc45908ca21f2090c12102f2407a0f9c61b050105e60bc86e7107505e680786e702f2406c10782190196021480681f314b6402a10cd01b00c601a47b38459202907ce80d820f0dce086433281f2843339b452441f385ba0aa40f9420f85520b6418082fb05fe4044806900b06d20fc422181f3a64a1f8418782b1201209f47b3846508b2404c80a840d1e3905e637384f5201e0aa42fa901d200e39840f783a32016017c0bc86290d960c0417d9011201a0da43c98aa2815f02bc7b3417987f20aa402f82dd1c8226b480685af1ecd048680f86e71c6e03b4090827f0c8a3d9c80a815b089e12cc809415b89e616f427a4121a03e1b9c2af410b9ece037606b900681b7016c1b78f15201a402403e82e5007649aa05ed269200902ce7b380b3017602f406e80f101b60bd410c40f18056021c00f9017203e133478e901481bb019c5fa40dba00e3d9c80780b101b6402c2ed85f510d21b3c32b8647212e405206dc0b3017602f404540b185fe0c048058eef202100460138021005e004480180db202a02c426a84d3099a131c810901d202e406424685db200e17d4274901b05fe0bd418081792016403c80883771dde3d9a058c0b104a6111406e80112006089c078900703d60882058c0dd03e6402c06d90150022400c11380b1041e408431c825920220bcc17c900f201a0c4c52490190fa24db46ff8407021502c606e81f32016036c80a8011200603c405880df05524064807812105ea0bbc0ad9021201a1e9431c8e72841f03740f9900b0022400c11380f106020bec808900d03ee0dc441340dd8a5a03744a841f381ba40740f982f7201a01f411382f1201e0aa4008900305fa40440fb80f1200e4efc11041f383e6083c7b380db06aa4052107c0db202a11540f941f583d6401a0f9c0dd203a111406d90150022400c01080272032401c06581eb01d63d9c0ba81f50a5a14c40f941f581b640540089003044e03c4683807f089e042e80b91fb2025037606d90150216402c06e82a9201e09d41398883203d) (ReplayFast.packedGroup 6 0x125424481b101790016058901700fe018480a80af00d2017402f900b05ba0aa404a89b5000a055a04ac05d00be402c16e82a90162405c03f80091ece016c0578061202a18a48ff838d02f2404c80d803d0a9249ac8018175200d0016057805d00be402c16e80091ece0aa402d80110f1a1e2c002836706e249ac04a900281bf40440f690068163018480a8bdd0c52017c030901500ba40840589011015e402c16e80091ece0aa41b9852d04b2400c2a4901b037602c48088061202a0dcc057805d0552017c80582dd0a5a09648018549203610540048f6701be4ff4272864281bf00240c78f668163018480a8415015e01a40048f6700ba017c80582a91a1640349098bdd0c5247ec720901308ca406c2a48781200607e480e40af9c5e017402f900b05ba0aa40048f67015e02c4107901100c2405403480f1052502c6057900300c24054034805d00123d9c3f1902101be4074267901725ba02c480340df8fc64084057900300c2405400487cb2026037c059901881bf00242308f66815f018480a80091ece004406f80af02cd037e030901500123d9c008837f02d602be2a485532036407426484d720324084237812080c3004406f80bb00c202bc296816706fe05aa06fc103203200247b380df08b2406c2f1900681bf017c80581032032037402e82dd00123d9c154801100c202bc296816b02ce0d9c0b689a281bb18e406e40af81be13342699017015e407206fc1032032017402f900b05ba0aa4083810d01bb18bc0909020815f040c80c80091ece113c565895709e1018602e805f20160024057405f80123d9c02f90190a5e017c80c80091ece018488d8a6a80c3017c80c800913ba3d9a02fc05f05ee403417f902100ba0aa40048f6701ba407c36c806120120ebc347901723f6119c809406181ba407c10d80091ece017c06380670022119c80980590066103403040dd80be0bdc80682fd20220bfc810805d01ba40543258bdd202e1a3c138900d055240241f8823081bb0374284805f05ee403417f90210d1e037417e901100ba0aa4182861b25160fd480340dd801206cc7b3405f80ce4b7480b80dd00be405206ec067019600ac00f901f0c960e9a02fc05f2032019c02e80dd203a26c4065900d003e0484810868f01be00247b38acb09e9037e00f901f201a0aa436983af1a09037602f901900ba00247b3845b203e0484810894305c20aa40048f6700b6217c3be827120121f949d1405f80ce392c0a7864b00e901760c69019201e0374034805f00ba407c13d82752012402c06f877d2562084ca22900c81bf00247b380df00224e8c235816d02f6055480d418da01e0374034805f00ba407c0048f6702424084a22900d05ce09d4805821504f6095480492b100761df478b900681bb017480f896b00ba407c0c686ef202a00247b380dd202e06b40d9c44f202506b625384f281bb00247b380dd00fe01740c6812120420bac80a84d5203e1bbc02f80091ece004427a8acb203a401c0f7878b020e0d9c4ed418da032053e80a810380121b0202fc05d00123d9c02f900b0206405431c9021024237f2081c14f00ba407c314818d2032345c8ff8bdd020506360048f6702b718a40c6414f8c52053c18e815b00ea40520adc05d06621f6480f415582aa400a0a7c14f203200247b3862902b640540c6d1ff14d5056e3af800900ba407c13d805f201618a431c90210f220a3c16a414f80ba407c377815a821737e480341038d5e130205bc5330f0901d603480cb00560e9a02fc10300bb00247b3801f00ea017400f862d0c5e408480a82f526b9017602e80091ece01a4030405d80ba408400f86670012017c05b900b0cbe5114065900d02160bcc03e8a4920224c940048f6708ce11bc809901b0f961f8c6e7901c816f007c7a4409582da059203ac2272015017e0048f6700be018622d901480bf00247008f6680bb007c907400f9c364042004c009201e09cc805800f203e007c03180e9200e0044a2282b3201a0bcc808836907e6025c05e4009801e407c00f900700c60aa4004901901d6017406582d900c2408403a826f0f2a402c0b6805f0c5a0fe4176821d0f4240743f092cf09ae4c94430848680eb003c80f806120421b6400f80630012406407580cb05b20aa41829007201201d480589b105fa098c1fd900d059e0fe4176807d05620ebc48b87630d762eea03ac00f203e1b6416c82a9200e18b410882550f8a4c9415887e1201a1dcc17c901080c3003c80f801f00c6002480c80eb01960c1417f8283200e003c80f801f00c6002480c80eb01960c0480881ed07ea0bfc80582fb201a0854008879502da0da425e405d8012406407582a9001e407c00f900700c6004480a806100ba01d481080cb05fe0bec180900b201a404452483f503da1f342568209038e06f40d6900480eb017480a80092032003c80f90070db20b844db825102da0ddc80e81ef016e02541aa405d8012406480a8061001e407c2f0805d02da09444db406181d6003c80f801f00c618bc315900b00ea408202ed01500ba400c004901901d6003c80f801f00c6053c030807d148a403406589b105f6197a0a7c4d306ee4072030d007029e404416f806101d60aa455787dd061a02da0a7c06101d60aa4007901f003e401c03189a90fea408436c82e109aa02dc3ee86c303de)))) (q (q (ReplayFast.packedGroup 6 0x19ac36f40118d621892007c5c325290036123814106c5002e38a870707090026358823f1ee1001e504817f031e061a002c00522c60ae48a2400585760ad489f400385ea1bac19b4001800e402c005900300123d9c8038175000a0334008800104da402401d806d0efa4b04934832f1a12274a000c0091ece0004002900f01de0b840019021202a116c0904007802202f4005900306da000400280c3145a40640048f67200e05d4066879d007a00ec80990090c362772001c00105be404416d900d05c2408416e900b0172002c8018005019a03040048f67002238dc32b83ab06ea0df49ab817b0a5a27cc6c0877c80030004004805b000a03bc0039017200e003c80a800b20063d9c02f900b00061df496092b106e62f742968629168a1daa003c00b2006002426884cf0019000e803805f2016002c80180091ece05d400280350002003c80a80cd00da001c001901323fe1f9c314852d27fa19243b5405f80123d9c01a8001001e405402f9009043609c4498817c80bf002c80180091ece05d402d900f006a001406680c527461e14967805f201a3cec3d5901080bf1e14967805b201e00d4000800f202a0014066836f0756192c810901f0db21e843b983ed270a404202dc0010176002c8018005019a00247b380ed2032016c5fa4035800202ec0059003000a03340048f6706ce00d4805900702ea4a4201ac367001e405405d800b2006001406680091ece00d4804805b203203b48038175274602c497282050efa342496792c102b214b429a901f00be2434810405f800a016c80c80ed201e401c00790150db21dcc410901080b7003c80a80091ece1324265901d2042195c129403584da401c0048f6705c60812007c00b2006002426384d509a64064006d02101664072000c00b200600247b3817b0016400c0fa8001001a402c0848005019a00247b3805b24d600d401e803b015e404a006c00b2006001406680091ece401c0f5808a8003001406680091ece016c0059003202207dc0009317264a4b6436187b90efa003c003901300be402c1b8878b017e0254314800d08aa1d9c80a852d0f6d017e007800b200640440fb80091ece016c00280cd00021b0c3be80072026017c01a803b015f402410d8005018603040048f67002200cc206827119fa405202fc00b200640440fb80091ece016c00280cd00024bc2003c0091ece00f402f4001801e4044005900300123d9c000800700be1df4960817b1071017e00280cd00123d9c008810b00d9003e0059003202207dc00280cd018600247b3801106ce017c805800f00fa01fc003900d202e088c0579013016a402480381750163054c94793a2815f00140048f67015e403c0768461203102be007807b200a001c1b3800b200600247b38011200e0fd478693e0812b002c80181f7000a00247b38011203203b4803900f07160fd414f400f8016400c0fb80091ece0d9c00792e7201d018610d8a1a801f003c002405f8016093c1c1400f801208847b3400b800a002c0769019001e00247b3846b20361524297400b801e017c80a85492036403c005900b05ba00247b38005019a01848038179095a062c31493fc80c3003c02f90150aa640742a4901b201e00247b39007031607bc2f2835480bf00247b3900f0016402c007852d00be40742a284592035017e16e84d31286001406680091ece041c06e8dfc8017003c00280cd018200247b380110016059439c837900be1df43f289f280bf017c80a80091ece403c0058cfd0ffe00440b2837b20220fc416f836704e24024030901b26e6407414d83dc80c300247b3818f01b1017e008800b02ca0de400787391c6e153c192400b801e002400590150a920692005c16d000a03340048f6700161df49d186548017003c0b0816d201e14b40048f6700be407400582e105b640846bb900c801700247b3900f000a033406280612022002c314892304e20dbc10c90088017134c9408005019a00247b3805b087a002c4a186c280c3134c9408005019a03140048f6700b607ec36181f101b5017e00480110ca5003e00280c3018200247b380111c6e05ac0b3800f202a017c807806120160dec1c0837920220254804821b143606ca04ac16d001203647b3406180be003c80a80050012018406e80ee80c3017c80782dd00123d9c0079015002205ac0b38367000a113c12b845b20264ac480f877d13fd017e00790151c0e0012007c00500123d9c3f3800f156203ba007c01102ce05b40b58005019a030c0048f671c6e03b4517900f24260e3451682df0c1e1cdc007900a80bb15bc2bd8d2e800b0174002901900c240540048a8b1ecd017602e80052032018480a80091ece017c80181f90355017e002901900c240540048f670a9205c202ec005203200247b38a6b00c24054206805f201a0214002901900c24054034805d074e342c065921320220bec070405f800a40640578061202a017402f900b05ba00247b382a902b626d2002c0af00c24054034805d00be402c16e80091ece0aa40028121003e032c17d900d012a26d43148e00812b0014030901500d2048400f80cb0602037a002c061202a0254314838d000a25242a98ec8812b02c480b902100c24054034800501be342c806868f00be402c10a80af00ba0b740088a490f921f4450f945b0b660a8c35e86d309e6) (q (ReplayFast.packedGroup 6 0x4e455b45278272490c97e8e3502720d9491d87170a4e01641a3854528710be617c83a486ef39a41bb8ff28a8b0d1491d45438d5e10ac2e08efa8a7f170c29544d18d463962259d1a323261a3c8b4444d85ae3c6a0e4c1c9039a072c85241c980020724823425f8dae1b748c1416b8106032a082d2eb18c9010e8ff826504de09dc026840d008647fc29f825f02d2064c0cb816b020a1874292875d0c9d097e139804323fe1034026827704de018c2a4825f0f6a150a021c40d074e010c2268273009a09dc137806304bf103429f8659242613fc2c8920b0a8604e4093825f24b600cc0428081003e0b3c002890f125a0e4c489425fa58a0c0a021c44d04e60134206827704de018c95a80c1242a0e9c90986570ca2097c01985070086193c268854303621f2c25945438a7e269c3af8ed28087010c18144b3881a0e9c29f92130066141c90a855b0b1e12ca29fc4330a171abc76944b3881a484c0198507242a156c285851f0a3610349098403096511362068265074d0f4e22683d28a6b46c48df844923990a6614c83a887b305841ec448b8e721574768870f0e2e122a299c07d00f201fc82b4531a3ca14a2245d34f0915063672b818d204a127487f452f9e6a239431245098e66398a274c4e907820f245a044e998420f1458944e5877e0eec58e44db8b1615cc56b44d787562afc1cf8c2e87570e741d543f395e235941cd8c7086df0dbc14043f1873a317a14cc3f3079a0fc414c8efe87f30fe459f44d59f2e21cc01e44d386da43ba268c06300921dba0f5c37b03d5133e8e786d922f513365d08b8f07222a02265c0ed09e912fe3af85fe814b16f427386f9097e039405244b98e161c5432e40a5897e029425c44c98a321c4c4d044c789c21b92262c69f035912f627f806d0b220d541c0840d0a4512ce542806d20710c3e11f8327265e0de418782d6895b1a7434f8c388957235c4908b5d02263122254c02f003a052a216cf33085912661d38ed0891302e417e82de888b031c9db8444890f307c59f811b1a050fe61fc8b5088b3489447244458e7249ec48a4443818e0f9a220c4ff17cd10f621e88a3022a044c623443d95a229c408d8a96886f422458e442d983a0e6c5564407a6e2318a05fc0bf15e1035e06b866287f30f3c59843f58e3a1c7c61140ff81fe0fae53383eb163a0e8458843eb94ce0e7c1cd8b4e87bf139c37c43dd8d0215321ebcb5307690f563938ca0876b320c66143b3906a3a521d7c39d1aa90eb661783ab87422a521d2c70b0e221c5c72841b98e2a1c2c388871704524d8c0dc865c874719bc342438b89c6137c6b94381824e04dc019437f8d4a21aa1bec68312d10de635491e086ef114c255429f8b760a7a1bac1990ee9000e076800286e3170497943558b220eca192c73527610c6e39d91d0858b13fc16243178d022f3218ac7050e1a1b1c330922101a2008a187c0e714d10c362dd93d286170d2c9e343018d5a0c6a17dc6a50d150bde1e4888a85db135418542eb939a4fda174c6b121c50b9e606887e85cb015492442e38b7a17fa16fc7091e7d02d605a893d08b211442258fe4816b02d416f846508ba3fb216fd1a508d63f8205ac0b5234d0b7638387150e1a4d5a16dc13900d90b6698f814e85931ac441142bb8e624a82159c6af085644c476787130c1a081c449905c85630cbc201410d8d460432154c60925dd0a8e38e8896853f1664292429b8b7e2eaa147c133034909662cd923c84af16fc2ff4255821e4d82129c5bf0bf1093e2bf8798848f0f2c3528894847b164c4bd4231a46614f2113c7c724b9088e39d861684431a043a4421d846e048210dc5bb213d08662b99278816b02d48db42158d620c8c68942139512084c648839d19b9084e1c783931ac9084675790e6841f37bc6fb86b71be9082e69d811b16a10826356823f26620b2487142058c1249020fdc55d01f64e2a0fbc0570a3e48940a441f58cfa07b20f8c33d07760d6a0f6c6a90c4107ae17e826a83d316643a441d988fe20fc34941c7801619720dfc74d1e9506ee0dd8afd07722bea0ddc3c3077a2cca0d9c3cb077e2eba0d8c069279506b638e8b5483573f9424c8fe2831b395c87a418b803600b40a2418783c6013c0f0417d852a00f20bcc26107c24ea20bac573087647cc92841718b7604e429287170a02140c11c836282cb2094124801080bf092402f415b9ab205661ce8c6480bf1d7c02f815796c60d8a070c73504ca494c9d481610e2e1c4438a855d278610fc06593cd05e601c4070828082ab259c644414f8af649e2090c8250c45043627086de82171aac8f541098d5a08f4915410789fe14049d34103a7760d8a078c6230e2a0d8a077c42d1e25038602a804b0341037e06f8c5d0e4637443938cc504ca28ac3928db7144e1c843048675276203849db8245050e013431140e18e4a36dc3938cc521460e7c57040df8e4e3b5466240dd8d660b5a06dc5bb0bfd0366017801d028503365ff8bed09c22f3a002c00520c24144158905a817f2ddc0898c70817b02f483e81851f4502f60b9817b1f1902ee2e48dc681731c2438b8386816b24f42308fee816738f471f81d881631ab435984f280c3019c03040af8126150a04ac67f0825022e27f851880db16444d3405f885210c429093b280b70f2c3539102807b1a7434a40358d6e) (ReplayFast.packedGroup 6 0x8e2065c007019500ce00380328293001c8f240c9868628f2061c6b301460b5205ac39d18dd01a600391f880cf21d40864065800e0872031c42524bd00967be866f1a461342010ce0902cd00560d58f6c800f032401280071d7617f4320400785be009472482df019200940d480c3004200542f1800700c6166403385f502921d0c1a8863f115a4e1c2018851059a1abc054406384420092003c2df004a13dc38480150042178c033825302860a7c0328063000e2304456872f0e6601a42938eab0ace42ea033c025016a019c0318741050d0d4616f81a91dc218643b042df804a0d442e380b501920b7c1af85e70c52100a16fc83509ed02d621c84cb016a0b7c29380251c9224a4340934a8a4f2314a12894a85bf009439984f6816b01942938063015e149c16f80250b32192c05a45278996237a16fc4390a5a132c0128021002a16940a48527115a13dc2f080250e5e132c03482df1d6e1d044698eab11b219ac85f4527899603240d48015270e16fc2018d190d5e334227bca7f0049132e01285e3248e169421cc31700490ece301843885bf032463d802483233e9c0c490de804b064401280b509ed06460c880c9035200942e187610c820cc40618eec816b019403180af1d6e147c293402585be0ecc2d5864101920cc42658191035201a403180b51db647dc01243b389ee064406485bf0c820cc40d487611db6030c1d985278ba601a40318e9f0bca11242308e0c83231904064833105be01940318021002a064429388db14aa3adc0a280af0b1a28d426594228a4f149c12182df0192149c0c88ea10a6e22c43938641066223640348065004200541b2835f028a1c2c2f38eb90b8e48b451a45378192149c0c88ea10c820cc416f806500c6008400a8eb7028a02bc2c684cb07321912293c4f7002a008416f81431d6d064600a802105be06440a18eb709ef0b7c46f419193da3b540c844d382f605dc7df419185be237c269855305be008400a8145019219041918331060a0e64475891112f2261c2bb84f70d4a0f2c032806303220624709931289ef0324031839912f215dc3208331130e0c8c48886a507961c6c034817b02ee3ee470c85371caa28d41cc89790aee19040648331130e0c8c48886a50aa60c143378f7d110e1ddc37284df0c9225c20c8c6a5021e3df427b88890f52064227bc06900ca19bc7be88870eee1b9426c84550bca147c87d44d385be008400a81451426262c2d780c905be236c0a886410662030c0328063015e147c2f283b38c9213ca16fc4f70766297416f86670c820324198832304f6175c26985270c7a1872293c0c909ee0ecc2b185e90a4e169231ec63d11021c6c32181390b49190e4fe891b11f21a94908899a89a713dc1d984d28baf190416f827b01920c8c19884f70766297433385d709a7134c2d245d7946a15ec31e8881062220742eb810f0c3b0d942d245d78af61c6c3288c7d1422247412388fa89ef0b7c32080c904f6187416f866714ba0ecca0d85630c7a221c3bb864101920c8c1989417021e175c18281a91de216fc27b89fd12361a9437284df0ec21abc4ea44f7910e1ddc440831101920c8c19880f90a2a284448e84230d4a13da31ec73f0e4a285a27bc5bf0cce0c140d487610cea1abc4f289df0dc21adc4f043b38c7a0ecc5028a5d05be199c51a857b09ee134c321873f11020c44064871b0c82194c271833104f624141b2810f1356145490884210d363a9a329ca5d05be199c2bd86430e7e222434686410bd6171c2f3827b06bd190e750864289ef0ecc41a8a3514ba0194031819b021e194c37e84f68ca70b7c3338a5d0af6190418280c90a1e20bc3bb83310646296449786a51e99194637d86ff1461193e27c82a285bf297416f941a8c9b09243588e4285bf0b7c03380631c610b7e0d4806900ce193c16f94170bae3bc42df939127be4fec3b08edb00d2018c521866d06ed0b7e32685a105be194227bc6410192281419884f714b11946328865321d220d451a8641019224d4198872709ee2562329c06500c65072328c9751289193e32080c90352030c327833109e61abc784464f8192190419884ca8c9b0ecc2d2464b83523ad440393948c9306a4323c6af23d51796034806500c63bd487985e521f116be03280630b4a04e42d788da8c8b22c44be8e9e89ef161403480650cde48b451885c709ed190e393898e8c83100c064463f80d2018c76590b9216a113c7c6463d8b2a506a1d9c5910766294216fc5db05bd18a606485a50c3b20542fed37907fd00fe01f87ee8bd3280447345e780d2019477444d380ca018c26945e588c23e7a2f1c59f2835178606480c300ce2d9419886830b3e36ca2ebc59b283516ce38b8f3086ff1adc1bf40dd814603721d9c1390765134e098819a85bf01a4033806505be29f21f4c13f27aa081a064d3990192273c52e8397131d07ce0f9828881934e6434080c907d201a403380650bae16cc26985e108b6506487545e180ce01940318fc306da3e6a2d9c06900ce019403185b306d60da47cc845b21c1175e18b893511721d248e9859f0b49174e0328063120e3e742e5c1771f6d16ce033806506d60da487244d380ce019426991508b5f16a405745ad8d3a1adc36f455f960e0f245c645538e4a1c9c4bc454b877a0efc584437786ee3ff4a0a91ba8a8b))) (q (ReplayFast.packedGroup 6 0x315a11ad3d718ad089e33386a90c421c3462b40ff803e182430e84f6814b199c898801f0c3e1c4c386870705c9002e39d86170d52199c18786670d52018400591ef08fa1cec30b80a50da1002e39e80610e76185c05282ed0cce1aa492c8285048a089c37980ff27561b44130800b244a0e0c0b38289032e44a411a400b8016187a07fc4ed003e199c07f8161256a0f6644f80ca850b018439d8617014a0bb435486670c4e2a6c02682270de65004142437b8e7640ca113c31f0666007c06540a5a4ba089c21380a485db199c29240ff8e721aa4273841106f617d453e83a723fe23c2052d3310cce1aa407f86f917a618241768855014903fe333860901fe007c27680ca86872a341d08c2284d31bf43918e111b4d03fe39b86c504d2197202ec05d1a7a15a469840618d5203fc030866724c6007c1a18243240618841b1860b0bd24bea1bdc6a908220d042ae8ecf081a0bb214fc73924f9018603080ff053e08d41ce916085db1aa476787f70c410a7e354866704e70cc415893ce84cf007c33386270c4210c426541059d9e146c3b040ff80c20bb433386a924c645dc1ec802f01aa1cec30b8105053e106c56a83e1286603ec139824304ce0a5c07f4267803e199c44f82670ec909ce33386a924c645dc1ec80fb286600bc06a801f0c4e154c130837b26c6099c3b2829704e60b3c47943e18cce1aa439d8617020a018414f83e1083611341218147093220343ca827909d6129e74386f6893319b4549839d15750f6600f866707b1113635486670c42502c31381050aa6098403083e7083745dc333833126462e7427592b5113e1b42209c10f03590f862158be10a310bb614f80610d52007c333926322ee0bb40b183d98066132c2138ece85db45dc33386a924c6007c1a0848b23fe3b3a152c01f0cce189c2138292853f041439d86a90cce16ac215861f0e1a242a082c73b0d52007c333829f07b2168424c8427085e498c019815d033e113433384b504f22e7424c842f084e007c33386a924c600cc0ae844d096a09bc1c182790e76185c1ec82cd0826305411f829f0b420f8403087b71b1e129c2ee82a52756041489191bd239245748bf917323aa106c17644b58e76126421786a907b2199c00f8427053e1684931803302ba068a082c105073a08d21f0c6a90cce0cc437c83e112e5113624c842f084e007c33386a924c600cc0ae873b053e0f642d080610c421c1c2f281a304e61aa433383d9173a1cec6c785a1096a1134167904f0cda2fda24cc6a9003e199c106861f0e0e487c26585e504c209b413386f887b3007c33391310856150c30f860d07010e262c8808a8683182c24c429f80c2007c14f8427085e0b348518261132a099c9d5847c853f058439c80610d52007c333820d0c3e1c54851838704c209b413393ab0ded099e27580ca846b19b46ae40618e76185c354801f0cce1cdc92e93310c120164030829f046a16a456a838922624adc133826f068219021c4c29f044d08d602c86090e6e007c333838922624adc1668267006605241c0929d04690e2602c86090e6e007c333932b086616846c7840d1d3a09bc1a0877b07b2068214fc54f00c31cec14f925d2662016430486a9003e199c03084b9071244c427f848d09ee0c0c9e193cf256a09940224061853e49749988059003e10ac21382cd097216ac2c0806106060d049e1879480c3182439b801f0cce01822a7d25d0c12199c21393a6896312c444643898e6e10cc20885ab087e176c2ab406199ee4ebc030854f0711195655d839f1855149629286ab09ce477a329c3c902360a8a325c39d251119261ce8c4c8c7f0e7463541bb837618fc1df83cb17491916635839f15d90f861f0801f0cce032c92b80eb0f11190e2cd80da853f007c14f405380a6079a320c14909ed17a60a085e88c7f0f140dd45258d56459215bc2b70a4918f63af86f28a9f1c4c2a793fa85cb0b94294462980b24ca225cc2650cce428c9d4862909721b141f346298cce0cc43d7801f0c5201cc1f080ca8c53099439b801f0cce0e1425c86c501960fbc03987ae875f0ebc630461da4624f5a308ce7b1a8517f69c08d668bd304b401945e787c209a41fd81c78e6e0bcc17a81c68bcb0d2c9aa45e3a4ae032a29bc5050a6d17862708e6e8ba70d1c2e941718b3605c21efc6ab07bd175e21084418b1a1102171c4e705c5174e2df88511dbe042c0288047279217ea2d7c323285640c214dce27053508a611482aa816702440594577865e0c74065449d8ebe0b5a010c0210705125e06282ff256a0a1200ac18d02f6005476e8497093a3dba29fc5290aee14fa2d2c1330b86166c0f385ff0f4614fa2bbc4ff0b51154e1438283009a1ff2298c13f27a9041e389810681cb03940554007800e14c20b5c00702d5122e003848a897b001c25e42e5800e0b921c0c0070701111600384448537001c14d42b3800e0aca1f7c00707dd05c6003817080bf001c02f4121800e0482081c007020505960038164812b001c04a4537800e1842070c00701c1149e003911c89ef001c9e644cb800e2092209c007082510e6003940e884b001c735430d800e0c32126c00704990d4600393ac8643001c9dd42df800e4ed2166c007276d0a7e00383208527001c44d4253800e342a11cc0071901087600382928357001c40241a9800e) (q (ReplayFast.packedGroup 6 0x132a196c6ad018a0cb41d282d0878b0f141e08b0c8f0b0f041e18b7c8f071a8434e8bbe8f031a843bec69f17651dee26f84a48ee7138c2d647718d5e3dc23b7c69d0edb1a7c694476b99ca0a545da433f9a920cfc674410d8d6e04323b4c69f19391d9e65a8cb306fe2e6a3b2c74d091e1d8e350869f172d1d06178826a8e7b19fc9974733878a0ee4590471d878a0f0c57c4203a296080a387c6a114d9134635b84d08e13309461583b3185d089e4d08129044d19661e88bcb1342089e1138b68801b1e6c0b280110e2a0032159c2b30cb10c3e33f830e868318241a044ada49a12b20e3c2f1038d0a3e2cd828e8527106c14944b9877a12e201dc03b1e2d0df6356837c8837182c20d46e38eb60b52336c74d0dc50b662bd82d88a4f1ce429341758cda05d2242c69d0909076634f81d8806b1a7401a46ef8dde4ee2159c1290565017e732805e82cb39940b243b38e520eca37bc3c71729080e1018b168ddf15fc2c28bd480af27b402b88008a63182445b41e5827e14c4103824303c91bae3758bb5077a3392375c3c307722e9a373c67526651b7609f853123cd1b6659183cb17290b7e63b83bf164507960f282de8d87162c361450b8cea142a36bc6d7177a0f2c5a546d787860f1458246cf8d9e338c1df8b408dab1b5467583bf16951b561e283b916751b3e1e283b916690276359809d10150b5616b82d50d970c6415642638e222f8a0d8c6750c12090c9a98ed30d5e06c4a01936b06ca4bec20686751d3a098c7bd93310d9906c633a82431daa4cc430493530d9627b49368e3526d6015c0d8855325da3dea365ced50cb91a6e34d92788d8b15fc2c58ad28d8715cc55a465d8cba4e82360c0a524f11af62b9857f1b291aee90b927886e304e49ea921c81df1c5c1b880ee8d3732c48ee46958bd206a41b240ef868a17a40778320805b0c8401640698a0201a2267c23f06460a2a12fc25f099d00b621c802d00d1162609c8e28848309046e642a985522bdc1de8b0e8b07160c2bd858915391a4e607857b181103e608d80f88d17323c28646859f520f241e08b4883b7069407d81a28213027c084409992460a2201cc03903b6026488346638e46198a2c1ca9f0b063292337c66f0726408a337cc8d073a30421fec6491a7d0bf6198828b05123c5417e83fc8cd30f2c5d8414d829a0d82126d3e3197904ee126835f06ca04ec19046658cca0f0c1dc8b928ccb31dc1de8b948cbb0e5c1cc8ac288270e7464342a987960efc5bf42598e9a336a119c74d16e903268b78b7c814b08cc333864d0cca0aa4337866d046602940058cd30c3a0e6457440a58cde199433682a9046602940648da2814b19bc332866d05522fcc5b78233014a09646be83cb048615fc211841284b3090c32e82588ccb08cc33394268cc71c943938cb28cb7196c64d465d868e49b232dc3971a49196635484e708560f7c9038bd3265d0ede0af8340861f1ab418742338cda0aa400583b7182208cc1cb925918550ede336866f0552002c1c98cd324b20e74646433f867e0a540d783b68c8319041e183c1171919065df83c7185d18a630482348c3b090c90c40c9803e03244f6855fa4da13de21483450bd1102e2058db91fc2117c7f642a98abe090c2af8667266613dc00f835f06ca4dac02b81b10551104e1b28dd30825142e121850a8abf157c27b800b0e7619bc10945f5828e00022f3cc9d072630e22e9cf1118b1157e00593588153157c05483cb1635153e37f850c89ef4cc4121925909ed141e1ce8b8a89ef002c75744bf990e0e7460544b987960f1c58744ad838204c490c87110ba5126605885fa892f1d443a68bac88fb011c0f3444d85ea0a2220dc4271a210dce2568c6e8687182474e840d256d029622680a4854b106c6f3869f1af90a0e283829e84b31abc152423588563442119c66f092d03261218234801719bc00540a9869e0f1c2af40218a060bb2005c66d001600846f6400f84b2003a010c0210016007c3338609257608cc083883b274e032c898842905ea1d7c294922906ea1eba010c66f0506002c23e8ed50e76002c1a18283004205b42c184970cce1cdc30482652576002474e831510764e9c1b985a7003a10340648d11187202a42799064804319bc01042838cde0a0a172cd290d4e2efa141c39f0043002c17283430016007c33387370c12099495d83151076032c06882f509320084333873704ca3a74304801f0bca0a0c1c187af05da065c2068d110c3e12d627984be89334aec17a86670686002c6ce8af304ca0e0c3d781970bce44a46b344978cda319a23eced51889113634e86a517e1106e34e86a31af50f8661c8c6f08fe31621ecc40d09150d0e00582330cde0b963368dec8467007c333860904ca4aec1928315275e08cc17682e50d990bb6122823700650b9617a93330c52125a119c265257603449d440458292011205bc0b7046506ae20183ff035617fa142c6b1277908d600f86670c4603c4113c60b0c1a17a207fc72317ed02966f386a117e501865598342808b0e0490e400b8016018402286670d5221dc35485bb014a007c33392630292496489880fe814b006421880a504cd0116030800b09da1aa4113866722624964a08801f24c6052407f8045243a4ad400f866707b1011633384e7091a007c1c08e99046a4eac379826d008a) (ReplayFast.packedGroup 6 0x6c432d42df8e9a029493c8423049d0b6e052800f03a20434125874d04923aa41b28421021e0b6c65284c519310b6e75484211cca1d34007865d04c61a7434f80951939098e052927905b2093e0d8930e84971d3439d8155190640e434f842305b10436007865d021a0866092885d0cc904360e8800f014a4b2410c824b19060024086866f10de207473c424b84321a4c2bd83c11909086664583c1181d074632e8e451d5d06ee0d88662821b1cec098800904260434337419d807e15140b8c3c5180a0f2459141258e660b7a01fc71d0db1003e1cb803f0376049400787270cba02944e38bbd03a21b5c0b880ef1a6a0f7c6af92e30afe4c420b8c125001e074436b8bbd138e00fc0dd87270cba029484581711a6a4b8c0ce41bb872e06ea077c12901dd06ee0dd8125001e074436b803f0e4e197405289c7177a354c97180ef1a6a053c35280951abd03be09c80ee83770e5c092800f03a21b5c39380a5177a354c84581ba83a3197430e803e83774b8c2c29278824b19740928103007d04961cb8125001e1974693803f1a9606ec351830f1abd06ee2a28d351d52108436a931c824b197442e803f9826003e1cb800f1d5e197401f81d1024a1d340f782190f0634ec0dd8727014a067210cc1ef024a06ec32e800f007e3abc0e88727014a05bc982874d24f21a8438741ef9d5e059630e865c824b197401f8eaf020739941248103026a04940b284270749040e12486b306c6040c38a931482070924732836302061c54125414d905605320e8c5c105b506762bf927882eb138c44387770b5905be2ca82e28263002411f810b864e0ba433f8550807f0e5c696817502de042c5e5874d007e1c6c24186350362098a01fc00f007e05d432e810b037616542df813110a207840239267033905be1cb865d007e042c0ba84ad02de02520bac39703a1042e1cb874d0e3608640ba810b0ede120c31a81b1067d042e01f865d02ea18740854175843207bc3a68727014a1cec81c8c830afe05d210cc1ef0e4e029410c8b370d9e15fc39f857f084622041888f111aa1086632e885d03de1c9c052873b049e086439f424f91020c446968d3b049e35421a3cd371a52093c6a6433f9a5a098e6a88d672686357210cc57f207107be01f800f0cba16240e8c393186500fe1cb81d10f0207bc01f81bb0b0a2d1c5dc874d0e36124c35f833e83df0e5c01f865d001e48fc98241d1872e074401f873b274a151432e41d1807e1cec2c2815483031cec0aa857b207100fe1cb874d0e4e029401f8781030206ec93c41818cba187401f87810e4e0294964874d24f100fe32e803f0a8a060439380a50e361cfc1a38880807f1d3439380a50e7607bc39380a50e7e222434688870eee220418886f503020abc007865d02da13a40e88219162a108c01f8514843313a40e884dd0d6219742c88009047e0c3c34293e509de00d48e2847f1a99074660d8c28807f1d5c94184dd1b3e12940e8803e8303197442e81808353347c7888d2083031d3439380a50e761cfc440818103524bd20f7d27903531a7c1da41818e4e029439f88810622003c32e818103523c442118c210776338a0d4cce7184d00fe0f7803e830348fc80041758d3e49e2007c397001d042e131810a821315fc2b98c3e80bf1a845c6405d8d5219fc0848a9a801f1c9c007805f0d3605d40d4865d21ee06c43a680a50e361cfc44083470f0601740dd8180835319742cd85bb02720034798913d0a561c5c281842b02de06a41b1417582ea0e4c6124175814a003c34d81750f0644343a68727043105d634d80090e4e1cec1c982130cde309435b860302e91a6e34d865d00be1ab4384c243012a1cf400b802b1c1610ca34dc69b0d5b017c007874d0e4e02941c98c2512820c3c1ef910d0f0208621efc67f07de0f7a085c6ad156e08ec1938be3021604d416b832d014d1a6e02f83710cb9017e00787270cba0294384805f23ba1d3438d873f11020d1c0dd869b0d421e0c387c91901290d1e1888e6504923aa41af836508420d1c1a2810f026a00cc28a8427166e2b6c68f405f8e12003c3a687270cba029409c800d00be06ec34d4095812a090c38a92e880bf00343508781123203ba006c05f1cca09240068b39227a10c41904709801e1c9c052873b0e3647741c98b110e7e220444383110c661c3c5c08791001240e43b587088e1f1d34387476b8e761aa433f92631102250432e871b168644c456d83810a860ed2007c65d0c3a003a02ec76b26fa1354699400f872619740078727014a1cec61285730ef201743c5861704263df44408887062218cc38486090cea34442108f1118191de61c98c250e4e15cc39d8c8300ba1e2c375c779267901762df81330b364c02007c74d0e4e1974052873b001e01741c9878d0e7e220444383110c661bac3c5814f0d4218743c8c79117011e2e30e90388dd71c9c007805d014a1cfc443863311020c441c9865d0e761bac3c5885d0f233094913823f0012108439e87088f1b197439d861d02a91e2e30e92c88dd740e40988ab70dd5003e8ee8393014a1974393878b0b8604cc39d873f110244f40f289410f1a10ac5b48021001d1e363a6873b0e36123c30b876e8f171c9c052873f110e18cc39d83930c2e079496480090e111e262b98ac481df03bc1b043a586420d7a09ec13d0256))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec02b83e50182012400b8027028a147c063802904861b9c39e840a80af01a407789ed062e01a40c581bb07ca090c4008057243e1b9c363800f055636d4059c20f26ea45aa034c00d016601a42d9836080d302cc00685bb025a01a42af8522819f46547ec8455231501a638b8068816727b4006858d0a3e145c0a0812d0486089c37384cb06be0c841c683d6801b06ec00680c108860c0c04d88e1083a23b44d9404981360204041880d124e0ea4453400d809203bc0248be304762adc078800d009302cc0c089ed03760f9400780cf060601247938e9901d2200413e826f02ae2d942c0912904c6324a0abc00f10764d2c2c081571bed033e0dd83e5001e1ed40578927062e16045408aad154e2bbc79080ce830302cc18b85aa816727b412180b301e20d7a059c24301660d9428f873c8167090c1b2835f016603c638a871709ee0b62059c35f0e221c5c38582290f361c541b2810f03760f94007851f03020c0c14b80eb01d220ec4d080f10dce1a0432c820f0166466c8b58e17019902ce059892a83030d9428f835f0e221c5c3858229068a1e6c34a8715028206ec00789a101e233d4373868109de1b1c2d4820f083e0f940078181082a06f4171832706020dac49382db23350dae1b5841c883f15241eb441d883a06240bb8f9a883b434c0bd8fb4865b168c76085aa83030f941968181124d102e19b8a3a87af50fc20f43c58de2280c5198565142905563918a4681672dec0aa8d8b079602ca1e0c4e116f10e966e885c91b810dfe6f28ddb0b923722181c795256a01241b242cf9ca20b3a142c04905090bce20183ff05e6389c15880ca833b138c64e41818302067212fc75d0eb6008c181825e8367152c0d98b3c86ef15840ca8556867f1bb42ff424fa396093c8ba4121867e0484237846308d23f92196c377065a113c230918886ef461c7e8845523090da67b0853700650d8e47b88ff21650cfe090833f08ca11747fe433f9fd211ac8d7428585624ad2090c2850242117c2308ffe82433fe423391cc81e303c40a08120865b3f4c2248fd685b70b6c57184df158d0c9e25d8c9f002a2a9a180c18d16ae33ec5e78d75052a06bc86742e395de00546c142df8c1233dc3ad861e85b3148c3af8624833b3bdc0ce81771de63e7a069c19105b2034a16dc4dd09c62b220b7cad502dd034e0698fc50c563f2216cc191031205ec86b862f21a10a168d891ad08da3f9a069c62d01a5098e131836d06d243b2131cc7f229d06462698190814f1ac4053425f898650fa127c68f23ad092e400836484933af45ef42198d5e109c75341bb848620549ac40a786ca04d4081828505a2029c0628e508363102c1bb418182f60604879419d8b9643ca0c0c461089e43e2092c4e3024905c68e191b30d1e45b20b7c16f0b0e15b456c416f95ca15d46dd4165885613ba0abc25f23ae460436d91cc817702ec6f1415595ea37940ff8b7a826f0a545ec413189ba361a05dc0bb1bb1049653c86e4821b137c2118672801b3aa428f800c81df3aa41248056812b132c1668e76807f37b45fb91e31afd00d639187251a7d003e01a800f19b500d600780350cba1d34052871b1d5e07bc04a8103007e4b0c24780ee812b07bc757800f014a1c6c04a803f0eca03be436888102ae00d40aa800f014a06c4077857f190a2e641bf8ca681df15fc6554095801e00d409b81ef1d5e05543a682491d520d942108125021e32bc2bf81ac806b1cec32e803501de185c0aa800f014a1c6c086813102de00fc3b28881012a15fc0abc1b122f102564bb809480b7108402d41318cba043439d861702aa0924081905906ca0d7c09a8170821b1cec32e803501de16540aa80a502de107481c83d7181a19fc23f857f239503be09881550e9a003c32e80a50e3605940dd819d007e055c10c848f24f221b4077810d0301086632e813102aa1c2401a419d826206ec0b281550e9a003c32e80a50e3609240818ea906ca0d7c210932b021e04d40928171026e124493c86891b1a144c0c0c573194505c619680a7060105960b2813182aa00d43a6800f014a1cec0ce84bf20721c942b4818102e204c410c81d19c160f7a0c0c1550e7640e400784bf09f215a4392819d0e9a02940e881810c2e0866961927883a332fc0878a30833b055400780a50e7612fc81c83b50e4a15a437541818f0a1bdc6024155806a19741b88eae826f1a743b4410d8ad206c43b340ef990a15a464340c982522da44d08127026e132a01ac10d001e197439d803501de4c1c064865d021a00d4081800f04321d34052815724f2055439181b1198d055e35092c3122602520aac6af0e9a0b6493c84210dfa0a8c087824302ad032632e810d006a040c007821901de1d340528b9926061a841279278806b0434007874d014a1cec0ce8155030240e401a813103a21a8406441d1a4f20b6439184210cde182433a8d1082631cec3a681310012084c337869d254d00d639d8155259204c400482130cde3e5c2718d2300690676086800f0e9a1974052873b071206740aa84bf0e4a15bc93c86a10d3a084c09880c8833b10ac2e0819d259204cc420913d25090436007873b03a24c1c08681d1001e1d34052871b04960b6c3b1849124f21a2437e8263194a326416f850c84c7029400781d1021a092c3a682db0ec649e4391826305be) (q (ReplayFast.packedGroup 6 0x8cc8bc873f0dce1bec393824108422cc42f08ba284671c6c440824304be08cc247425f96160f1c58f42439102090c10cc81d0e360862121c71b091e09641c98e1e806f0f245c34005814a0034002922f1ba602a45e592788027128c339847f09b233043218adc800b2f2c00783ed001a029412186750dce108473380132092409c4408887103a1bd42ea8777006e0014125c71b091e1d346c240058dce399c2108675014a009426f86b507461b9421a83050cbe3c6c002849724f100de01b824716b100de38d802509be12943728475057e00dc17082190f1d004e2c69071002644e2121c00f17960fb400680a522f2221c3bb86331102216c97b921724f2092c12185d704be098c1e38aff16060ecc582426398de18ec58c425f87960f24637863b1711092e1238249964a2c4a123c3cb07922e0a121c73f110e1ddc2ea88810dea009426f84750dca129401b82e1057e1e3c1e48c6f0b5a2e22120d2af18c908ee39d92cb1eb108663a9824707922e420ecc58526dd05be0b782191d7a0762084d0f7073a0422115c891087624ca114ccf11d7a33ca0ecc1d91ae1089e28681c084331a9428a8ebd15fe046c5c241fd9b4610ec6c841e58a9e123a0ecc16f0d4e09220e0cd3b1b5e2f6c8f18d6e833306643348b3e83330ef41df8b0a831735b40488bd883132ee43508d528303164450641719a56358423f8d4e82df05bc6b586a717ad05be35286a31789055e0d784fd03b1019e35b81ff00cd053607684f0826f04dc5e786a317fd019e03385f0828b166492541038d4a040a0a0d2370ad504fe6c9843b1b49003676a800c827710ec0b841378d4e1a946c341358b0a282a096d2310045047e13682710de504662d684772095005e5608017169d040e1e1887081eb19fc54d40318f2a09e401840db8ac6205c0b7403189da1be2006c243001a00c42df93dd062e036c363800d037607bc018820f0c3a07bc6da83e50b7e2bd48998177031243c47ef829727d2078a06dd26d0cea3d1c00681bb01ea04ec06381ef0d9a036a07ac6750e2a03d4206935281eb19d445092ad1dad036e00f8087010a0f945278db5096500c600681bb006204ec42c81ef0b8a206418b8a4f144a27a4519910f140500c600680310206185a067d1a32322116c7ef40699b5204dc680403180621064206806926a5015e316862b229900c603481bb07ca00340f78031019e079418b861d1b6a083c02b40cf914249b2034c031001a19d418b81bb03de0f946da820f03ca187402bc5ab0b02467a018c1bb07ca003402b80cf004600c42e28859027610341f48803037607bc1f286c7087e3d1c6da80688063003402b80cf03760f94018813b0052021404d893110b21d7c08c81ef01ea3d1c5278a2513d224b44d78985131900c60068057006224c406d861716ca2214341870b0e5e0d8474386d106ea113206dc0db001a015c20683e903760f940f786c71b6a10fc03440cf810e105409d405783760f9402b8023001a20440674057819e003402b811f10061c14442411f801a187400681bb019e021c09d81ef081e0fa46da80570d560f942d585811e4647da02bc00d0376021c09d81ef005e1b3436382ff025a047c33d872f00ad047e0dd83e51b6a047c8fb412da4d212bc715411f8e220c54150827d06bd040e5b288850e1607041b0813f065903d631b813a819f0c5c06740f19a1e35641e78cce819f003430e800d0c2e033a077c2f5066d033e00680ef0dba160427780cf10760c0a067c1bb07ca033c0078db481df00340f285aa81b73d1c36340b79b5e3d5c6d540b3874a3772053c11f08da3b147f8402d814e49dc01691af08a246a2053c53507a646b422991a6805b117422591ba801b003401682410476040c358806f17c60d1438587110e2e1b2c05340ad9fba466422a918e80df2ae416840698b42363c2ec837f233900ee424836e805b00b4121867f284100b600681bb07ca090401d800f062e090c2858219041e36d41af86c7005a3ca419c8a4f135e08ac496403b801a00ec1b881bb07ca0c5c121836506be1c2c38a8345001e0aac6da80690d8e02ca034c6e70cea4bec20692ee80770c5c01d40578c1e4884977404185161d04143403b84860d7c38a92e900760d7c1a2800d06ca04d402b81bb07ca01a46da8df70556010428582191bea083c363843922d624b414a89ae808313bc05691db228e4654831916705721bba01dc35f0e2a4ba402b85a1001a0d940cc835f068a1c2c38b813503760f941a780691b6a37dc155803b0a1608642ed83a706ed00ee27780ad23b644b48a3906322ce3f5c01d8041057202da034c1bb001d015e722800c802f07fc0fe8d56801b005c181806f00d2003400b830301d6036c00b830300de015c034c2430495015e00b830301d606ec9c2829704be0314074805717c608ec38b870b059d015e9368017060603ac0748379002e0c0c060806f064200342dd913d002e0c0c062871701d606ec9c2829704be1c2c07a8345029a00342c681690b32147c1ae86e7001e20ec1358db5041e45ac89990f12232454c0bb87ac809316ec2fd4017801a06ec1f28057002e009c02481450b7601a42cc8e490bbe17e2034c0570376026c03480af117622cc1cb88dc80d3003402b8017004e06ec1f280c1009205142dd858d0bbe01a424c811880d3) (ReplayFast.packedGroup 6 0x66a16dc00d0b1616143648a9085a715cc2c586c3073a2a3a152c73b120200ec351903680eb01d406d8005001a0a9416980ff001a029410c803505560b12169c0db001a001403a820705a64e341ce857318a50b4e06d82a5000a003407f8075040e0b3e01a80a5058b2d0c15cc16f24f10a9603a80db000a00340528219054a09b65a182ab242e09b2155d1dd073a0762152c0750b761aa433f89c484db00d493c830f0493141c12442698e4a1c8c5074257a7822f9a125c5b713cd0926845877d177908662c88218840f16ec3e7826c81eb2b5c53d91e3158901d600680db00ea03fc07a8035014a0424103420b9a8231ba103cb4324f2081c9bf4075861e01d207ac07501b6001400680a5061e03d4124806104160492124c00d01b601d418780a50afe03d207fc373073a03fc3b68d5e81ff1a8c34e8d2681eb2d0c07f80f4840f089c993820681ff1c6c1b982a5073a39e444080ff1abe2b6c69442278e360794440873f0df64c7a0f2c31103c9082e358824700224cac22c81a110920b520f5c20b186501d603a80db033700341bd40358e4a1c8c324803482df387c1ce92e2828718fc6ae41258e76310203ac0db001a443405280751796485c07a8bcb0e36120c3bb857f038103d690b873b24f21c8c31f8eea80eb1cf4006845900ea1aa482c80f50cfe013414381eb033501d606d800d000a029439d816f028601d46208bcb221a1c6c90b812524f221b4391803f807e35720a1c10902860c6c5e5910d040f1cfc44092790496108c9bf40758e7205842ca9257275202e413080750ab905be39e80db001a443400280a50e3610840b78bcb0286058405c8263242e158c93c848f112a1bf4436882d044d05be0b7800d08b2001439d86a901ea0134155416f801a108406d8005014a05bc0a181610b2a02e413141a182c216540d0416fa5d21c3438a87070c26504c40f414382120c6c39f88870eee2204188910d044e1bfc0b79278827b1c4c09e8206824b2f2c02d848e81ff1a743518d8481b7100c19180ff0ac6100c092873b0c2e050c00293f52616170c15c88d115aa036c4d38431085204ac16683510492132c96f875b26bd050e5438256824b100c19180ff028604942c2858b15cd092621884290129049607f8143058a100c2b1800506620494120821989fe0d540b083a7068210a416c4143858a100c18280ff0ac6001400680a50e3616ec1348249066204945e58143242e08643dd84da858b03fc36280ff0e76491407f84030ac6001400686bd048e090ca14845904fe188a15cc13313de0ae215fc4d90bfd09062c282408573170c95e40ff88060c8c07f42a198e60eec68d40ff8e7603fc30b8403000a049439d80ff0c2e2f2c2018305001a029438d832f063a0a84126921705710a8671380ca81ff03fc998800504bf100c092d2bb063a1b3207fc403064649645e580ff001a029415040ff801a0014201825f04d20c1405292591796016c90b80ff24f20b4c39185c71bba04946f642698c8603b419884f284bf100c191800d014a485c134825f001a016c2018305014a1c6c90b925917960ae693c84830e46493c3bb8ddd098e37b215bc31b0d75097e92c825f0b2a0c6c90b8bcb001a016c360425f88060adc92c8005242e2f2c006805b014a097c13f86271eba1d7c19f425fa852097a134d259179609a215bc421001a016c052921724b22f2c0cc42ab834a23a40cd41b58cea06d2154c36900661c5c21f85608543485c134427189fe164439c81612355050e27f89a7056e050a136ce29058a13fc2c6814381b20a7c0a140ffa42e0c6c07f84b924f109a638d80ff046612e4636419984d249e207fc19901fd098e8ff80e281ff03fc93c425f863649e202dc05b055109569b193d90709091e0b085950681090e2ca8161033d09062b98dbc846739e432242198b161e220f7c21506460c4a002c00526b207ba0e1c4210dcd02a662c8c39188a02a463740df8ba63112054d32d04aa270201dc03b171a1a9c61c403b8d461a945c14005801e00143589031042a0024191803a802731144e08c58800b003c07b8013000a02a42bf91488153004c002800d272d004e5e5800d014a004c1194037986e128a009cbcb001a0294009803700b70f241e38b0a806f257439f8219163d004e90b8005014a49e497b872701be1b9c0e18cae800b003c07b8005006e004c054800d0726016a054c5851995016e2c28c608027003401b80050bce02a45e5805b1ba61c6c24183930c62335c5968b9f1982004c048847f08ba128202dcdd30e364e3c58d8b8d07c2016c2204037800a2f2c007800d048e090c0068005001e2f2c12380370481091e12f8247187a0e4c650425f903608e4124c58b04920f241e38a62849329d41e58a64848f485c124857309be1c6c1c984830c6232e459882471745092690b871b090618c42b984df18a62e4458f82478882108433942438486161493242438b0a30d201bc585006e2c041e38b16806f0f2c01b4241801a09043a6800d0e36120c3188635048611fc4f582470dce108424f4247848e0e4c2c28cc6848f161462f424384860e4c2c28cba8487161462a424198de0e4c2c28cc8800b2f2c00680a5000a08ce0548dd3245e49e2002c00517960034052823304820f5439f4241849222045e58247049508ce00680a50e36))) (q (ReplayFast.packedGroup 6 0xbb4166816327560e1a044c089049905f639b925d0ce205f2100c6030cd9005e2c085ab002d05f6132834282bb38746fb40899c3a022463a401785360fac21e81471dfa005c853415b8cea4982044c0631c3a056c94681d90112158c2bc856d02fa19fc0ae8d8f02c206fc1a0802925d23b3c176850504c50576354867f24c65044898803307020572044cdd50e3e37dc30b867f0d52498c6b48c031bb62dec1008d0d1b1609046d884fb0112194a053c0a72381090620d83810a85076670e903282fb36b41388dc482b7387403192591bed02263508df480c7018c15b815b18ca1b4c044839f06c21b4c12f81d917de0f1c00582410afe33fc6cc82c90c6a05f46cd42419bba343c39186e883b309c457340898da6097c1208c4b18be076492888870c660222120c6d304820d865f586a517d109065f783c704810d5e18d835724f10906369825f001609041abc74d1bbd090618d824124f10ade031824d9c3a37920dfc67500ba0994122852681df19d4304841b274d025e33582b680c7018c0778096816b02d41a540ef81de1a940dccbc3073a2e42077c5850016138c36980ef0e6e19d430492bb00ba09949fd86b5062a08dc122830b0dbe00cc437843f103a06a2077c00b0b0a4b240a187230571025e03184e30da638741b381bf0e6e19d430492bb00ba099418a866106160bb421f8417083633e427781b9107603442ee80ef0706499c1bf911f22b6465c8b8912b012d06fe70e928d037e1c7c63a41bf9bde19ac6b48c03061206fc6fa40638da6097c70e8063049a1a945c8424d98ea31ac126835680c71b4c0318bf9049a002c38f84e306ae2fdc68a8751067a2de418283fb1cb637a21abc58500161c8c35d40638da638745fe8e1d1baa1c7c6018def078e19ac27186d3041e25fa010c0630992008428c435185ba1edc30f434b8f062ef43528d5e8693109c21782cc868f1cb40d243459e0e4a5a19fc3c925550cbe584811315010c9e1a58f5e86430cc49f68a1c863b4e6c0b38382862f10b4676431398a22b641cd8d4486072bac6ad839b18d10c062038d5685eb272c63742eb95022e3c1cd8bc085372b449bb8d3881c716540b083a70172038a06fc00d0b2a0a6c06f42e382c216540bc85e285b7139460e83c916790b5e16b8b8f077a307216bc3c707762eba16ad04118e90ade15b877285a713e4906864e8593174468142b78b9e0eca152c02f0bfd04c68ed81311bc10a7e8a18dee851f15bc51c42838aee100a0d5c5630b7a06aa0a5c349029508a61ce8c3c826716ec099847d051d088e22283e683cb253c4dc41dd897622aa070c2650b2a4ea422180e0836b23841cf8964835342c47a7412f9ac631ba05cc3e7017103e61ce8b4d1a8603e469b4095812a04ba0ccc21f006505be8c7863922a1052e12e90a2825f41d461440f581ea0e4c20940f5984a0e5c60540e9812211fc83440df8b2a090ca14802900e2052a06dc7f9005f03ac2794029805e0a0a00dc01b0051018e280806280cb18241db40298052019205bc0e51e7a129c055409f8afe4cfa008c0110012018203ac57f0846089a030c00501b6004402ed3310cea06d413292bb050e03a4077402598de0e7405b401180ea004401280db053d009603a80db001a029439d805d1202066c391861709ae0184169873f004a221c35b86330eee027c05b406180ea004406d873b001a01740308617054a066c39180a508820b6c05440b7957a31ba04ac39d26d1018639d800500ea004402e80db001a0bac30b80a500c20b6c04a82d2813f0e741d083ab01ea02261d98c6e80c3066c39182a5015101760088075247e036c006805d0b4a0aaa02ec00d01b6004403a923f006a029405b40118022036c00682f50446004402e80db000a003408480890249004602e80db001a029439d871b00220184480819b0e7a1c8c07f873f11020c4421181e50a2a0d5c63783ad0d6e009201fc7070bca132a008c05d00ea001401f80110e261c5430686b10e1a2f1c16a8229013e07749a3403f81b60034052871b0492088c964816f24f21c8c247886d007d02de12480a9a5920ae2044c161048e165492b84b50c49017606d800d00ba0bd402e80db000a0034084830102490176164842100ea036c00680a50e760224030890103360174391873f1102221c18887770a2a03fc113835718de13441d640898e76036c05480750592185c00680ff0d621084052816f033204bc44080b70dea0c4418283f701be0b5c0d480890ef504be39f8e79249e37446f48ddd221e369a05bc881110e0c443bb80df0dc21b9405b8f11071502a6995807505921ac421080db000a0034052873b0b7e185c18080ff006a1cfc44086f5062220a416a8089015204bc15b42c9801a036c1248421000a029411182c9259204940b792790e46089c7b28c4285930b24084830105e90b26964816f0492108416482e306034cac2ca81612852067c02692fb00560f6217ac57f00c1088e111807485c700d493c42c980c20a94113415d82ba067a14fc6b105924f9409640df81be0e741a34095885210c427f858d091a0a7c04a42298052020416a4095885204b404a412f8ef608a204fc6b1013d014e0978052813f004430684cb013e0b52054c347073a02a2170c6a50d462eca114c22907760ee4610419b8c96195203ac0db00ea) (q (ReplayFast.packedGroup 6 0x11605d800700e231e43a286b1001208fc2cd802118b6095c2188429008a0b34a04828d05aa37bc63a8df5041e1c7c10040a99d6236c463a8ee71baa0b5416940719c3a001c004823f017602dc6c780a9016a37146c88dbf189e002c00886111cf201c44408b5f0622501421080ee816b02d400580a91c3a02dc6c78007001236f418d8dc11b8605d439f40b5815238746e440a99c3a02dc2d08d8f000e002411f80a9002213bc09880b51b0e36b46f08deb272610ec3db91b6816b08fc00880b4815303e405480b7000e047421080ef0bf90476005809f1b5d03e60ae80a9800e02dc70e8d8f01f2002c392873f11020c443588009047e02a427c850d08421894077870d07c6041e162869d025d03e670e8007016b002405a8dee81df1ac411f86250e0e1c549868255042902de70e8007047e02ec06480111b92001c05d8e1d047e03240088df7000e08fc05d80c9002238740048def1c3a02ec003823f0192004405acde5012e37d2054cda11b4e025c6d540718b8a028c65f81e3024649a2030c007007640ca02ec19b060500ee358803a80b708fc35882150b5e097413082ac802f051c180843d002e429c1018c30807708fc10a93630b5d001e05b803b000e165402d805d0e76038403080290c2e052c12386a900e10186003803b016e1654030814f00c2001c05b803b02c2165402e80110296016c0ac80e100523cd40cf4061800e00ec05b805b01c216540148247026500ee003803b00b602dc02e873b0cfe1aa40be861724c60f7c0308245008a092402fc109059d00ee02d805d00be02a401d839d05c20b92054c05d00be016c00380b7016a169408485bf001602a439b82650cea4aec2f2811c80bf016c02e805f00b6017400380b7016a169408480ef001602a601a80a8816b016c05b805d0016001c05a8011048a08dc02281090352220444383110eee041c01d839d05c203e2083d10d0e36123c0e0865100ea08a40f540458b76166c02281490852148a05ac05b016e0174005800701de00d401081090352220418881b9016a1a9407c8c72816b443415c405f80be1a7405a40218b36008202dc0b7000e0b8c92c800705e6001c05b805d0472041c35e805b04be0c6c11c800b0e7e22045e5871b091e1d449bf84870ca1041e00381ab04be01745fc921700b61c6c18d800b10f502de02e828306f500de353933d084600da02ec283016e041c33a81f100b9041e0a2867f0d52498c05b80071c3a0a0c30b82070a4a041c2ca8247005201c20a2c0071c3a0a0c05b80bb02961654123815900523ac40998d6918060514038814f8b7e0a94a1441459c3a16546ea875f041e37dc15f82fa80e305640b085950a5e0684038803309161034312827d0c3d04ce0a585952852040e35780710066106c213827d0c49022e2c6808a816f040c0be8103016e001c70e828307be31d46e4867f0d524a346d88bfb1baa3b9c758856706a5040e003828302061cdc1328675257601743048e9d062a091411b830b0066106c206861f0ebe047613280d10d9a20ec1c181c709e6059c3d781970bfd044621d85670e520a8c1698895023a044430386050e06111c766853d0f3e17340a94103816e0a0c70e8df71c3a37bc0998e1d1d6235a43358dd5041e040a099ce1d1805041e48082eb07d6051c21e814e81770a0c0ec40b78506001c2dd8145017605f433f86a928220acc93183512262011418982eb0606240421d861707d602dc0488e4f111902ee003814518ea0a0c0038145251a02ec39b82650cea01741a18107045e091416f830d17ce0ce4087859b062e0d6c17582f50fd20a5470283b1079a0c7205dc283000e051494681630b36008409980bb026e1c7c6b48df716f637bc601829f1b1619ac18480910f760e347264163800e0514141903282b316ec25e414f8122000408cd33b01ca450414540bba6760d1a044c73f110e1ddc08c406397fa1c7c10780139bea4dd41008dee800f001c04480bb012a002c00981bf04e204946ee92870e460ae40ac8188802702ec70e80630112001c1d786a90cfe4a1c00582ab02fa0d444fb80130b4246fc1ab843b07e20622009c0bb1c3a0224005800700c60ebc0be86170cfe0254009826c8177053c0b1817d0175053e00380631bc5001e00380890b0a002c70e814f03fa185c131814303721c8c16286a1025d07f60a7808900c617f202fc34b016a0e7402f414f800e053c0b1c0f70cfe058c0f8c2450499053e00380890016018c12f82a118e637b468d839f0e461d4457982711b5e2fe40a74007800e02242c2800b1c3a05f433f86a90c2e0c6c1a880bb221a07c42d08f5b237e49e40fe843b028507f610586a1176d07c670e800702fa02ec044800b0cfe185c13680ff802616a401040bb8662503499140138482183411a40078112002c2c280632712001c39b82650cea182412f83430c82344407f82b8800f018c044800b0b0a4e2439f88890d1a220418887eb1c3a176405d92c70026362400385a10bd607c41c691bc83e307f4224868a800f31cc35785c108560324986822f048a001c08781f11a35004e2c293890e7e222434680bb258e220418885a9053600842f68af3073e060c009429b98720e7c5644263a4ba19c49988059049b099419282cd24720bb20b1c67f0d5203dc991816308360c820b1c2450e72) (ReplayFast.packedGroup 6 0x6ec3a485630e861c841c8853d106e0c442b58b1e8153014401b874903d21d0c39785630e4200340548007015a0e6c60c40ad800e3252054c391072a2c446118c25185613e42b58151087608c2028c2f300a2003403bc077000e3064044c395186501de003839107363252028c2f3006e1d1c3a1872f00ee02240038169018a02b43ca80b50e0a07a42df80b1069e02a4335806109ce3b7c0288d188153001c05440b5800e06445618aa9071e02c60068a98815b0bcc01b87430e160d7c0f485bf015a016c14540ad85e600dc3a180890e0e0bc42a986228113001c179803700ee1d0c397808901da03ac04c40898b7e0bcc01b80770e863fdc0b581e3030e039c044405b852e016a03bc00725360ffc05887430e9207a403b8747071a001c0b480ad124e00a2056c74703d21d242b1874300ee0e3405880b4805302b4014918908b63f5a05ac3ff000e39c4406841d0b8e043c4488933119613e403a8511036102c60f485bf052e003402d40a995420e3c55d406180c22a92051c0070425028633e809f8e861d243838731046a168a04ec7430e0e0f7204acf1505fe047a044c4b701622dc2043c5ab0b8614fa042cff70e85020e20d82ed052501de39787350b4d0106003804080eb159c7664071800e0842035c007001a0842034d3e70ec1018e003935880c32a541c78abe80bf001c07a8c51266e32da02ec3451e0e2c72015c02b0b0632b42be8ccc80b7079c0f180fd286101161b18173031900de0069032806b001c007402b8b062a9a014c46d08a63f4a012c0c509e1008e215820c800f001c04380c7004a008c1f381bb000e031c0128087004600dc1f34025801a009401b8029006a001c07080c70056038a01ac007018e00d413293fe806b016c003924702c200d4003808505d24b2433f801f00560e9c02e812503aa01dc03a822711561084688871300890176530800680b7001c06388af000e00ac1d38161016a01162ed8a7c806b00ac1d38354805300a40be8037004a0114014805b000e1d1404282e91c161a6433f80c70da2185c02f803480b701140e78028806b00ac06a801f010e02145278a4102762852014c0070056056c01b8025008a00a4003874514c2007c0438081021200d40f281d50e7e220444383110baa4cf445585bd0d5e1f5426084d9084247644aa839d138500a600387450252389c0038029003e298401a81e50ae60b12022c037008a05f40038be500b619fc06386d1078a007c0438081010a020c2d08617049e44948388903039644e202dc0070252001c5f2801f0c2e09b45304045806e0094003802b02b6016c0038e1d003e0304043808109ea01140f281d5013e108421181dc80b7001c015815b000e04a4284805a808b0114520405b800e00a400f8a47008a0aac01a8819058901165278a1514ae025c5194037804a001c00f80c7006e1cdc132805b1c4e31e440d867525763a7421a80450b2a090c85193a90d9a50a40878339079a03dc198925d06f201ac117842109b211cc40987eb0ff60d6c637893b27e6243a02dc03704ca1cdc003801f0cea4aec74e8435008a05849d491e901a209c4198925d06f2108426c91ab0ac628ac23c8a06808b00dc13287370cea3a744c18006806f001c01b8e27008a081c06f4045800e19e401b8c791c4e206c70e80c70da24c8c1e88a6104d203042ef80450ac6325a022c01f24f100de70e8007006e05840428215018e09c43689323117e29841e8867900560e9c00f85db0ab2055493c4037800e387406386d12646021410a83d1117e19e400f803704d249e41478134806f22fc031895e804b003401240298b6e092c34f8a4c804b001c70e81b514c1001e0068006802f2d6c09f806903164152008cd391a562d3c6a28bc102e200da005c1c92226072470a9090800f01c4003800b008a0044358859502c20d04054854c802301140058e4900c1002e0038045002e002c11f8009002200a405185b1004a052c02d4029800e011400b823f002200a42fe8017000e011411f8011005200240058025043204940a18723020d009604a84d7033600942c2817524a100a611f86b1064616c405080b90b5e0224140814b0996040a00bc007008a08fc0048017248e086401493da80b717143718bc6805308fc0a581610d6200a43128627263209d413082ad05a100a602d81610692109c21782231329005e003804500b6005c0048e1d07e6017448081310cd60fcc17a86030d6e121423f8ade802f001c022805b001208fc04e8e1d016e16042d58017005203740618293063209d4129931b070502de4d0870d1cb9016e10a80b700b502e612e821506464f641fd40b7829605e415640b5891202e2054d42904fe09f413b82d121460be49d440898e720c9a022c04500e3001c5f28617061d011605d8007047e011400880c918f204240048035001601c4105861107fa1a7426a828d01860b12038c007047e002405d807118f2011400880c9021200d42fe823f002216f4064800b18f21ac4004873f11020c449b281431d7a1084044812e808b02ec0388745008a37da01ec28d0079011605d80710e8a372405d80710e8a011489780bb00e2011405a800718f21d143588009047e18943008df50d3a02a205ac0bb00e21d1405a869d1be902d605d80710e8a001c63c8045084236c46ea82d525f1)))) (q (q (ReplayFast.packedGroup 6 0x5b400c800b07220e64340801a8017002c0b68014801705b4340800a809f0cbc5c7404d818a13d2024c04901b20e9a024c049028d012e0dd8c72808f13f4023404989fe07ea023c5710a7501161c7800a804304a40104041800e4b4a01fc6a70ce500e618286a3078100de1918215047e1e5a01ac20906f900c600680a28057044c5b540278d460432008c67f002100764258094802f108c75f4011800a001c00b85950b36074435480110e0e188430f9259001e167c11f8bfb001a4a346cb8dd50842158c01b4011a4b21aa400881d1002e166c5b6812d002e0744354859b0822004430f800d004e10cc38c80071be1004600b870d03a21c542cd801d103e18242ca82dd002e00443548f090361007690f860900b218340088040802f005c01a801d0bf216ec00881d100564cbc97d81a48057005c00880550349009e9f58620802f00d42fc85bf03a216ec3548a9b0022076c0d2800d1e69004601a81d10d5200c433f80110c424cbc38687150e0e013410d881e80231aa433f82790df213b411f81d1008e00c4654800d0de650fc137861708060124008819f108e001c00780450fea005c21b8b4e802f001c01c83a90532074a008c04b0d5219fc13c800d006232a401a80490bf216ec7588617047e100c88681d1008e50fc931802b0a661bcc35a826f02da3cd42548459004e485c92e8c01074e1804032803f001e37bc6cb801717f6004402782e7076a017c034838f13120142034cc6f02ae3072028c38f0221013e5b98b61163a2d9c5ab874b165d0126354867f04f21be4137803103a217dc0cb8f0924e601a2018c67f006a074435480310c424cbc305804d04a2012421940358bbe1aa433f81d1006a0de437984ed0be6013c10e8068809f074411e8617061e00d41bc8f3d0cfe50fc02280070806003a01ac67f03a208f430b830f287e0cc41f780e5006a011600f892d1212293c4f480e9144900ee1f28891005100de7088db0805b182c312402b854e4b547824023847e0024003810a8037003463a40198016001400c839115cd0066002800d18c9002e0058007000a333a00ac00704763382005c0370376008c01b8019000a001c00587430e924d2c15d87070ac60054016802b007605a400d8e390c4500ee003802300160064016802b0e9200149a582bb0e861c1c00a9235000e05a405e81f7071a06c2016c7430e0e1c14002934b0e921aa40824015800a001c2778ecf02d207dc128880c8017008c01b800500161aa4139400b8032008c01d8037000a001c277858700560054016800b008a1ed48634045830644da005c00727d200142d581f70a3607bc02281e1000e4fa4005404583c2399a016c005287e00b414b8121036215242d4402d805a46b4835849b238900b600280070f6a001c9f480870017002c05b4015800a13bc00c803b002a0a5c00d8285008a427401685a90b5613fc29480450ebe3eec246401b803607dc02790d902e64292027c177030641f200dd10102ee44da00ac00509de006401d84cf066a02f400a81f7012644da00ac00509de00640038121036216a42d585410a8e427400a80810e5a013c095813d0322006c154808a8077001c603839f193d00ae26e819c8047006400280070076008c2e08147013e16ac98380b703fe02d48534023800a027c0028037007600ac0db80830032161c20d86af000e02dc0ff8051010a150c11a80230a0603fc07d8707047e0e9c2b085c70116096492a884f103a08cc60b8bfd0e3e0cfa045c0a51bde19ac66e4085803202dc0028007028e02d42d58e750ec101463148147016a16ac853402b8d5e00640028007014202dc991833122ee1be427592b51b660bf432b8629028e00ac05a832d217642547c7403b800e00ec2e286af010a3d6460b403b80321abc2e28085000e0e7c67040378032001c056839b001a306200cc00715510016002805114e6001401b8acd003216f43a18705042d00de045809d007600da04ec09d01170014541808b003300640028af48117014424a8119001a02440f481470956000200cc73b006e06ec39d80071e3e001605880a90e8e001c00280191326257a00cc0a90e8e00dc158808b256a006404180a90e8e02c4002803705621dd47148051052e02e405b8007018e02442d884cc811700140548747006e02c41588051099e02ac323808b087a051c15e40ab800e133405b80ab018e024405c80c31c5205fc0c787b51ed1031e003926f1875030e00380b91c5216343da8f7302f640a205cc43d0be900160548747006e02c41588051016e001c1cf83991272162c00284cf16fa02e40558c070122029405880a900a23dd483881850b1a17d205cc647014a0a72002d2b50f2a00640418004816302a43a381bb006d02a605481bb016202e4061839118e9030e05c80b1000e338205dc22f038502e605c839f000e3d6205cc1bb015102de05b83910732003458e40b7800e2cbc1cf800d161902c60548051000e07a491a874303761c1c0a380b1016e2cac5948b27161a10ec08b838d217e19ac596833105fa30041288378816f02c40038cb9000e48d40588cd5000e02a491a81bb00a207a40a380b1016a496421d838d217e19ac66f40b5822a044c60440b1872202a40dd8c5303d202a40dd839118920e4405481bb246a02c421d8c6a816313e40a880510152) (q (ReplayFast.packedGroup 6 0x12c067802d0b2200bc022804989fe176c900402f8bfe00bc0d1403f87b600d2019c3db015e0124215843106be02f491f80c5016a00cc358806f00ae0024146871f01660362019c3db015e0124215835f017a48fc06280b5000e10a427f80bf00662ea49eb8205016e015c38f801280670f6c05a8049085602fc21880af06be02f491f872d018a064c003809b01f6132c05d842900661084065822d03e60a1c18282ef066e199c11c81650186005c2488b790d0e028404a803f012d032e2188007013603ec214803304b6032a05ec0070f6902d60248007013603ec21884cb25d102be0248007013610c421480fb0f6a064c01982250e2200b43b08619050d012601683db008a00d2016c00709fe1d7c2e185210a3a02bc05a82d9005a1c1c306860901360e042f48048816b02bc07d85210ebe001c02a80b50c3e026c26540b5847e1d7430a80db0b8617043968667001a19fc13d85c100320f6c2dd84ef0186170c00b80bd017e1d3c36380b701b202d483782b522f9036e00384ff0e6a14c4080821f06ba0d32057c3db0a3a0d043af85210c4a187c057827d034502be067827d015d036606680d900ed024e049809e81b302dc10040d78ada213205ac095016a25fa06ac47f0111029e23f807680ff01fc04880a681a7015c08d807c81a3001401a40a38146044c04e40939cde024a01bc0850b9201a2007c037001d00ee005803a80c3001c005806080f7001c94c40178e3e005c7294029a22e01ea007c00f0051006e007801a802f003c00b404f801e013a067c00f15e903360078dee8027003c00940c7801e0b5a02ec00f00b9031600782da8187003c09840bf801e04da05ec00f036502ee0078dd48173003c05f40b7801e083a05ac00f019902ce0078c5a8163003c9ba40ad801e27a2055c00f121102a60078a56814f003c64f40a5801e2f3a051c00f187502860078d86813f003c6bc409d801e2d5a04bc00f16ed02560078bfe8127003c5f6408f801e24b2045c00f1bed02260078d8a810f003c68e4085801e3792041c00f19c102060078db080ff003c5d0407d801e2dea03dc00f171d01e60078b2e80ef003c6fa4075801e300a034c00f1b91017e38f8895105a1fb40d680bb0e01015e0078c74806b00d4007c007001d00160028220808b164440b40058b3e1a04002403d82be15540cc40118d52004433f8272801f4d64007403b808a2a6201ac04b15e900ae9688787149500a60048215007a37ba00ec67f0c99006e0158c648007000c0088ec10bb9000e33e80110e92000c2cb805e800700741988be5185a1aa45f286770cfa0e340349263003a0c7c1358331006a004400d816d0e861c1c0fa82790076000c7f8918d21fa44d406b9156800700a40018057112201d4078403b8cfa1d0c383801d03ea09e45f28677071a0cc40088079005300ec03b802880f32f94677801b0d5219f400e8749032a1d0c3838c0103ea19dc1c6806924c60c7c1358331006a004400182cb00ae077c04783f880371aa45f286770cfa0e340349263003a0c7c135874906660cc401a80110b46504495a801b0006015c0b489271d86034c059401b803a19dc19980110cfa1d242d19411256a0e34006801b014d015e8c8918d00ae02ca03bc0f1014e01d62e4801880d301a400e833117ca30b2034c6a9002219f4931801d06622f9421a87430e0e07d413c831f0cee09ac01a80750052000c0678057016601a203ac01d06622f9433b822a80d33f6c22d91a0803b19f400886a90df2007407593cf0e861c1438384b118010076354867d1e8e0a2400e828a80bf163c9a5401583f2005202bc05702dd016e214802c802b005468340598b36036c32140518b3a088200cc01900a2376c340924700b232a46db8dd91b963d1c6e880971bad01660068c5d17ca331492c934880a3003462e800725650066006800b15c1005e61d8b1d01222e3a00ac0070032005c00a839d001a24da00cc015072e005e00b800713220e4c00a401792c606ec00b8015000e0e4c4b64015802a00344b14015803200541c789d080970034005401b8016227200cc0071321005e006893e802b006452f82210b3e16640dd80150b7e016c03f805105860ca48219268802b006452f81bb0036258c02f80150442164c2cf8563009647b400b8058809701ec03c88e31152012c48f405fa53a0b0a00bc017114a4214464401780f601e408b8899002e23f4419869105ed016603d807911ea22f44ec804b82820bda00dc01914be08842cf85990376006a00ac221037616642cf80150037002c46140158442158c2cf85930376006c1578599002a22942df805b009601460e29386809701f4161877f058d006e1e5801b0f6620b4025811b0a1e13e400588c680972a642b5894c803701ec03c82f7240a075a00cca3714be06ec110856300f6006402580510016230c2c788c709fa1724202883d0e0614e400d405192c601fc03d85b910861afc41e882d1c060b0445a404b8032002c4644019945208842ce92470032210c35f804b05820142025c019107a1c0c4a6804b128d014600c883d0e0626744cf804b8b9201d400dcf471489006603d807f0b7216d44f840158376002e005925900ed002e00583910112005400583910732006c7a38a7f0e62012c00c8c6e8097002c1c8804a803331ac04b8c52802b) (ReplayFast.packedGroup 5 0x17c087801b048a007430f84211e22006200ec75f0d5e4d040f3401b9ee21b9c3af86af0806079c0298cd0802700543698009016e004a00ac06b24b2022a004c0770d42002400a801b004600a200dc01d00e9005603b86a100120cac03a400980ee1a8400d8095003e1d543ab80090029007e00d8030802f3af44b0801680371a7403b4017887619ac23840158656022c03b869d01b20a3410a401181a60202000c3db002238a434b802509de030c00b803f0b2201b40c0875f003210c421480010c4200b403b848d00ca471c265847f01590006008803f030201b414883db00221a5c714802509de030c00b803f03020064214801b247e000411f8e6720da007c882800d00ba3d4c0b6852d238e01dc07980bf0e9e120423f809d0142027c052802b16f20c1c04680150bdd007e0af81bd05da44840e680aa8037004401f8181003e10a4176815f002200fc0c085911c520122000c011007e01b40c0842908621d741ed923f0b22005c7148697004a030c277800709fe432400d90c7003e115c85c8043215200b401e907d047e2124000836d00fe01e2016c011007e01b43af8591002e1884032826680373e34863846f2191005e1ed8011002e01b401a401787b6004400b861b0059005e00c85c30ebe199c1ed80111c521a5c01280c309de016c006802f003601140198017030216c403b848d08fe0d8c8338091009d00ce008869707b6022200bc0450cce00bc00d83db002200343af80250d2e38a400b8c73006640c404a4033818613bc048800106b2413200bc42107b6004400680190e9e38a434b802501861a8c00b8c650e3e0f240498b79060a127200bc3db0022003400c874f0b8638a434b8025018613bc00b8057093a1c7c1e48038802f1d3c02e8017006501161ed85c300f9006e2e183db00fa004434b85c307b600343af805b004a38a40228a0d0302158c0678f7100ee123406680550172006c03380a280ab004400c83db1c521a5c01280c309de035486040458022170c34b80070862215c5378ba9080100ce0538758805f00341ed8070804b19fc00883db004a00b60c08034804b0f6c01285910069009621880111c520f6c01a80250e6a176c0088e290d5244c44d3802d0eba13fc003855b0aae026c01e4025802238a435489a70d2e21dc012814d0da218f2016d33103da0e9c2ed8f8680230f6c01a83db005a00bc02a923f0712049c0228429002208dc11f82ed084a450404780c1015a02ac05484f3003201dc04884df08fe419a008c02d008a10a41ed812702720e24017800705da0044990402f806600bc01f859106824ba2017c02f019200fa017c3db0066))) (q (ReplayFast.packedGroup 4 0x2e00580171532138c00a401780c6018200ac0630081003e031833680030004007801f00a20052007c0011e8e00040068003001e00841c78c73003e31ac33592470d02314c2b3843b002e46ec210842305ba344461e402180023d1c00086810046159c2968021000e335421d80170cd646ec210842305ba34446504023800e32e49a280008043001c0018cde801f000400180130d02003a009c0631acd003e0008063003e004400785971a8e167469d84f9001a0fd42b180071aba3254619843b002e19ac19d91bb0842108c16e8d111b0a3d54009401f8002018c006804b0d0200ec561401d89c64e7200dc74300010066006806300f6319200ac063001a001c9bd40138e561adc301843b08f50016002800080233d1c000400f84420002001c00300010026340800180d600240078009000201a404380090002006401b800724b20214045808309c6035c02381a7035e033c204807c801f00040689259001e002401080d0801f001c02c400980d600240dd80568013021c009871f00120eec3a8801509261ae42418631067a0d3c369800f0102004403e807506b608bc01380b101121dc406c4013810e004c007c0090ba218d40358015001e01da009c06b05e60204042871f069e031c00986750c12002402580cf01761244344806b0af2) (q (ReplayFast.packedGroup 2 0x3400480130001002600b823f0012000c002800e8017005c11f8009000600140058015001f0134007400b800a005c001800d0f2a03ac00540178012005c31087070035005e00280030d5e005a007c00f0131005e00c84ef003a000200ac00d0017002c000400f81da003a009c01909c631cc66f838f0025) (ReplayFast.packedGroup 1 0x70022002c00480730006001400684f5000100360028003001a004a004c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39947 : (runProg 6 (evenMask 217) (s39947,get4 s39947 0) p39947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s39947 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z6881,(R u1 Z4 1)⟩,⟨Z774,Z4582,Z774,Z774⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5311 u63 63) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2507,Z5906,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,Z7050,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4782,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1885,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1885,Z1885⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6184,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u65 Z422 65),Z4104,Z7283,(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z4930,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R Z5549 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6484,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,Z4350,Z7728,Z557⟩,⟨Z1387,Z5195,Z1387,Z1387⟩,⟨(R u36 Z2257 36),(R Z5747 u117 117),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3353,Z6736,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,Z6900,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4636 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5341,Z1712,Z1712⟩,⟨(R (R u114 Z2608 114) u122 122),Z5984,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z292,Z3966,(R Z7075 u80 80),Z292⟩,⟨Z1047,Z4808,Z1047,Z1047⟩,⟨(R Z1948 u46 46),(R (R Z5463 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2781 62),Z6264,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z462,(R Z4224 u109 109),Z7390,Z462⟩,⟨Z1217,(R Z4952 u93 93),Z1217,Z1217⟩,⟨Z2180,(R Z5600 u109 109),Z2180,Z2180⟩,⟨Z3018,Z6585,Z3018,Z3018⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4390 u93 93) u109 109),Z7794,(R Z596 u92 92)⟩,⟨(R u28 Z1413 28),Z5220,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2289 u100 100),(R (R Z5773 u63 63) u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3425,Z6758,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z6937 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z4704,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5375,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2643,(R Z6044 u80 80),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z318 71),Z4010,Z7158,(R u71 Z318 71)⟩,⟨Z1100,Z4836,Z1100,Z1100⟩,⟨Z1975,(R Z5485 u109 109),Z1975,Z1975⟩,⟨(R Z2850 u63 63),(R Z6332 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z486,Z4264,Z7513,Z486⟩,⟨(R u57 Z1253 57),Z4980,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,(R Z5621 u117 117),Z2220,Z2220⟩,⟨Z3105,Z6644,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4444,Z7830,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u62 Z1513 62),Z5245,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2391 126),(R (R Z5810 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z6806,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,Z6990,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4732 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1831 36),Z5400,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2663,(R Z6112 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4048 u63 63) u127 127),Z7220,(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5508 u63 63) u127 127),Z2044,Z2044⟩,⟨(R Z2900 u64 64),Z6416,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z529,(R (R Z4310 u63 63) u127 127),Z7639,Z529⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5027,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2241,(R Z5648 u117 117),Z2241,Z2241⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6704,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4538 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1584,(R (R Z5284 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2454,Z5850,Z2454,Z2454⟩,⟨Z3547,Z6856,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z6887,(R u1 Z13 1)⟩,⟨Z782,Z4594,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5317,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5942,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z247,Z3863,Z7056,Z247⟩,⟨(R (R u84 Z1021 84) u92 92),Z4786,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1895,(R Z5435 u109 109),Z1895,Z1895⟩,⟨Z2729,Z6208,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z430 65),Z4116,(R Z7295 u80 80),(R u65 Z430 65)⟩,⟨Z1197,Z4935,Z1197,Z1197⟩,⟨(R Z2131 u109 109),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2956 121),Z6504,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4361,Z7777,(R u28 Z563 28)⟩,⟨(R Z1391 u92 92),Z5203,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2261,(R (R Z5751 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3373,Z6741,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,Z6913,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1746 114),Z5345,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2613,Z6004,Z2613,Z2613⟩⟩,⟨⟨Z296,Z3983,Z7102,Z296⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4812 u63 63) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1954,(R Z5469 u117 117),Z1954,Z1954⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6280,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z472,Z4243,(R Z7440 u80 80),Z472⟩,⟨Z1222,Z4957,Z1222,Z1222⟩,⟨(R Z2187 u122 122),Z5605,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3032 57),Z6597,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z602,(R (R Z4408 u93 93) u117 117),Z7801,Z602⟩,⟨Z1455,(R Z5226 u93 93),Z1455,Z1455⟩,⟨(R Z2293 u100 100),(R Z5784 u117 117),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3437,(R Z6764 u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z6942 u80 80),(R u65 Z63 65)⟩,⟨(R u114 Z908 114),(R Z4709 u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1819 36),(R (R Z5381 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2647,Z6060,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z328 71),(R Z4019 u109 109),Z7165,(R u71 Z328 71)⟩,⟨Z1108,Z4856,Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z5490 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6348 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z490,Z4276,Z7569,Z490⟩,⟨(R u121 Z1276 121),Z4986,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,(R Z5625 u109 109),Z2224,Z2224⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6660,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z653,Z4460,Z7837,Z653⟩,⟨(R u62 Z1519 62),Z5263,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2402,(R (R Z5816 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3500,Z6817,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,Z7025,(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z4740,Z961,Z961⟩,⟨(R u36 Z1835 36),Z5410,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2671,Z6128,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z366 71),Z4060,Z7232,(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z4895,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z5514 u93 93),Z2071,Z2071⟩,⟨Z2911,Z6432,Z2911,Z2911⟩⟩,⟨⟨(R Z544 u79 79),(R Z4316 u93 93),Z7658,(R Z544 u79 79)⟩,⟨(R u28 Z1346 28),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,(R (R Z5652 u63 63) u127 127),Z2245,Z2245⟩,⟨Z3321,Z6714,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4548,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5294 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2472,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2472,Z2472⟩,⟨Z3563,Z6861,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z6892,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4610,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z5960,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3874,Z7063,Z267⟩,⟨Z1025,Z4792,Z1025,Z1025⟩,⟨(R (R Z1922 u109 109) u117 117),Z5440,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2738,Z6224,Z2738,Z2738⟩⟩,⟨⟨Z450,Z4194,(R Z7301 u80 80),Z450⟩,⟨(R Z1204 u20 20),Z4939,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2160,(R (R Z5577 u93 93) u117 117),Z2160,Z2160⟩,⟨(R u121 Z2960 121),Z6520,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z568,(R (R Z4367 u63 63) u127 127),Z7781,Z568⟩,⟨(R u28 Z1397 28),(R (R Z5207 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,Z5758,Z2272,Z2272⟩,⟨Z3385,Z6745,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z6923,(R u65 Z33 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4666,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u114 Z1758 114),Z5350,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2625,Z6020,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3990,Z7145,(R u7 Z304 7)⟩,⟨Z1077,Z4827,Z1077,Z1077⟩,⟨Z1961,Z5474,Z1961,Z1961⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6296 u80 80),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z478,(R (R Z4251 u63 63) u127 127),(R Z7458 u80 80),Z478⟩,⟨(R u84 Z1226 84),(R (R Z4965 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z5610,Z2198,Z2198⟩,⟨(R u121 Z3047 121),Z6612,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z615,(R (R (R Z4418 u63 63) u93 93) u127 127),Z7813,Z615⟩,⟨Z1469,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1469,Z1469⟩,⟨Z2310,(R (R Z5788 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3451,Z6772,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z6957,(R u65 Z67 65)⟩,⟨Z932,(R (R (R Z4719 u63 63) u117 117) u127 127),Z932,Z932⟩,⟨(R u36 Z1823 36),Z5388,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2655,Z6080,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z336 7),Z4024,(R Z7189 u80 80),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z4866,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5499 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6368,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z503,(R Z4284 u109 109),Z7603,Z503⟩,⟨(R u28 Z1290 28),(R (R Z4990 u63 63) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2232,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2232,Z2232⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6680,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z664,(R (R Z4467 u63 63) u127 127),Z7846,Z664⟩,⟨Z1555,(R (R Z5267 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2425 u63 63),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,Z6848,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3829,Z7032,(R u84 Z181 84)⟩,⟨(R u84 Z1000 84),Z4749,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1839 36),Z5415,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u114 Z2693 114),Z6148,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z387,Z4069,Z7264,Z387⟩,⟨(R u71 Z1161 71),Z4901,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5532 u93 93),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z2925 u128 128),Z6448,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z548,Z4326,Z7679,Z548⟩,⟨Z1358,(R (R Z5050 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2249,Z5722,Z2249,Z2249⟩,⟨Z3325,Z6726,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),Z4555,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1611 28),(R Z5303 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5869 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3581,Z6866,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z6896,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R (R Z4619 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R (R Z5326 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2598 114),(R Z5971 u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z271,Z3878,(R Z7069 u80 80),Z271⟩,⟨Z1038,(R (R Z4798 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1928,Z5457,Z1928,Z1928⟩,⟨Z2744,Z6244,Z2744,Z2744⟩⟩,⟨⟨Z458,Z4204,Z7369,Z458⟩,⟨(R u84 Z1209 84),Z4947,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2171,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2171,Z2171⟩,⟨(R (R u121 Z2964 121) u122 122),Z6572,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z587,(R Z4380 u93 93),Z7789,Z587⟩,⟨(R u28 Z1404 28),Z5212,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2280,Z5769,Z2280,Z2280⟩,⟨Z3413,Z6751,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z6928,(R u1 Z37 1)⟩,⟨(R u114 Z899 114),(R (R Z4672 u63 63) u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1771 36),Z5370,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2632,Z6036,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3998,Z7153,(R u7 Z314 7)⟩,⟨Z1082,Z4831,Z1082,Z1082⟩,⟨Z1971,(R (R Z5480 u63 63) u127 127),Z1971,Z1971⟩,⟨Z2828,(R Z6316 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z482,Z4256,(R Z7484 u80 80),Z482⟩,⟨Z1235,(R (R Z4971 u93 93) u109 109),Z1235,Z1235⟩,⟨Z2210,Z5615,Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z6628,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z623,Z4436,Z7824,Z623⟩,⟨(R u62 Z1504 62),Z5240,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2320 u46 46),Z5799,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3469,(R Z6786 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,Z6978,(R u65 Z71 65)⟩,⟨Z943,(R (R Z4726 u63 63) u127 127),Z943,Z943⟩,⟨(R u36 Z1827 36),(R Z5394 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2659,Z6096,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z340 7),Z4038,(R Z7197 u80 80),(R u7 Z340 7)⟩,⟨Z1129,Z4874,Z1129,Z1129⟩,⟨Z2030,(R Z5504 u117 117),Z2030,Z2030⟩,⟨Z2885,Z6396,Z2885,Z2885⟩⟩,⟨⟨Z518,Z4302,Z7622,Z518⟩,⟨(R u28 Z1302 28),(R (R Z5011 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2237,(R (R Z5637 u63 63) u127 127),Z2237,Z2237⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6688,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4519,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1576 u63 63),Z5275,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3522,Z6852,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,Z7046,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z4774,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1873,(R Z5420 u93 93),Z1873,Z1873⟩,⟨(R u84 Z2699 84),Z6168,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u1 Z404 1),Z4082,Z7273,(R u1 Z404 1)⟩,⟨(R u71 Z1169 71),Z4922,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2930 u128 128),Z6468,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z553,Z4334,Z7702,Z553⟩,⟨Z1381,(R (R Z5055 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u36 Z2253 36),Z5736,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3337,Z6732,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z723 7),Z4564,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1623 28),(R Z5307 u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5878,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3589,Z6874,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z6884,(R u1 Z5 1)⟩,⟨Z777,Z4584,Z777,Z777⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5312 u63 63) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z5918,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,Z7051,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z4783 u63 63) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1888,Z5432,Z1888,Z1888⟩,⟨(R u84 Z2710 84),Z6188,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4108 u117 117),Z7284,(R u65 Z424 65)⟩,⟨Z1177,Z4932,Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z6488,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4352,Z7729,(R u28 Z558 28)⟩,⟨(R Z1388 u92 92),Z5197,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2258,(R Z5748 u117 117),Z2258,Z2258⟩,⟨Z3355,Z6737,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,Z6909,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4640 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1723 36),Z5342,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R u114 Z2610 114) u122 122),Z5988,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z293,Z3974,(R Z7076 u80 80),Z293⟩,⟨Z1049,(R Z4809 u117 117),Z1049,Z1049⟩,⟨(R Z1949 u46 46),Z5464,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2786 62),Z6268,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z467,Z4228,Z7392,Z467⟩,⟨(R u84 Z1219 84),Z4953,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2183 u122 122),Z5601,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3020 57),Z6588,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4392 u93 93) u109 109),Z7796,(R (R Z597 u80 80) u92 92)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5221 u63 63) u127 127),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2290 u100 100),Z5780,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3427,Z6759,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R Z6939 u80 80),(R u1 Z42 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z4706 u63 63) u127 127),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5377,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2644,Z6048,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z319 71),Z4011,Z7159,(R u71 Z319 71)⟩,⟨Z1101,(R (R Z4837 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1976,(R Z5486 u109 109),Z1976,Z1976⟩,⟨(R Z2851 u63 63),(R Z6336 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z487,Z4272,Z7518,Z487⟩,⟨(R u121 Z1265 121),Z4981,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2221,Z5622,Z2221,Z2221⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6648,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4452,Z7832,(R (R Z650 u93 93) u109 109)⟩,⟨(R u62 Z1515 62),(R (R Z5246 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2393 126),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3488,Z6809,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3822,Z7004,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z4734,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1832 36),Z5401,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2664,Z6116,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z361 71),Z4055,Z7223,(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z4886,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2047 36),(R Z5510 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2902 u64 64),Z6420,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z535,(R (R Z4311 u63 63) u127 127),Z7641,Z535⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5031 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2242,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2242,Z2242⟩,⟨Z3318,Z6708,Z3318,Z3318⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4540 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5287 u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2459,(R (R Z5851 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3548,Z6857,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z6888,(R u1 Z14 1)⟩,⟨Z783,Z4596,Z783,Z783⟩,⟨(R u1 Z1672 1),Z5318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5956,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z259,Z3866,Z7059,Z259⟩,⟨(R (R u84 Z1022 84) u92 92),Z4788,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1897,Z5436,Z1897,Z1897⟩,⟨Z2731,Z6212,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4118 u63 63) u127 127),(R Z7296 u80 80),(R u65 Z431 65)⟩,⟨Z1198,(R (R Z4936 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2136,(R (R Z5563 u93 93) u109 109),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6508,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z564,Z4362,Z7778,Z564⟩,⟨(R Z1392 u92 92),(R Z5204 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2262 36),(R (R Z5752 u63 63) u127 127),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3375,Z6742,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R Z6917 u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u114 Z1755 114),Z5347,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2619,Z6008,Z2619,Z2619⟩⟩,⟨⟨Z297,Z3984,Z7111,Z297⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4813 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1955,Z5470,Z1955,Z1955⟩,⟨(R u126 Z2812 126),Z6284,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z473,Z4244,(R Z7441 u80 80),Z473⟩,⟨Z1223,Z4961,Z1223,Z1223⟩,⟨(R Z2188 u122 122),Z5606,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3033 57),Z6600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z603,(R Z4410 u93 93),Z7804,Z603⟩,⟨Z1459,(R (R Z5227 u93 93) u109 109),Z1459,Z1459⟩,⟨(R Z2294 u100 100),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3443,Z6765,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z6950,(R u65 Z64 65)⟩,⟨(R u114 Z909 114),(R Z4711 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1820 36),Z5383,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2649,Z6068,Z2649,Z2649⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4020 u109 109),Z7168,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1114,Z4857,Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z5491,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6352,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z491,Z4278,Z7572,Z491⟩,⟨(R u121 Z1277 121),(R Z4987 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,(R (R Z5628 u109 109) u117 117),Z2225,Z2225⟩,⟨Z3124,Z6664,Z3124,Z3124⟩⟩,⟨⟨Z654,Z4462,Z7838,Z654⟩,⟨(R u62 Z1520 62),(R Z5264 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2406,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2406,Z2406⟩,⟨Z3501,Z6820,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7027,Z141⟩,⟨Z969,Z4742,Z969,Z969⟩,⟨(R u36 Z1836 36),(R (R Z5411 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2672 36),Z6136,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4062,Z7258,(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z4896,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,(R (R Z5517 u93 93) u117 117),Z2072,Z2072⟩,⟨Z2914,Z6436,Z2914,Z2914⟩⟩,⟨⟨(R Z545 u79 79),Z4318,Z7659,(R Z545 u79 79)⟩,⟨(R u28 Z1347 28),Z5040,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z5714,Z2246,Z2246⟩,⟨Z3322,Z6722,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4551 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5295,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5866,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,Z6863,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,Z6893,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5323 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2589 114),Z5963,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z268,Z3875,Z7064,Z268⟩,⟨Z1027,Z4794,Z1027,Z1027⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5441,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2740,Z6232,Z2740,Z2740⟩⟩,⟨⟨Z452,Z4196,(R Z7302 u80 80),Z452⟩,⟨(R Z1205 u20 20),Z4941,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2161 u46 46),(R Z5578 u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2961 121),Z6524,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z574,(R (R Z4368 u63 63) u127 127),Z7785,Z574⟩,⟨(R u28 Z1398 28),(R Z5208 u93 93),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2274,Z5759,Z2274,Z2274⟩,⟨Z3386,Z6746,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z6925,(R u65 Z34 65)⟩,⟨(R (R Z890 u20 20) u50 50),Z4668,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1760 u100 100),(R (R Z5351 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2626,Z6024,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z306 7),Z3992,Z7146,(R u7 Z306 7)⟩,⟨Z1078,Z4828,Z1078,Z1078⟩,⟨Z1962,Z5476,Z1962,Z1962⟩,⟨(R u126 Z2818 126),(R Z6300 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z479,(R (R Z4252 u63 63) u127 127),(R Z7460 u80 80),Z479⟩,⟨(R u84 Z1227 84),(R Z4966 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2200,Z5612,Z2200,Z2200⟩,⟨(R u121 Z3048 121),Z6616,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z618,(R (R (R Z4420 u63 63) u93 93) u127 127),Z7821,Z618⟩,⟨Z1470,Z5236,Z1470,Z1470⟩,⟨Z2313,(R Z5793 u109 109),Z2313,Z2313⟩,⟨Z3454,Z6776,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z6973,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1824 36),(R (R Z5389 u63 63) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2656,Z6081,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z337 7),Z4030,(R Z7193 u80 80),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R (R Z4867 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z5500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2878,Z6376,Z2878,Z2878⟩⟩,⟨⟨Z514,Z4288,Z7604,Z514⟩,⟨(R u28 Z1291 28),Z5007,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2233,(R Z5634 u117 117),Z2233,Z2233⟩,⟨(R u62 Z3183 62),Z6681,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z666,(R (R Z4468 u63 63) u127 127),Z7847,Z666⟩,⟨Z1556,Z5268,Z1556,Z1556⟩,⟨(R Z2426 u63 63),(R (R Z5832 u109 109) u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3517,Z6849,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3830,Z7037,(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),(R (R Z4750 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1841 36),(R (R Z5416 u63 63) u127 127),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u114 Z2694 114),Z6151,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u1 Z389 1),Z4072,Z7265,(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R (R Z4902 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5533 u93 93),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R Z2926 u128 128),Z6452,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u28 Z549 28),Z4328,Z7682,(R u28 Z549 28)⟩,⟨Z1359,(R Z5052 u117 117),Z1359,Z1359⟩,⟨(R u36 Z2250 36),(R Z5725 u109 109),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3326,Z6727,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4556,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1612 28),Z5304,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2482,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2482,Z2482⟩,⟨Z3583,Z6867,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z6897,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4624 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5327 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),(R Z5972 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z288,Z3879,(R Z7070 u80 80),Z288⟩,⟨Z1041,Z4800,Z1041,Z1041⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨Z2772,Z6248,Z2772,Z2772⟩⟩,⟨⟨Z459,Z4214,Z7380,Z459⟩,⟨Z1212,Z4949,Z1212,Z1212⟩,⟨Z2173,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2173,Z2173⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6576,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4382 u93 93),Z7790,(R (R Z593 u80 80) u92 92)⟩,⟨(R u28 Z1406 28),Z5213,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2281,(R Z5770 u117 117),Z2281,Z2281⟩,⟨Z3415,Z6755,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z6933 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),(R Z4693 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1773 36),Z5371,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2634,Z6040,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z315 7),Z4000,Z7154,(R u7 Z315 7)⟩,⟨Z1088,Z4833,Z1088,Z1088⟩,⟨Z1972,(R Z5481 u109 109),Z1972,Z1972⟩,⟨Z2837,(R Z6320 u80 80),Z2837,Z2837⟩⟩,⟨⟨Z483,(R Z4260 u93 93),Z7503,Z483⟩,⟨(R u57 Z1239 57),(R (R Z4975 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R (R Z5616 u63 63) u127 127),Z2212,Z2212⟩,⟨Z3071,Z6632,Z3071,Z3071⟩⟩,⟨⟨Z625,(R Z4440 u109 109),Z7825,Z625⟩,⟨(R u62 Z1507 62),Z5242,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2386 126),Z5800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z6788 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,Z6980,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z4728 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u36 Z1828 36),(R Z5395 u109 109),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2660,Z6100,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z341 7),Z4042,(R Z7198 u80 80),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z4875 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,(R (R (R Z5505 u63 63) u117 117) u127 127),Z2038,Z2038⟩,⟨Z2888,Z6400,Z2888,Z2888⟩⟩,⟨⟨Z519,Z4304,Z7624,Z519⟩,⟨Z1313,Z5019,Z1313,Z1313⟩,⟨Z2238,Z5645,Z2238,Z2238⟩,⟨(R u126 Z3197 126),Z6695,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,(R Z4524 u109 109),Z683,Z683⟩,⟨(R Z1577 u63 63),(R (R Z5276 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3531,Z6853,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,Z7047,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1009 84),Z4775,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1874,(R (R Z5423 u93 93) u109 109),Z1874,Z1874⟩,⟨(R u84 Z2701 84),Z6172,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z415 65),Z4086,Z7274,(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z4923 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5540 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2938 57),Z6472,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4340 u109 109),Z7723,(R u28 Z554 28)⟩,⟨Z1384,(R (R Z5056 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2254,(R Z5743 u117 117),Z2254,Z2254⟩,⟨Z3341,(R Z6733 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z4576 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5308 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5886,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3591,Z6875,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,Z6885,(R u1 Z6 1)⟩,⟨Z779,(R (R Z4586 u63 63) u127 127),Z779,Z779⟩,⟨Z1659,Z5314,Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z5926,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R Z7053 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1019 84),Z4784,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1893,Z5433,Z1893,Z1893⟩,⟨Z2722,Z6192,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z427 65),Z4110,Z7285,(R u65 Z427 65)⟩,⟨Z1182,(R Z4933 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),Z6492,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4356 u117 117),Z7769,(R u28 Z560 28)⟩,⟨(R Z1389 u92 92),Z5199,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2259 36),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3357,Z6739,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z6911,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4644 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,Z5343,Z1743,Z1743⟩,⟨(R (R u114 Z2611 114) u122 122),Z5996,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z294,Z3975,(R Z7077 u80 80),Z294⟩,⟨(R Z1070 u93 93),Z4810,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1950 u46 46),Z5466,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2787 62),Z6272,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z469,Z4236,Z7393,Z469⟩,⟨(R u84 Z1220 84),Z4955,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2185 u122 122),Z5603,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3021 57),Z6592,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4396 u93 93),Z7798,(R (R Z598 u80 80) u92 92)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5222 u93 93),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2291,Z5781,Z2291,Z2291⟩,⟨Z3428,Z6760,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R Z6940 u80 80),(R u1 Z43 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z4707 u63 63) u127 127),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5379,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2645,Z6052,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),Z4014,Z7161,(R u71 Z321 71)⟩,⟨Z1103,Z4850,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2858,(R Z6340 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z488,Z4274,Z7520,Z488⟩,⟨(R u121 Z1270 121),(R Z4983 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z5623,Z2222,Z2222⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6652,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4453 u117 117),Z7833,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u62 Z1516 62),Z5258,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2394 126),Z5814,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,Z6811,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z7012,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z4735,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1833 36),(R (R Z5402 u63 63) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2665,Z6120,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),Z4056,Z7225,(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z4887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,(R Z5511 u93 93),Z2054,Z2054⟩,⟨(R Z2904 u64 64),Z6424,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4312 u63 63) u127 127),Z7654,(R Z540 u79 79)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5032 u109 109) u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2243,Z5650,Z2243,Z2243⟩,⟨Z3319,Z6712,Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),Z4542,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5288 u109 109) u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2461,(R (R Z5852 u63 63) u127 127),Z2461,Z2461⟩,⟨Z3550,Z6858,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z6889,(R u1 Z15 1)⟩,⟨Z784,Z4603,Z784,Z784⟩,⟨(R u65 Z1689 65),(R Z5319 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5957,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z261,Z3868,Z7061,Z261⟩,⟨Z1023,Z4789,Z1023,Z1023⟩,⟨(R (R Z1919 u103 103) u109 109),Z5438,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2732,Z6216,Z2732,Z2732⟩⟩,⟨⟨Z436,(R (R Z4120 u63 63) u127 127),(R Z7298 u80 80),Z436⟩,⟨Z1202,Z4937,Z1202,Z1202⟩,⟨(R Z2157 u46 46),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2958 121),Z6512,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4364,Z7779,(R u28 Z565 28)⟩,⟨Z1393,Z5205,Z1393,Z1393⟩,⟨Z2269,(R Z5753 u109 109),Z2269,Z2269⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z6919,(R u65 Z31 65)⟩,⟨Z859,(R Z4660 u117 117),Z859,Z859⟩,⟨Z1756,(R Z5348 u117 117),Z1756,Z1756⟩,⟨Z2620,Z6012,Z2620,Z2620⟩⟩,⟨⟨Z298,Z3986,Z7112,Z298⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4824 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1957,Z5471,Z1957,Z1957⟩,⟨(R u126 Z2813 126),Z6288,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z476,Z4248,(R Z7456 u80 80),Z476⟩,⟨Z1224,Z4963,Z1224,Z1224⟩,⟨Z2189,(R (R Z5607 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3034 57),Z6604,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z606,(R Z4412 u93 93),Z7808,Z606⟩,⟨Z1461,(R (R Z5231 u93 93) u117 117),Z1461,Z1461⟩,⟨Z2306,Z5786,Z2306,Z2306⟩,⟨Z3445,Z6767,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z6954,(R u65 Z65 65)⟩,⟨(R u114 Z910 114),(R Z4712 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1821 36),Z5385,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2651,Z6075,Z2651,Z2651⟩⟩,⟨⟨Z334,Z4021,Z7170,Z334⟩,⟨Z1118,(R (R Z4858 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z5492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6356,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z492,Z4279,Z7598,Z492⟩,⟨(R Z1282 u93 93),Z4988,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2226,(R Z5629 u109 109),Z2226,Z2226⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6668,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z657,Z4464,Z7844,Z657⟩,⟨Z1553,Z5265,Z1553,Z1553⟩,⟨Z2414,(R (R Z5828 u109 109) u117 117),Z2414,Z2414⟩,⟨Z3503,Z6822,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,Z7029,(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z4743 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1837 36),(R Z5413 u117 117),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2674 36),Z6143,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z370 71),Z4064,Z7261,(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R (R Z4897 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z5519 u93 93),Z2076,Z2076⟩,⟨Z2920,Z6440,Z2920,Z2920⟩⟩,⟨⟨Z546,Z4319,Z7671,Z546⟩,⟨(R u28 Z1349 28),(R Z5047 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2247 36),Z5715,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3323,Z6723,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4552 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5867 u63 63) u127 127),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z6864,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,Z6894,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4616,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2590 114),Z5964,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z269,Z3876,Z7065,Z269⟩,⟨Z1032,Z4796,Z1032,Z1032⟩,⟨Z1924,(R (R Z5442 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2741,(R Z6236 u80 80),Z2741,Z2741⟩⟩,⟨⟨Z453,(R Z4200 u93 93),(R Z7303 u80 80),Z453⟩,⟨(R Z1207 u20 20),Z4942,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2162 u46 46),(R (R (R Z5580 u63 63) u93 93) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2962 121),Z6528,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z576,(R Z4369 u93 93),Z7787,Z576⟩,⟨(R u28 Z1400 28),Z5209,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2275,(R (R Z5760 u63 63) u127 127),Z2275,Z2275⟩,⟨Z3388,Z6748,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z6926,Z35⟩,⟨(R u84 Z891 84),(R (R Z4670 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨Z2630,Z6028,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z309 7),(R Z3995 u93 93),Z7147,(R u7 Z309 7)⟩,⟨Z1079,Z4829,Z1079,Z1079⟩,⟨Z1963,Z5478,Z1963,Z1963⟩,⟨Z2825,(R Z6304 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z480,Z4254,(R Z7471 u80 80),Z480⟩,⟨Z1228,(R Z4968 u93 93),Z1228,Z1228⟩,⟨Z2206,(R Z5613 u117 117),Z2206,Z2206⟩,⟨(R u121 Z3058 121),Z6620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,Z4428,Z7822,Z620⟩,⟨Z1471,Z5237,Z1471,Z1471⟩,⟨(R Z2316 u46 46),(R Z5794 u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3456,(R Z6784 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,Z6975,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4722,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1825 36),(R Z5390 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2657,Z6084,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),Z4032,(R Z7194 u80 80),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z4869,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2882,Z6380,Z2882,Z2882⟩⟩,⟨⟨Z515,Z4296,Z7612,Z515⟩,⟨(R u28 Z1299 28),(R Z5008 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2235,Z5635,Z2235,Z2235⟩,⟨(R u62 Z3188 62),Z6683,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z675 u46 46),Z4514,Z7850,(R Z675 u46 46)⟩,⟨Z1564,Z5270,Z1564,Z1564⟩,⟨(R Z2427 u63 63),(R (R Z5833 u109 109) u117 117),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,Z6850,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3831,(R Z7038 u80 80),(R Z189 u100 100)⟩,⟨(R u84 Z1003 84),Z4768,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1844 36),(R (R Z5417 u63 63) u127 127),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6156,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u1 Z392 1),Z4079,Z7266,(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z4903 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5534 u93 93) u109 109),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R Z2928 u128 128),Z6460,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z551,Z4330,Z7683,Z551⟩,⟨Z1378,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1378,Z1378⟩,⟨(R u36 Z2251 36),(R Z5730 u109 109),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3333,Z6729,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R Z4560 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,Z5305,Z1614,Z1614⟩,⟨Z2485,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2485,Z2485⟩,⟨Z3585,Z6868,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z6898,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4632 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5338 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2605 114),Z5976,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z289,Z3881,(R Z7071 u80 80),Z289⟩,⟨Z1044,Z4803,Z1044,Z1044⟩,⟨Z1937,Z5461,Z1937,Z1937⟩,⟨(R u62 Z2774 62),Z6252,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z460,Z4218,Z7384,Z460⟩,⟨(R u84 Z1213 84),Z4950,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2175,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6580,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z594 u80 80),(R Z4383 u93 93),Z7791,(R Z594 u80 80)⟩,⟨(R u28 Z1407 28),(R Z5218 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2284,Z5771,Z2284,Z2284⟩,⟨Z3422,Z6756,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z6934 u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z4696 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1791,(R (R Z5372 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2640,(R Z6041 u80 80),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z316 7),Z4007,Z7155,(R u7 Z316 7)⟩,⟨Z1089,(R Z4834 u117 117),Z1089,Z1089⟩,⟨Z1973,(R Z5483 u109 109),Z1973,Z1973⟩,⟨Z2848,(R Z6324 u80 80),Z2848,Z2848⟩⟩,⟨⟨Z484,Z4262,Z7508,Z484⟩,⟨(R u57 Z1242 57),(R Z4977 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z5618,Z2213,Z2213⟩,⟨(R u28 Z3091 28),Z6636,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4441,Z7827,(R (R Z646 u79 79) u93 93)⟩,⟨(R u62 Z1509 62),(R Z5243 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2388 126),(R (R Z5801 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z6789 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,Z6983,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z4730 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1829 36),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2661,Z6104,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),Z4044,(R Z7199 u80 80),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z4880 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2041 36),Z5506,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2897,Z6404,Z2897,Z2897⟩⟩,⟨⟨Z522,Z4306,Z7627,Z522⟩,⟨Z1322,(R (R Z5020 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2239,(R (R Z5646 u63 63) u127 127),Z2239,Z2239⟩,⟨(R u126 Z3198 126),Z6696,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z687,Z4528,Z687,Z687⟩,⟨(R Z1578 u63 63),(R Z5277 u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z5846 u63 63) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3545,Z6854,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,Z7048,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1012 84),(R Z4776 u109 109),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1876,(R Z5426 u93 93),Z1876,Z1876⟩,⟨(R u114 Z2703 114),(R Z6176 u80 80),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4091 u109 109),Z7275,(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z4924,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6476,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z555,Z4342,Z7726,Z555⟩,⟨Z1385,Z5193,Z1385,Z1385⟩,⟨Z2255,Z5744,Z2255,Z2255⟩,⟨Z3351,Z6734,Z3351,Z3351⟩⟩,⟨⟨Z770,Z4578,Z770,Z770⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5890,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3596,Z6876,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z6886 u80 80),(R u1 Z12 1)⟩,⟨Z780,(R (R Z4588 u63 63) u127 127),Z780,Z780⟩,⟨(R u1 Z1663 1),Z5316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z5930,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,Z7055,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4785 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1894,Z5434,Z1894,Z1894⟩,⟨Z2723,Z6200,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z428 65),Z4112,(R Z7294 u80 80),(R u65 Z428 65)⟩,⟨Z1186,Z4934,Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R (R Z5559 u93 93) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),Z6500,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4358,Z7771,(R u28 Z562 28)⟩,⟨(R Z1390 u92 92),Z5201,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2260 36),Z5750,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3372,Z6740,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,Z6912,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u114 Z1744 114),(R Z5344 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6000,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z295,Z3976,(R Z7078 u80 80),Z295⟩,⟨(R Z1072 u117 117),Z4811,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,Z5468,Z1951,Z1951⟩,⟨(R u62 Z2792 62),Z6276,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z470,(R Z4240 u117 117),(R Z7428 u80 80),Z470⟩,⟨(R u84 Z1221 84),Z4956,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2186 u122 122),(R Z5604 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3022 57),Z6596,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R (R Z4406 u93 93) u117 117),Z7799,Z599⟩,⟨Z1450,(R Z5225 u93 93),Z1450,Z1450⟩,⟨(R Z2292 u100 100),(R (R Z5782 u63 63) u127 127),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3430,Z6762,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3754,(R Z6941 u80 80),(R u65 Z62 65)⟩,⟨Z907,(R (R Z4708 u63 63) u127 127),Z907,Z907⟩,⟨(R Z1817 u103 103),Z5380,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2646,Z6056,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),Z4015,Z7163,(R u71 Z325 71)⟩,⟨Z1105,Z4852,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5489,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6344 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z489,Z4275,Z7534,Z489⟩,⟨(R u121 Z1271 121),Z4984,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R (R Z5624 u63 63) u127 127),Z2223,Z2223⟩,⟨(R (R Z3121 u92 92) u122 122),Z6656,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z652,(R Z4456 u117 117),Z7835,Z652⟩,⟨(R u62 Z1518 62),Z5261,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2401,(R (R Z5815 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3498,Z6812,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7022,(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4738,Z958,Z958⟩,⟨(R u36 Z1834 36),Z5409,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2666,Z6124,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4058,Z7229,(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R (R Z4888 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R (R Z5513 u93 93) u109 109),Z2070,Z2070⟩,⟨Z2910,Z6428,Z2910,Z2910⟩⟩,⟨⟨(R Z541 u79 79),(R Z4313 u93 93),Z7655,(R Z541 u79 79)⟩,⟨Z1341,(R Z5034 u109 109),Z1341,Z1341⟩,⟨(R u36 Z2244 36),(R (R Z5651 u63 63) u127 127),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3320,Z6713,Z3320,Z3320⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4544,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z5291 u63 63) u109 109) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2463,(R Z5863 u117 117),Z2463,Z2463⟩,⟨Z3551,Z6859,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,Z6890,(R u1 Z16 1)⟩,⟨Z811,Z4604,Z811,Z811⟩,⟨(R u65 Z1692 65),Z5320,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z5959,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z265,Z3873,Z7062,Z265⟩,⟨Z1024,Z4790,Z1024,Z1024⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5439 u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2735,Z6220,Z2735,Z2735⟩⟩,⟨⟨Z440,Z4192,(R Z7300 u80 80),Z440⟩,⟨(R Z1203 u20 20),(R Z4938 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2159 u46 46),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2959 121),Z6516,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4366 u63 63) u127 127),Z7780,(R u28 Z566 28)⟩,⟨(R u28 Z1395 28),Z5206,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2271,Z5754,Z2271,Z2271⟩,⟨Z3384,Z6744,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z6920,(R u65 Z32 65)⟩,⟨Z864,Z4664,Z864,Z864⟩,⟨(R u114 Z1757 114),Z5349,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2623,Z6016,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),Z3988,Z7141,(R u7 Z302 7)⟩,⟨Z1076,(R (R (R Z4825 u63 63) u93 93) u127 127),Z1076,Z1076⟩,⟨Z1960,(R (R Z5472 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6292,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z477,(R (R Z4250 u63 63) u127 127),(R Z7457 u80 80),Z477⟩,⟨(R u84 Z1225 84),Z4964,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,Z5608,Z2194,Z2194⟩,⟨(R u121 Z3046 121),Z6608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z609,(R Z4416 u93 93),Z7810,Z609⟩,⟨Z1464,(R Z5233 u93 93),Z1464,Z1464⟩,⟨Z2308,(R (R Z5787 u63 63) u127 127),Z2308,Z2308⟩,⟨Z3446,Z6770,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z6955,(R u65 Z66 65)⟩,⟨Z917,(R Z4716 u117 117),Z917,Z917⟩,⟨(R u36 Z1822 36),Z5387,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2652,Z6076,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z335 7),Z4023,Z7176,(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z4861,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6360,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z493,Z4280,Z7601,Z493⟩,⟨Z1288,Z4989,Z1288,Z1288⟩,⟨Z2230,(R Z5630 u109 109),Z2230,Z2230⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6672,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z663,(R (R Z4466 u63 63) u127 127),Z7845,Z663⟩,⟨Z1554,Z5266,Z1554,Z1554⟩,⟨Z2423,(R Z5829 u109 109),Z2423,Z2423⟩,⟨Z3505,Z6830,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3828,Z7030,(R u84 Z179 84)⟩,⟨(R u84 Z999 84),Z4748,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1838 36),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2683 36),Z6144,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4068 u93 93),Z7263,(R Z386 u80 80)⟩,⟨(R u71 Z1158 71),(R Z4899 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2923,Z6444,Z2923,Z2923⟩⟩,⟨⟨Z547,Z4320,Z7674,Z547⟩,⟨Z1352,Z5048,Z1352,Z1352⟩,⟨Z2248,(R (R Z5716 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3324,Z6725,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z4554,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1608,(R (R Z5297 u63 63) u127 127),Z1608,Z1608⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5868 u63 63) u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3570,Z6865,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z6895,(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R (R Z4618 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5325,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2596 114),Z5968,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z270,Z3877,Z7066,Z270⟩,⟨Z1034,Z4797,Z1034,Z1034⟩,⟨Z1925,(R Z5456 u109 109),Z1925,Z1925⟩,⟨Z2743,Z6240,Z2743,Z2743⟩⟩,⟨⟨Z456,Z4201,(R Z7304 u80 80),Z456⟩,⟨(R Z1208 u20 20),Z4945,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2166,(R (R Z5581 u93 93) u117 117),Z2166,Z2166⟩,⟨(R u121 Z2963 121),Z6532,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z581,(R Z4372 u93 93),Z7788,Z581⟩,⟨(R u28 Z1401 28),Z5211,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2278,(R Z5766 u109 109),Z2278,Z2278⟩,⟨Z3390,(R Z6749 u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z6927,(R u1 Z36 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z4671 u63 63) u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u36 Z1770 36),(R Z5369 u117 117),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2631,Z6032,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z310 7),(R Z3996 u93 93),Z7152,(R u7 Z310 7)⟩,⟨Z1080,(R Z4830 u109 109),Z1080,Z1080⟩,⟨Z1966,Z5479,Z1966,Z1966⟩,⟨Z2826,(R Z6308 u80 80),Z2826,Z2826⟩⟩,⟨⟨Z481,Z4255,(R Z7479 u80 80),Z481⟩,⟨Z1232,(R Z4969 u93 93),Z1232,Z1232⟩,⟨Z2207,Z5614,Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6624,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z621,Z4432,Z7823,Z621⟩,⟨Z1472,Z5238,Z1472,Z1472⟩,⟨(R Z2318 u46 46),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3458,(R Z6785 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,Z6976,(R u65 Z70 65)⟩,⟨(R Z942 u20 20),Z4724,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1826 36),(R (R Z5393 u109 109) u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2658,Z6092,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z339 7),(R Z4036 u117 117),(R Z7195 u80 80),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z4873,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5503 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2884,Z6392,Z2884,Z2884⟩⟩,⟨⟨Z517,(R Z4300 u117 117),Z7615,Z517⟩,⟨(R u28 Z1300 28),Z5010,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5636,Z2236,Z2236⟩,⟨(R u62 Z3192 62),Z6684,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z677 u46 46),Z4516,Z7851,(R Z677 u46 46)⟩,⟨Z1574,Z5274,Z1574,Z1574⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3521,Z6851,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3833,Z7041,Z194⟩,⟨(R u84 Z1006 84),Z4773,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1871,(R Z5418 u93 93),Z1871,Z1871⟩,⟨Z2697,Z6160,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z398 1),Z4080,Z7267,(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z4921,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5535 u93 93),Z2083,Z2083⟩,⟨(R Z2929 u128 128),Z6464,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u28 Z552 28),Z4332,Z7701,(R u28 Z552 28)⟩,⟨Z1379,Z5054,Z1379,Z1379⟩,⟨Z2252,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2252,Z2252⟩,⟨Z3335,Z6731,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z722 7),Z4562,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1617 28),(R (R Z5306 u63 63) u127 127),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2491,(R (R Z5872 u63 63) u127 127),Z2491,Z2491⟩,⟨Z3586,Z6869,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z6899,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4633 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R (R Z5339 u63 63) u93 93) u127 127),Z1706,Z1706⟩,⟨(R (R u114 Z2607 114) u122 122),Z5980,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨Z290,Z3914,(R Z7073 u80 80),Z290⟩,⟨Z1046,Z4806,Z1046,Z1046⟩,⟨(R Z1945 u46 46),Z5462,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2780 62),Z6260,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z461,Z4219,Z7389,Z461⟩,⟨(R u84 Z1215 84),(R (R Z4951 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2177,Z5598,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6584,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4387 u93 93),Z7793,(R (R Z595 u80 80) u92 92)⟩,⟨(R u28 Z1410 28),Z5219,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2287,Z5772,Z2287,Z2287⟩,⟨Z3424,Z6757,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R Z6935 u80 80),(R u1 Z40 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4700,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1805,Z5373,Z1805,Z1805⟩,⟨Z2642,(R Z6043 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z317 7),Z4008,Z7156,(R u7 Z317 7)⟩,⟨Z1090,Z4835,Z1090,Z1090⟩,⟨Z1974,(R (R Z5484 u109 109) u117 117),Z1974,Z1974⟩,⟨(R Z2849 u63 63),(R Z6328 u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z485,Z4263,Z7510,Z485⟩,⟨(R u57 Z1248 57),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z5620,Z2219,Z2219⟩,⟨(R Z3092 u64 64),Z6640,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4443,Z7828,(R (R Z647 u79 79) u109 109)⟩,⟨(R u62 Z1510 62),Z5244,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2390 126),Z5808,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R Z6791 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,Z6988,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4731 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1830 36),Z5398,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2662,Z6108,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4046 u63 63) u127 127),(R Z7200 u80 80),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z4881 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2042 36),(R (R Z5507 u63 63) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2899 u64 64),Z6408,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z523,Z4308,Z7634,Z523⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5026,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2240,(R Z5647 u117 117),Z2240,Z2240⟩,⟨(R u126 Z3207 126),Z6700,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4534,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1579 u63 63),Z5282,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3546,Z6855,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,Z7049,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),(R Z4780 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1879,(R (R Z5427 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6180,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4092 u109 109),Z7278,(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z4928,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z5544 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2943 57),Z6480,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 Z556 28),Z4344,Z7727,(R u28 Z556 28)⟩,⟨Z1386,(R Z5194 u93 93),Z1386,Z1386⟩,⟨(R u36 Z2256 36),(R (R Z5746 u63 63) u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3352,Z6735,Z3352,Z3352⟩⟩,⟨⟨Z771,Z4580,Z771,Z771⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5310,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5902,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3606,Z6879,Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39947 ok39947)
