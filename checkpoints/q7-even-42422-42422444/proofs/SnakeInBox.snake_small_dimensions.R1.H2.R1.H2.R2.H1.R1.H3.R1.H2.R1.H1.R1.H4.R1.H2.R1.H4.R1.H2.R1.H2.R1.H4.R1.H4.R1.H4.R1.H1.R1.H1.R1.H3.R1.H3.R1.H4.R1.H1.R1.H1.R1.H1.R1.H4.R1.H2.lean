import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s23207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035926877187244056) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 100064014434358) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 7305658332095684329492) (lf 13893198019) (lf 13893198019)) (lf 3162407)) (node (node (lf 1400971) (lf 810733699934355484) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 7114162248) (lf 7449600047) (lf 7449600047)) (node (lf 12913288357382309134366) (lf 8781415878990712094752) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3375461)) (node (node (lf 10182728842672787832836) (lf 810742496698466348) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777897163571348) (lf 1080989262411546724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15906676909) (lf 14899675230) (lf 15906676909) (lf 15906676909)) (lf 1026906483658555403)) (node (node (lf 1318945) (lf 819754095341912116) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 891813890416492552) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16577773750) (lf 7114129419))) (node (node (node (lf 1204363) (lf 1026926274868150296) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 1026920778652483638) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 114359142055956) (lf 7449747535) (lf 7449747535)) (lf 3260721)) (node (node (lf 1187979) (lf 819740902141902876) (lf 1187979) (lf 1187979)) (node (lf 62125695672337) (lf 1080990361923141704) (lf 62125695672337) (lf 62125695672337)) (node (lf 7181492323) (lf 828755800930730020) (lf 7181492323) (lf 7181492323)) (lf 3375473)) (node (node (lf 84023517438318590189256710) (lf 819749698637578284) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 6493884492663606050824) (lf 105015642742935) (lf 105015642742935)) (node (lf 69826438291503) (lf 122059079008326) (lf 69826438291503) (lf 69826438291503)) (lf 94567329103916)) (node (node (lf 2617548835) (lf 1035926877187407924) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 6493929530858903093260) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2105537) (lf 8053768199))) (node (node (node (lf 4630814725) (lf 7114162200) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 105560230395968) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434569) (lf 7305658333195195957270) (lf 62127843434569) (lf 62127843434569)) (lf 3350935)) (node (node (lf 5435957257) (lf 85770363273244) (lf 5435957257) (lf 5435957257)) (node (lf 16174817457) (lf 125351439925324) (lf 16174817457) (lf 16174817457)) (node (lf 129757741858980) (lf 108862791794726) (lf 129757741858980) (lf 129757741858980)) (lf 3219847)) (node (node (lf 1286173) (lf 94566456295468) (lf 1286173) (lf 1286173)) (node (lf 172627486720042) (lf 7453160220494521352200) (lf 172627486720042) (lf 172627486720042)) (lf 132507192107185) (lf 98964099989515)) (node (node (lf 29140078338083) (lf 98964100268084) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530236715075) (lf 909828289194442764) (lf 55530236715075) (lf 55530236715075)) (lf 3293449) (lf 131949449314315))) (node (node (node (lf 1237127) (lf 8053932056) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 105561572687936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104422856248672326) (lf 104463671476246) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457353)) (node (node (lf 1543675923) (lf 1026906485001322524) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 125352379449430) (lf 12282388643) (lf 12282388643)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351)) (lf 100064618266648)) (node (node (lf 103914386137229) (lf 1026915281496997932) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211759) (lf 6493992579054663139336) (lf 35738356211759) (lf 35738356211759)) (lf 1666396739890462770) (lf 105562176553024)) (node (node (lf 15369347237) (lf 98964503199796) (lf 15369347237) (lf 15369347237)) (node (lf 113263053914246) (lf 7674521155976508391444) (lf 113263053914246) (lf 113263053914246)) (lf 3277079) (lf 819749693805658136)))) (node (node (node (node (lf 286739) (lf 98964502642712) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 100062672289846) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 828759098391920660) (lf 44535388921869) (lf 44535388921869)) (lf 3309863)) (node (node (lf 80999653353768227677749252) (lf 810733701947621404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 125351037157448) (lf 16040468655) (lf 16040468655)) (node (lf 1826977) (lf 891813892027105312) (lf 1826977) (lf 1826977)) (lf 3539301)) (node (node (lf 99516339626117) (lf 8855247897879028072492) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 1080989263351119972) (lf 1499191) (lf 1499191)) (node (lf 69826572574827) (lf 107764890763326) (lf 69826572574827) (lf 69826572574827)) (lf 1080949679992307723)) (node (node (lf 35736342732825) (lf 864790089333997620) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389105) (lf 7674701293364533772296) (lf 106115691389105) (lf 106115691389105)) (lf 3080313) (lf 9060401228))) (node (node (node (lf 1597587) (lf 105561169854488) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 1035927977907241014) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449862223) (lf 828747003898052630) (lf 7449862223) (lf 7449862223)) (lf 3424565)) (node (node (lf 1433739) (lf 8412580074508629049372) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 8053932104) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15369789603) (lf 12349374500) (lf 15369789603) (lf 15369789603)) (lf 3482023)) (node (node (lf 12215050374) (lf 8412580083304722071596) (lf 12215050374) (lf 12215050374)) (node (lf 7010591510958326464662) (lf 828743704423596040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131957436235982) (lf 819754091852234763)) (node (node (lf 6644097059) (lf 98964502806580) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 828747003226963980) (lf 5570601027) (lf 5570601027)) (lf 3260675) (lf 125351439925259))) (node (node (node (lf 13221568645) (lf 7114244120) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458404) (lf 105558888251456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396576851988690042896) (lf 828755799991205910) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3473729)) (node (node (lf 9731940489) (lf 1080949679992700956) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 126450951569484) (lf 1466419) (lf 1466419)) (node (lf 1892455) (lf 12349423658) (lf 1892455) (lf 1892455)) (lf 3408255)) (node (node (lf 15944730714125) (lf 1080958476085723180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 8781325793804024987656) (lf 12953559221) (lf 12953559221)) (lf 141303419117745) (lf 100064618528822)) (node (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 7231979437793722482700) (lf 15369543875) (lf 15369543875)) (lf 3326221) (lf 774704900767711256))) (node (node (node (lf 40133852209157) (lf 8456699928) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709974640019669132) (lf 1026926276210622528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939803) (lf 7674737329858134196246) (lf 14966939803) (lf 14966939803)) (lf 3244363)) (node (node (lf 5570224147) (lf 1035913684256079900) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 126451891093590) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108016365720846502) (lf 891817192172601406) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 125353386082328)) (node (node (lf 846763051944411276) (lf 1035922480751755308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341871) (lf 90169080578056) (lf 8523341871) (lf 8523341871)) (lf 16510632114) (lf 1035933474257109003)) (node (node (lf 99517413499013) (lf 8412580088802280210486) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 828747003763834900) (lf 44535120453701) (lf 44535120453701)) (lf 3162395) (lf 1026915279751708696)))) (node (node (node (node (lf 1106053) (lf 1026920777309929496) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 1026920777310191670) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 909828289731313684) (lf 44535388872717) (lf 44535388872717)) (lf 3309867)) (node (node (lf 95118293049477) (lf 7084369465202851627036) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8053768264) (lf 12819226791) (lf 12819226791)) (node (lf 2105505) (lf 104464342564896) (lf 2105505) (lf 2105505)) (lf 3457383)) (node (node (lf 810733704834072708) (lf 819749695013699628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578662) (lf 1080990362862747750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 62129856897071) (lf 130854635290686) (lf 62129856897071) (lf 62129856897071)) (lf 810742494416699399)) (node (node (lf 10625612834976808796176) (lf 8486367063997741006900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557105825) (lf 111059801817096) (lf 106115557105825) (lf 106115557105825)) (lf 17181802684) (lf 9329000524))) (node (node (node (lf 1409359877) (lf 125351037042712) (lf 1409359877) (lf 1409359877)) (node (lf 7181033515) (lf 100064014712886) (lf 7181033515) (lf 7181033515)) (node (lf 13893198023) (lf 6272631657866327261206) (lf 13893198023) (lf 13893198023)) (lf 3408183)) (node (node (lf 1695919) (lf 864776898415689756) (lf 1695919) (lf 1695919)) (node (lf 16174686383) (lf 8456699976) (lf 16174686383) (lf 16174686383)) (node (lf 195719848542276) (lf 7674728330355460833316) (lf 195719848542276) (lf 195719848542276)) (lf 3375481)) (node (node (lf 18143619751945) (lf 864785694508711980) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 81372987424776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1080995317645164718) (lf 98961147199495)) (node (node (lf 15235063971) (lf 98963160662068) (lf 15235063971) (lf 15235063971)) (node (lf 97322144410151951708749891) (lf 828755799320117260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 3482023) (lf 126451891093515))) (node (node (node (lf 11074183301) (lf 1080989262411497496) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 1080969471202000960) (lf 97318390292645) (lf 97318390292645)) (node (lf 131955422773392) (lf 855785094336987158) (lf 131955422773392) (lf 131955422773392)) (lf 3227973)) (node (node (lf 10805715081) (lf 1035913683047989276) (lf 10805715081) (lf 10805715081)) (node (lf 450611) (lf 8053932108) (lf 450611) (lf 450611)) (node (lf 13208400242012121219142) (lf 108863060230186) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9059893259)) (node (node (lf 1946329101) (lf 1035922479141011500) (lf 1946329101) (lf 1946329101)) (node (lf 12685058205) (lf 7305604282303086018568) (lf 12685058205) (lf 12685058205)) (lf 9445818464107209818288) (lf 1035927978913873974)) (node (node (lf 10773348923200854310916) (lf 8855473082258443518004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 114358605185036) (lf 47833655337027) (lf 47833655337027)) (lf 3260687) (lf 85767678558232))) (node (node (node (lf 9731907717) (lf 774704903586414620) (lf 9731907717) (lf 9731907717)) (node (lf 3288719399) (lf 1035933475868033088) (lf 3288719399) (lf 3288719399)) (node (lf 1654938) (lf 130851950936086) (lf 1654938) (lf 1654938)) (lf 3359063)) (node (node (lf 10403111059) (lf 85770363551772) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 8456585302) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076870067985174806694) (lf 909834889216999492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 8053260295)) (node (node (lf 4228128799) (lf 1080958476622889004) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 93467615510536) (lf 105565935550638) (lf 105565935550638)) (lf 8121147447) (lf 105561169854475)) (node (node (lf 1368103) (lf 864791192469504054) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154308) (lf 828750302298767380) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3293467) (lf 94566053412888)))) (node (node (node (node (lf 1597573) (lf 100063611633688) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 100064014549046) (lf 12416589989) (lf 12416589989)) (node (lf 1695823) (lf 104463537258516) (lf 1695823) (lf 1695823)) (lf 3457325)) (node (node (lf 774704907479523466) (lf 8412535038512355262492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622125) (lf 1080989262411497544) (lf 35737416622125) (lf 35737416622125)) (node (lf 6913040483) (lf 7674737335355692335136) (lf 6913040483) (lf 6913040483)) (lf 3457387)) (node (node (lf 47830836387863) (lf 8486322023603420708908) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 8456700010) (lf 105015777091735) (lf 105015777091735)) (node (lf 61030076833871) (lf 130855037943876) (lf 61030076833871) (lf 61030076833871)) (lf 1026915279751708683)) (node (node (lf 10805813393) (lf 864790092957876276) (lf 10805813393) (lf 10805813393)) (node (lf 7121298999747529801888) (lf 828743704692031500) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1720444884563509310) (lf 125353386082390))) (node (node (node (lf 2483134469) (lf 8053653528) (lf 2483134469) (lf 2483134469)) (node (lf 95669055742090) (lf 105558217130048) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 7674584207470803320854) (lf 16040714439) (lf 16040714439)) (lf 3391803)) (node (node (lf 3288473613) (lf 1035913683047874588) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 131948912230476) (lf 16174686381) (lf 16174686381)) (node (lf 130307497681093) (lf 936849888703545382) (lf 130307497681093) (lf 130307497681093)) (lf 3473785)) (node (node (lf 1269787) (lf 1026915279751938092) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 828744803935240200) (lf 12953526455) (lf 12953526455)) (lf 202317723713616) (lf 98963160465415)) (node (node (lf 12013887651) (lf 1026919677798563892) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 96766418878476) (lf 13624729795) (lf 13624729795)) (lf 3178761) (lf 8053932043))) (node (node (node (lf 188423) (lf 1080990361923141656) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1035933474257289280) (lf 97318390243469) (lf 97318390243469)) (node (lf 1605780) (lf 936849887629803542) (lf 1605780) (lf 1605780)) (lf 3293511)) (node (node (lf 14027071633) (lf 85770363387932) (lf 14027071633) (lf 14027071633)) (node (lf 417811) (lf 8456699980) (lf 417811) (lf 417811)) (node (lf 131407143526599) (lf 936849889374634032) (lf 131407143526599) (lf 131407143526599)) (lf 85770966892568)) (node (node (lf 103914386186389) (lf 94566456410156) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592311) (lf 7305631303900850290696) (lf 4362592311) (lf 4362592311)) (lf 974899) (lf 100064887128118)) (node (node (lf 15369281699) (lf 98964100431924) (lf 15369281699) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 828744804740546580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3227925) (lf 1080949679992307736))) (node (node (node (lf 352267) (lf 774704906270769180) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1080969471739166784) (lf 4228243499) (lf 4228243499)) (node (lf 69825364418639) (lf 96767358402586) (lf 69825364418639) (lf 69825364418639)) (lf 3211615)) (node (node (lf 29138736029715) (lf 6715425585324827770924) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 1035953265735155812) (lf 103916265447573) (lf 103916265447573)) (node (lf 1630363545428901930) (lf 999907981276201030) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060728856)) (node (node (lf 6375596059) (lf 819754093060210740) (lf 6375596059) (lf 6375596059)) (node (lf 12819284142) (lf 7674638242969750470664) (lf 12819284142) (lf 12819284142)) (lf 7986798679) (lf 5771952139)) (node (node (lf 10847144907794593103878) (lf 1035927976699035702) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 6493992585651732906004) (lf 1663051) (lf 1663051)) (lf 3277089) (lf 98960878764056))))) (node (node (node (node (node (lf 286725) (lf 98963160465432) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 100061330112566) (lf 12282355879) (lf 12282355879)) (node (lf 113263322349706) (lf 8781397857995132813332) (lf 113263322349706) (lf 113263322349706)) (lf 3211559)) (node (node (lf 1663115) (lf 810733700605444124) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 131948912148552) (lf 11879702699) (lf 11879702699)) (node (lf 1827023) (lf 96767761055776) (lf 1827023) (lf 1827023)) (lf 3391845)) (node (node (lf 99516339626131) (lf 8412526040109193527340) (lf 99516339626131) (lf 99516339626131)) (node (lf 828761849185206420) (lf 125352379498596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 131957302001836) (lf 15973417070) (lf 131957302001836) (lf 131957302001836)) (lf 1035913683047514123)) (node (node (lf 18144022470681) (lf 8855256909476329340980) (lf 18144022470681) (lf 18144022470681)) (node (lf 175926222913568) (lf 12349145096) (lf 175926222913568) (lf 175926222913568)) (lf 25233924214) (lf 9060679752))) (node (node (node (lf 1335435) (lf 1035933474257109016) (lf 1335435) (lf 1335435)) (node (lf 101166882275492) (lf 1026920779055136822) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731147) (lf 8781587009179482718228) (lf 7449731147) (lf 7449731147)) (lf 3309873)) (node (node (lf 1187975) (lf 819740902544556060) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 126451891093576) (lf 62126769446929) (lf 62126769446929)) (node (lf 7181459523) (lf 93469494558756) (lf 7181459523) (lf 7181459523)) (lf 3408241)) (node (node (lf 84023517546408279781031942) (lf 864785691287486508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 76974940848136) (lf 135802505322663) (lf 135802505322663)) (node (lf 110620845065368920025317422) (lf 130855172161606) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94566456066055)) (node (node (lf 2885984291) (lf 98963160629300) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 828744804203675660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 3187075) (lf 9060679766))) (node (node (node (lf 9463472261) (lf 131948912148504) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1080969471201968192) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 91269531746326) (lf 62127843418185) (lf 62127843418185)) (lf 3375425)) (node (node (lf 3288604689) (lf 85767678951452) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 1080989262411497548) (lf 16174686353) (lf 16174686353)) (node (lf 125909249589412) (lf 828759099868315690) (lf 125909249589412) (lf 125909249589412)) (lf 3416479)) (node (node (lf 18143888236565) (lf 94563771973676) (lf 18143888236565) (lf 18143888236565)) (node (lf 172627486720026) (lf 7674521149379438624776) (lf 172627486720026) (lf 172627486720026)) (lf 141303419363505) (lf 98965375615028)) (node (node (lf 55528357404707) (lf 98964502921268) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505183301) (lf 936849886958714892) (lf 55530505183301) (lf 55530505183301)) (lf 3178765) (lf 131949851967499))) (node (node (node (lf 1368199) (lf 8456585240) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 8486529200181396406336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672278) (lf 7305793441184017317910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490121)) (node (node (lf 1812111379) (lf 1026906485403975708) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 125352782102614) (lf 12282388627) (lf 12282388627)) (node (lf 131407143297191) (lf 7674728336952530599984) (lf 131407143297191) (lf 131407143297191)) (lf 9060286488)) (node (node (lf 720662262378037388) (lf 1035922479409578028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211743) (lf 7231862342004387381256) (lf 35738356211743) (lf 35738356211743)) (lf 2023651) (lf 105562176667712)) (node (node (lf 12148056197) (lf 864791188845625398) (lf 12148056197) (lf 12148056197)) (node (lf 126457193447558) (lf 8191029990041315360788) (lf 126457193447558) (lf 126457193447558)) (lf 3293463) (lf 94562832187416)))) (node (node (node (node (lf 548883) (lf 864791188308672536) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 1080963973643862070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996997) (lf 96766955749396) (lf 5167996997) (lf 5167996997)) (lf 3162411)) (node (node (lf 81000833945388945089052676) (lf 8855247889082935050268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 126450683002952) (lf 11745452199) (lf 11745452199)) (node (lf 14966988961) (lf 936849888300892192) (lf 14966988961) (lf 14966988961)) (lf 3359079)) (node (node (lf 10537312389) (lf 810742498980167724) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 125352782266468) (lf 30239992635415) (lf 30239992635415)) (node (lf 62129856929871) (lf 7674737351848366751806) (lf 62129856929871) (lf 62129856929871)) (lf 85769960259591)) (node (node (lf 35736342700049) (lf 864790089602433076) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691323553) (lf 104462731952136) (lf 106115691323553) (lf 106115691323553)) (lf 2105581) (lf 126450682920971))) (node (node (node (lf 1597603) (lf 105561572507672) (lf 1597603) (lf 1597603)) (node (lf 101166882259080) (lf 1035927978309894198) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027448523) (lf 828750302432985110) (lf 14027448523) (lf 14027448523)) (lf 3473717)) (node (node (lf 1695883) (lf 8486367050803601473564) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 8456585288) (lf 11879702701) (lf 11879702701)) (node (lf 15504007363) (lf 7231979450987862016036) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 18143619768341) (lf 8486367059599694495788) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 7305577260705321746440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131957436235950) (lf 864790088797028363)) (node (node (lf 11208532131) (lf 98961818484788) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 828750301761896460) (lf 5033746499) (lf 5033746499)) (lf 3293443) (lf 125352379449355))) (node (node (node (lf 10000375941) (lf 8053768216) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458380) (lf 1026926274868248640) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716465226540220432) (lf 8781415873493153955862) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3522881)) (node (node (lf 10805715085) (lf 85769960652828) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 126451891093580) (lf 3691421747) (lf 3691421747)) (node (lf 56631493189671) (lf 1071957877793341482) (lf 56631493189671) (lf 56631493189671)) (lf 3441023)) (node (node (lf 18143888187405) (lf 94566053675052) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 6125012661583527231496) (lf 12953559213) (lf 12953559213)) (lf 1153054011731837136) (lf 100061329932299)) (node (node (lf 55528357404677) (lf 1026919679140855860) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369543813) (lf 104463000387596) (lf 15369543813) (lf 15369543813)) (lf 3162383) (lf 810733698323546136))) (node (node (node (lf 40133852274697) (lf 6715389547731715719196) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488437388) (lf 1026926276613275712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1818826) (lf 108861718052886) (lf 1818826) (lf 1818826)) (lf 3391821)) (node (node (lf 10134659219) (lf 1035913684658733084) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 126452293746774) (lf 169328347856916) (lf 169328347856916)) (node (lf 1071983720075411622) (lf 936853188446388286) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126452897726488)) (node (node (lf 846764701413179532) (lf 1080958476085968940) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341855) (lf 828753600028393480) (lf 8523341855) (lf 8523341855)) (lf 8523817079) (lf 105560230330375)) (node (node (lf 125906229502117) (lf 864791191127326774) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 7305604288900155785236) (lf 40136939708425) (lf 40136939708425)) (lf 3195163) (lf 1035922479140667416)))) (node (node (node (node (lf 1138821) (lf 1035927976698888216) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 100062672371766) (lf 12416589991) (lf 12416589991)) (node (lf 5436448781) (lf 936849887495585812) (lf 5436448781) (lf 5436448781)) (lf 3375405)) (node (node (lf 6346382602072256233604) (lf 819740898920677404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8456421448) (lf 16040452263) (lf 16040452263)) (node (lf 17248690337) (lf 7305793446681575456800) (lf 17248690337) (lf 17248690337)) (lf 3359083)) (node (node (lf 30238247673875) (lf 819749695282135084) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 126452293894246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69826572574799) (lf 108864805060676) (lf 69826572574799) (lf 69826572574799)) (lf 810742494416699403)) (node (node (lf 10625612834976808763408) (lf 864790091615698996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288670369) (lf 114358336749576) (lf 106115288670369) (lf 106115288670369)) (lf 69826438225983) (lf 8053686279))) (node (node (node (lf 2483101701) (lf 126450682888216) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1080963974181027894) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 6493992586751244533782) (lf 14966972619) (lf 14966972619)) (lf 3424567)) (node (node (lf 927837190414745734) (lf 864776898818342940) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 132504104607919) (lf 125351037157452) (lf 132504104607919) (lf 132504104607919)) (node (lf 195719848542244) (lf 7674737337554715590692) (lf 195719848542244) (lf 195719848542244)) (lf 3408249)) (node (node (lf 1261025489527685140) (lf 864785694911365164) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653868811560468630) (lf 5682272789415183171592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407076245678) (lf 98965106901044)) (node (node (lf 11476983971) (lf 1080962874132234292) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 7010528436916257636364) (lf 13356277955) (lf 13356277955)) (lf 3514795) (lf 126453166309478))) (node (node (node (lf 13221798021) (lf 125352379449368) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 105561169952832) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151171) (lf 882806692101259286) (lf 5839151171) (lf 5839151171)) (lf 3162439)) (node (node (lf 11879456905) (lf 85769021210652) (lf 11879456905) (lf 11879456905)) (node (lf 3691405347) (lf 8456585292) (lf 3691405347) (lf 3691405347)) (node (lf 13208400242012121219110) (lf 111062083518506) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100064618266635)) (node (node (lf 88521223397525) (lf 94565114232876) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 7674539163777948139528) (lf 12684992669) (lf 12684992669)) (lf 1153054011731607728) (lf 1035927976698888203)) (node (node (lf 10773348927598900822020) (lf 1035926878395613236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 130851279847436) (lf 47834058006599) (lf 47834058006599)) (lf 3293455) (lf 1026906483658555416))) (node (node (node (lf 79174032212100) (lf 774704904928591900) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 1080969471202246720) (lf 4228259887) (lf 4228259887)) (node (lf 630813) (lf 828750302701420570) (lf 630813) (lf 630813)) (lf 3424599)) (node (node (lf 12013723795) (lf 1080949680529866780) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 131949449314390) (lf 103915996995749) (lf 103915996995749)) (node (lf 61030076604459) (lf 936856486981271620) (lf 61030076604459) (lf 61030076604459)) (lf 9060679704)) (node (node (lf 6375612447) (lf 1080958477025542188) (lf 6375612447) (lf 6375612447)) (node (lf 12886466742) (lf 8781415865796572561416) (lf 12886466742) (lf 12886466742)) (lf 8523800679) (lf 105561572507655)) (node (node (lf 30239724199971) (lf 100060658991158) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477220814650114056) (lf 7674566191972782178324) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3178785) (lf 94566456066072)))) (node (node (node (node (lf 1204359) (lf 100064014286872) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 8486529194683838267446) (lf 11879620745) (lf 11879620745)) (node (lf 5436465227) (lf 7674737328758622568468) (lf 5436465227) (lf 5436465227)) (lf 3522861)) (node (node (lf 774704907278172292) (lf 8486322014807327686684) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446959) (lf 125352379449416) (lf 62126769446959) (lf 62126769446959)) (node (lf 7181475939) (lf 108862389141536) (lf 7181475939) (lf 7181475939)) (lf 3539307)) (node (node (lf 47832447000599) (lf 819749697295401004) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 131949852033136) (lf 135802505339063) (lf 135802505339063)) (node (lf 61030076833839) (lf 8191291226307494019142) (lf 61030076833839) (lf 61030076833839)) (lf 94566053412871)) (node (node (lf 12953329821) (lf 98961147363380) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 81373255860236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 14093884494345342271550) (lf 131948912230407))) (node (node (node (lf 4630618117) (lf 8456306712) (lf 4630618117) (lf 4630618117)) (node (lf 94569476931722) (lf 105558888218688) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 90170020102166) (lf 16040845519) (lf 16040845519)) (lf 3440955)) (node (node (lf 5435957261) (lf 85769021095964) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 8053768268) (lf 106114751766673) (lf 106114751766673)) (node (lf 125909316706469) (lf 999900283486847014) (lf 125909316706469) (lf 125909316706469)) (lf 3506553)) (node (node (lf 10404098780955983101962) (lf 1035922479140896812) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526453) (lf 7010438362724686807048) (lf 12953526453) (lf 12953526453)) (lf 202317723713584) (lf 98963160465419)) (node (node (lf 15235113123) (lf 1035926877187522612) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 855785093665898508) (lf 15235342531) (lf 15235342531)) (lf 3211529) (lf 9329115242))) (node (node (node (lf 319495) (lf 126451891093528) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 105560230510656) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470487) (lf 999900282413105174) (lf 52232641470487) (lf 52232641470487)) (lf 3342663)) (node (node (lf 14027202705) (lf 8486529180390187106332) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 1035953265466703958) (lf 12282405043) (lf 12282405043)) (node (lf 131407143526567) (lf 12349472816) (lf 131407143526567) (lf 131407143526567)) (lf 94567060045848)) (node (node (lf 103914386186381) (lf 1026915280154820652) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 7674566185375712411656) (lf 4362592303) (lf 4362592303)) (lf 811091) (lf 1080963975187660854)) (node (node (lf 125905692565667) (lf 98964503085108) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 7010438369321756573716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3277077) (lf 85769960259608))) (node (node (node (lf 614411) (lf 6715425576528734748700) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1080969472141819968) (lf 7449468971) (lf 7449468971)) (node (lf 69825364418591) (lf 891813891624452122) (lf 69825364418591) (lf 69825364418591)) (lf 3277151)) (node (node (lf 29139004465171) (lf 7084360466799689891884) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 8855473108646722584676) (lf 101716973625493) (lf 101716973625493)) (node (lf 1630361895557480490) (lf 13289062470) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774704900767711243)) (node (node (lf 4228112407) (lf 819754093328646196) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 96766150443016) (lf 1581121) (lf 1581121)) (lf 7986798647) (lf 125353654517832)) (node (node (lf 10847144912192639614982) (lf 100062672257078) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829040083011) (lf 7305649324896429572116) (lf 58829040083011) (lf 58829040083011)) (lf 3178789) (lf 98961147199512))))) (node (node (node (node (node (lf 548869) (lf 1080962874132037656) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 1026920777310109750) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 6494019607249497178132) (lf 44535388921925) (lf 44535388921925)) (lf 3227943)) (node (node (lf 1155085) (lf 8412526031313100505116) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8053686344) (lf 11879702695) (lf 11879702695)) (node (lf 1827025) (lf 855785095008075808) (lf 1827025) (lf 1827025)) (lf 3424613)) (node (node (lf 10537312403) (lf 8486313016404165951532) (lf 10537312403) (lf 10537312403)) (node (lf 846776247694688404) (lf 125352782151780) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999)) (lf 85769020735499)) (node (node (lf 35736342749209) (lf 819754096281436212) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421873) (lf 7231979435594699227144) (lf 106115691421873) (lf 106115691421873)) (lf 25233924214) (lf 9329115208))) (node (node (node (lf 1597579) (lf 105560230330392) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 1035927976967716918) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 122055723565076) (lf 6375989319) (lf 6375989319)) (lf 3375413)) (node (node (lf 1433745) (lf 864776895194464284) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 126452293746760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15504023779) (lf 96768029491236) (lf 15504023779) (lf 15504023779)) (lf 3441009)) (node (node (lf 100065692762246) (lf 864785691555921964) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802505322647) (lf 5534689829625983565832) (lf 135802505322647) (lf 135802505322647)) (node (lf 132507192058063) (lf 130855843250256) (lf 132507192058063) (lf 132507192058063)) (lf 94566456066059)) (node (node (lf 2886000675) (lf 1080962874132201524) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 82472767504396) (lf 4765294659) (lf 4765294659)) (lf 3195139) (lf 8053768203))) (node (node (node (lf 10000343173) (lf 8053686296) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 105561169920064) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388905489) (lf 8781397859094644441110) (lf 44535388905489) (lf 44535388905489)) (lf 3408193)) (node (node (lf 5436088337) (lf 1035913683047907356) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 125352379449420) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062975421309026468) (lf 96768432144426) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359103)) (node (node (lf 18143888236557) (lf 1035922479140929580) (lf 18143888236557) (lf 18143888236557)) (node (lf 172627486654490) (lf 8191029983444245594120) (lf 172627486654490) (lf 172627486654490)) (lf 132507191877809) (lf 100064618414134)) (node (node (lf 55528894275619) (lf 8486529193584326639668) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715013) (lf 12349177868) (lf 55530236715013) (lf 55530236715013)) (lf 3195149) (lf 8456699915))) (node (node (node (lf 1630343) (lf 131949449314328) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1026926275271098432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104419007622332438) (lf 7674728322658879438870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162443)) (node (node (lf 1812127763) (lf 1035913683316555804) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 126450951569494) (lf 1482805) (lf 1482805)) (node (lf 135805189808295) (lf 7674737344151785357360) (lf 135805189808295) (lf 135805189808295)) (lf 9060319256)) (node (node (lf 846764701413228692) (lf 8855473077860397006892) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823350956087) (lf 7305649318299359805448) (lf 69823350956087) (lf 69823350956087)) (lf 2023603) (lf 105562445103168)) (node (node (lf 15369412773) (lf 864791189114060854) (lf 15369412773) (lf 15369412773)) (node (lf 126457663250566) (lf 82473304375316) (lf 126457663250566) (lf 126457663250566)) (lf 3408153) (lf 94563100622872)))) (node (node (node (node (lf 548899) (lf 100060390408216) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 100063611813942) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 855785094202769428) (lf 42336231399437) (lf 42336231399437)) (lf 3195179)) (node (node (lf 81000834017446539126980612) (lf 810733702887145500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 7114244168) (lf 12819226795) (lf 12819226795)) (node (lf 2105553) (lf 999900283084193824) (lf 2105553) (lf 2105553)) (lf 3408231)) (node (node (lf 12147990677) (lf 810742499382820908) (lf 12147990677) (lf 12147990677)) (node (lf 34638307581975) (lf 126451891126374) (lf 34638307581975) (lf 34638307581975)) (node (lf 62129856929839) (lf 108864402407486) (lf 62129856929839) (lf 62129856929839)) (lf 85770967646236)) (node (node (lf 87045020344130017658339344) (lf 864790090273521716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557171377) (lf 107761266884616) (lf 106115557171377) (lf 106115557171377)) (lf 2105533) (lf 7114162183))) (node (node (node (lf 7158066364012550996100) (lf 5100863512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1080963973644107830) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 7674566193072293806102) (lf 14027448519) (lf 14027448519)) (lf 3522869)) (node (node (lf 1433735) (lf 864776897476165660) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 131949449314376) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504007331) (lf 104464611000356) (lf 15504007331) (lf 15504007331)) (lf 3391859)) (node (node (lf 13745439023113) (lf 864785693569187884) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 7674512142180183867400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1080995317645164718) (lf 98960878764039)) (node (node (lf 11476967587) (lf 1026919677798481972) (lf 11476967587) (lf 11476967587)) (node (lf 5570617411) (lf 90169349013516) (lf 5570617411) (lf 5570617411)) (lf 3318163) (lf 125353654681700))) (node (node (node (lf 11074117765) (lf 1035953265466703896) (lf 11074117765) (lf 11074117765)) (node (lf 1351104630041640972) (lf 1035933474257207360) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948559) (lf 828759098526138390) (lf 16174948559) (lf 16174948559)) (lf 3547567)) (node (node (lf 11879456909) (lf 85770363306012) (lf 11879456909) (lf 11879456909)) (node (lf 434227) (lf 126452293746764) (lf 434227) (lf 434227)) (node (lf 61029808136231) (lf 7231979454286396899370) (lf 61029808136231) (lf 61029808136231)) (lf 3473791)) (node (node (lf 2214830101) (lf 94566456328236) (lf 2214830101) (lf 2214830101)) (node (lf 12953559197) (lf 828747002958528520) (lf 12953559197) (lf 12953559197)) (lf 1153054011731837104) (lf 1026920779659116598)) (node (node (lf 55528894275589) (lf 1026919679543509044) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357547602052) (lf 107761535320076) (lf 125357547602052) (lf 125357547602052)) (lf 3211535) (lf 85766739034136))) (node (node (node (lf 9739988966106397196292) (lf 774704902646890524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 1035933474525855808) (lf 1433647) (lf 1433647)) (node (lf 1818778) (lf 114359276273686) (lf 1818778) (lf 1818778)) (lf 3178833)) (node (node (lf 10403094675) (lf 1080949679992946716) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 131948912394326) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108012517094375590) (lf 12752191550) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 131950455947288)) (node (node (lf 2214846491) (lf 94566053920812) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672815) (lf 91268592222216) (lf 69823216672815) (lf 69823216672815)) (lf 8121147495) (lf 105560230330379)) (node (node (lf 125906229436549) (lf 8855301946572114755638) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 7674539170375017906196) (lf 44535120453641) (lf 44535120453641)) (lf 3244315) (lf 94565113888792)))) (node (node (node (node (lf 1204357) (lf 100062672109592) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 1080963973643943990) (lf 11879637129) (lf 11879637129)) (node (lf 5167947789) (lf 12349243412) (lf 5167947789) (lf 5167947789)) (lf 3391789)) (node (node (lf 702640716170477700) (lf 819740899189112860) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 1035953265466703944) (lf 16040583343) (lf 16040583343)) (node (lf 140752388227232) (lf 7674728328156437577760) (lf 140752388227232) (lf 140752388227232)) (lf 3391851)) (node (node (lf 47830433718291) (lf 819749695953223724) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512780695877238806) (lf 131949449314410) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69826572574767) (lf 114362363281476) (lf 69826572574767) (lf 69826572574767)) (lf 819749693805658123)) (node (node (lf 10625612834976674545680) (lf 8855301945472603127860) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 141300197695665) (lf 122054918258696) (lf 141300197695665) (lf 141300197695665)) (lf 1720444884563640414) (lf 9060679756))) (node (node (node (lf 4630585349) (lf 7114129432) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1080963974583681078) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 828752501456273430) (lf 16040714443) (lf 16040714443)) (lf 3522871)) (node (node (lf 1140957193) (lf 85767678918684) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 126450683002956) (lf 12953460909) (lf 12953460909)) (node (lf 1603336999258325028) (lf 108862657576996) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424633)) (node (node (lf 1261021641035644936) (lf 94563100852268) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719541) (lf 6272568599774962565128) (lf 106115288719541) (lf 106115288719541)) (lf 1974385) (lf 1026919677798285323)) (node (node (lf 12013854883) (lf 98964100186164) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 93467883945996) (lf 13624713411) (lf 13624713411)) (lf 3547567) (lf 126452293746699))) (node (node (node (lf 1105927) (lf 125352782102552) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 105561572606016) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 891813891356016662) (lf 5839151123) (lf 5839151123)) (lf 3211591)) (node (node (lf 14026940553) (lf 1080949679992782876) (lf 14026940553) (lf 14026940553)) (node (lf 3691405331) (lf 131949449314380) (lf 3691405331) (lf 3691405331)) (node (lf 13208400238163494748198) (lf 855785096081817648) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9060286475)) (node (node (lf 88521223397517) (lf 1080958476085805100) (lf 88521223397517) (lf 88521223397517)) (node (lf 864795044384964764) (lf 828750301493461000) (lf 864795044384964764) (lf 864795044384964764)) (lf 1153054011597390000) (lf 100062672109575)) (node (node (lf 11611185315) (lf 1035926878798266420) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 6272568606372032331796) (lf 56630151028807) (lf 56630151028807)) (lf 3326223) (lf 1035913683047514136))) (node (node (node (lf 106507) (lf 8855211860285916020764) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 105561170198592) (lf 7449485359) (lf 7449485359)) (node (lf 23354507292) (lf 87971265249306) (lf 23354507292) (lf 23354507292)) (lf 3178845)) (node (node (lf 12013756563) (lf 1080949680932519964) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 131949851967574) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630363545429098570) (lf 13154844740) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 8053260299)) (node (node (lf 2080595991) (lf 94566456688684) (lf 2080595991) (lf 2080595991)) (node (lf 12886466734) (lf 7231916385199915925512) (lf 12886466734) (lf 12886466734)) (lf 8523800663) (lf 5771952135)) (node (node (lf 56628540137507) (lf 100061330079798) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477224663142154248) (lf 87970862596116) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3211553) (lf 819754091852234776)))) (node (node (node (node (lf 1335431) (lf 105557948629016) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 1026920777712959542) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 108861583835156) (lf 5436465223) (lf 5436465223)) (lf 3178801)) (node (node (lf 385055) (lf 819740901202378780) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 125352782102600) (lf 35737416605713) (lf 35737416605713)) (node (lf 6778806339) (lf 130852622024736) (lf 6778806339) (lf 6778806339)) (lf 3285391)) (node (node (lf 47832446984211) (lf 8855256905078282829868) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 6051162634893771505672) (lf 101717107859607) (lf 101717107859607)) (node (lf 69826438324303) (lf 114362497499206) (lf 69826438324303) (lf 69826438324303)) (lf 94567060668460)) (node (node (lf 12953329809) (lf 98961818452020) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 6051207673089068548108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2105585) (lf 131950455947350))) (node (node (node (lf 2483200005) (lf 125351037075480) (lf 2483200005) (lf 2483200005)) (node (lf 95668988559498) (lf 1026926274868215872) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712209) (lf 8781388851895389683734) (lf 1712209) (lf 1712209)) (lf 3473723)) (node (node (lf 2214731785) (lf 1080949679992668188) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 8456421452) (lf 132504104607917) (lf 132504104607917)) (node (lf 130307497435301) (lf 12349390886) (lf 130307497435301) (lf 130307497435301)) (lf 3539321)) (node (node (lf 10537361555) (lf 94565114118188) (lf 10537361555) (lf 10537361555)) (node (lf 105565532897460) (lf 7231799291609604079624) (lf 105565532897460) (lf 105565532897460)) (lf 202317723467824) (lf 1080962875944468532)) (node (node (lf 8338730055520019054755) (lf 98963160743988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 882806691430170636) (lf 15235375299) (lf 15235375299)) (lf 3227913) (lf 8456585227))) (node (node (node (lf 581639) (lf 126452293746712) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 1080969471202082880) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 12349259798) (lf 52232641372183) (lf 52232641372183)) (lf 3408201)) (node (node (lf 7674638256168252833928) (lf 1026906484061798428) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170915) (lf 125351439925334) (lf 12148170915) (lf 12148170915)) (node (lf 127008828350631) (lf 1071957878195994672) (lf 127008828350631) (lf 127008828350631)) (lf 98959536357383)) (node (node (lf 88521223348365) (lf 8855464070661142249516) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592287) (lf 87970057289736) (lf 4362592287) (lf 4362592287)) (lf 811059) (lf 100064618807350)) (node (node (lf 12148121765) (lf 1080962874669400116) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 7305586274501646270484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3162391) (lf 85770362912792))) (node (node (node (lf 1155211) (lf 7084360458003596869660) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 105561572966464) (lf 4228243495) (lf 4228243495)) (node (lf 1576312102153994270) (lf 12349292570) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3318163)) (node (node (lf 29139004497941) (lf 810742495758942252) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 1035953266674679908) (lf 103915996881045) (lf 103915996881045)) (node (lf 16175177957) (lf 936859785516154954) (lf 16175177957) (lf 16175177957)) (lf 819740903148535836)) (node (node (lf 6375596055) (lf 819754093999734836) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 855785093397463048) (lf 175926223028272) (lf 175926223028272)) (lf 7986667575) (lf 126452897726536)) (node (node (lf 10847144912193109417990) (lf 1080963973643829302) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175202411205714526218) (lf 7674584206371291693076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3195173) (lf 98961818288152))))) (node (node (node (node (node (lf 286731) (lf 98964099989528) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 1035927976699068470) (lf 15503646887) (lf 15503646887)) (node (lf 5436448843) (lf 828755799856988180) (lf 5436448843) (lf 5436448843)) (lf 3260711)) (node (node (lf 42334217805837) (lf 8486313007608072929308) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 8456339528) (lf 12819243183) (lf 12819243183)) (node (lf 2105567) (lf 882806692772347936) (lf 2105567) (lf 2105567)) (lf 3457381)) (node (node (lf 12147925139) (lf 810742498040643628) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163456660) (lf 1080989262948466788) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 62129856929895) (lf 7674728344649111994430) (lf 62129856929895) (lf 62129856929895)) (lf 1080949679992307719)) (node (node (lf 18143888220177) (lf 819754096684089396) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691421857) (lf 7305766411889671651336) (lf 106115691421857) (lf 106115691421857)) (lf 25233924214) (lf 9060728904))) (node (node (node (lf 1335443) (lf 1080969471201902616) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 8855473083357955145782) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449731143) (lf 130851816718356) (lf 7449731143) (lf 7449731143)) (lf 3391797)) (node (node (lf 1695889) (lf 864776896133988380) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126800) (lf 131948912394312) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15369789635) (lf 855785095276511268) (lf 15369789635) (lf 15369789635)) (lf 3457393)) (node (node (lf 10134634630) (lf 864785692227010604) (lf 10134634630) (lf 10134634630)) (node (lf 135801968320663) (lf 5682263782215928414216) (lf 135801968320663) (lf 135801968320663)) (lf 132507192058031) (lf 819754091852234759)) (node (node (lf 3422871587) (lf 98964100153396) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 6272586616372495335436) (lf 5033730115) (lf 5033730115)) (lf 3227907) (lf 9060728918))) (node (node (node (lf 11074084997) (lf 8456339480) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 105561572573248) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843385361) (lf 6494019608349008805910) (lf 62127843385361) (lf 62127843385361)) (lf 3440961)) (node (node (lf 5436219409) (lf 85769021128732) (lf 5436219409) (lf 5436219409)) (node (lf 8855301943827497320592) (lf 125352782102604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 129757741613220) (lf 891813892698193962) (lf 129757741613220) (lf 129757741613220)) (lf 3383707)) (node (node (lf 2214830107) (lf 94565114150956) (lf 2214830107) (lf 2214830107)) (node (lf 172626681348122) (lf 82472499068936) (lf 172626681348122) (lf 172626681348122)) (lf 132507057660081) (lf 100064618446902)) (node (node (lf 29140078338053) (lf 1026919678201331764) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953832472922519257092) (lf 1071957875780075532) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 3244301) (lf 9329164408))) (node (node (node (lf 1122313) (lf 131949851967512) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 8855464081656258527296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856248573974) (lf 107762206408726) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195211)) (node (node (lf 3422740499) (lf 8855473069064303984668) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 1080990361923141718) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108016365720846534) (lf 108863462883376) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9060401176)) (node (node (lf 846764701413228684) (lf 1035922480349102124) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523341879) (lf 7674584199774221926408) (lf 8523341879) (lf 8523341879)) (lf 1859763) (lf 1026926274868150283)) (node (node (lf 15369281669) (lf 864791189785149494) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 8781325800401094754324) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3490073) (lf 94563771711512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100060658843672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 100064014467126) (lf 12416508069) (lf 12416508069)) (node (lf 5436448837) (lf 891813891221798932) (lf 5436448837) (lf 5436448837)) (lf 3244331)) (node (node (lf 95118293082253) (lf 810733703289798684) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 131948912230472) (lf 16040452267) (lf 16040452267)) (node (lf 1712289) (lf 12349341728) (lf 1712289) (lf 1712289)) (lf 3424615)) (node (node (lf 12147925125) (lf 7084369473998944649260) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 1080990362460094566) (lf 65424633159703) (lf 65424633159703)) (node (lf 69826572574823) (lf 114361960628286) (lf 69826572574823) (lf 69826572574823)) (lf 85769960259595)) (node (node (lf 10625473221738958618640) (lf 8412580087702768582708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115557171361) (lf 108860778528776) (lf 106115557171361) (lf 106115557171361)) (lf 1941693) (lf 7114162187))) (node (node (node (lf 872488965) (lf 5771952152) (lf 872488965) (lf 872488965)) (node (lf 7181017131) (lf 100063612059702) (lf 7181017131) (lf 7181017131)) (node (lf 16040730831) (lf 87970996813846) (lf 16040730831) (lf 16040730831)) (lf 3359031)) (node (node (lf 1695879) (lf 8855301932278463594524) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 131949851967560) (lf 12953460911) (lf 12953460911)) (node (lf 1876069) (lf 7305793448880598712356) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 18143619768329) (lf 8855301941074556616748) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 8191020976244990836744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131957436039342) (lf 98965106786356)) (node (node (lf 12013838499) (lf 1035926877187440692) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 91268860657676) (lf 6644359235) (lf 6644359235)) (lf 3449251) (lf 125352782102539))) (node (node (node (lf 13221601413) (lf 125351439925272) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510409228) (lf 105560230428736) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174948497) (lf 96767089967126) (lf 16174948497) (lf 16174948497)) (lf 3490115)) (node (node (lf 14026940557) (lf 1026906483659030556) (lf 14026940557) (lf 14026940557)) (node (lf 3557187603) (lf 131948912394316) (lf 3557187603) (lf 3557187603)) (node (lf 65427854647335) (lf 104465013653546) (lf 65427854647335) (lf 65427854647335)) (lf 3539327)) (node (node (lf 2214830093) (lf 1026915279752052780) (lf 2214830093) (lf 2214830093)) (node (lf 12685058221) (lf 7010456377123196321800) (lf 12685058221) (lf 12685058221)) (lf 1085498367919390896) (lf 1026920777309929483)) (node (node (lf 10773132750418740527108) (lf 1035926877456089140) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 108861046964236) (lf 1630279) (lf 1630279)) (lf 3244303) (lf 85767007469592))) (node (node (node (lf 9740205138888510980100) (lf 774704902915325980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1035933475465379904) (lf 3288719403) (lf 3288719403)) (node (lf 14899822746) (lf 122055857782806) (lf 14899822746) (lf 14899822746)) (lf 3342673)) (node (node (lf 12013707411) (lf 85769960898588) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 8053932118) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108016365720617126) (lf 1071961177267748926) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 131948911722507)) (node (node (lf 2214846487) (lf 94566456573996) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 6494019600652427411464) (lf 106115691372719) (lf 106115691372719)) (lf 8121147479) (lf 1080969471201902603)) (node (node (lf 8412526040113556504708) (lf 864791192066850870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 8191048004439824875540) (lf 44535120437257) (lf 44535120437257)) (lf 3277083) (lf 1080958476085461016)))) (node (node (node (node (lf 1335429) (lf 1080963973643681816) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 100063611895862) (lf 12416508041) (lf 12416508041)) (node (lf 12248998395249496195084) (lf 1071957876316946452) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3440941)) (node (node (lf 774698310208405636) (lf 819740899860201500) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 125351439925320) (lf 1450033) (lf 1450033)) (node (lf 1859683) (lf 107762877497376) (lf 1859683) (lf 1859683)) (lf 3441003)) (node (node (lf 30238650343447) (lf 8412535047308448284716) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091763) (lf 131949851967594) (lf 105015777091763) (lf 105015777091763)) (node (lf 69826438324327) (lf 122058944790596) (lf 69826438324327) (lf 69826438324327)) (lf 94567060389932)) (node (node (lf 106113677893777) (lf 864790092555223092) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 130851011411976) (lf 141300197630113) (lf 141300197630113)) (lf 1720444884563640382) (lf 8053686283))) (node (node (node (lf 1409392645) (lf 131948912115736) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 100064014827574) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 7305649325995941199894) (lf 14966972615) (lf 14966972615)) (lf 3359035)) (node (node (lf 2214731789) (lf 1026906483658915868) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 7114244172) (lf 11879686289) (lf 11879686289)) (node (lf 195719848296484) (lf 891813892429758502) (lf 195719848296484) (lf 195719848296484)) (lf 3449251)) (node (node (lf 1261025489527668744) (lf 94563771940908) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12416639157) (lf 6493929528659879837704) (lf 12416639157) (lf 12416639157)) (lf 62129856716849) (lf 1035926877187244043)) (node (node (lf 15235080355) (lf 98964502839348) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 828759097855049740) (lf 15235326147) (lf 15235326147)) (lf 3383707) (lf 131948912394251))) (node (node (node (lf 73735) (lf 126450951569432) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 1026926274868330560) (lf 130303739125925) (lf 130303739125925)) (node (lf 1613973) (lf 909828289865531414) (lf 1613973) (lf 1613973)) (lf 3227975)) (node (node (lf 11879587985) (lf 85769960734748) (lf 11879587985) (lf 11879587985)) (node (lf 417827) (lf 131949851967564) (lf 417827) (lf 417827)) (node (lf 13208400242012120989734) (lf 891813893100847152) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 9060401163)) (node (node (lf 86322065875085) (lf 94566053756972) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 7231844327605877866504) (lf 1564735) (lf 1564735)) (lf 974947) (lf 100062672109579)) (node (node (lf 12148056227) (lf 1080962874132480052) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 6493929535256949604372) (lf 56630687899719) (lf 56630687899719)) (lf 3195157) (lf 85769020735512))) (node (node (node (lf 221195) (lf 774704905868115996) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 105561572851776) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 828755800259641370) (lf 1826911) (lf 1826911)) (lf 3162463)) (node (node (lf 1220629) (lf 85770363666460) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8456699990) (lf 103916265447589) (lf 103916265447589)) (node (lf 1630363545429098538) (lf 936857586492899398) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9329115160)) (node (node (lf 4228112411) (lf 7084369478396991160372) (lf 4228112411) (lf 4228112411)) (node (lf 105565935550638) (lf 7305703361494888349704) (lf 105565935550638) (lf 105565935550638)) (lf 8523800631) (lf 9060401224)) (node (node (lf 10846928735012479320070) (lf 1026920777310076982) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142137864) (lf 6272631656766815633428) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3244321) (lf 864790088797028376)))) (node (node (node (node (lf 1597575) (lf 105558217064472) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 8855464076158700388406) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 8781541973183208931348) (lf 6376005711) (lf 6376005711)) (lf 3211569)) (node (node (lf 81605370723245044590002182) (lf 8855256896282189807644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 126450951569480) (lf 62126769446957) (lf 62126769446957)) (node (lf 6778806307) (lf 7674593222366639472676) (lf 6778806307) (lf 6778806307)) (lf 3309935)) (node (node (lf 84022336846697872777953286) (lf 819749698234925100) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 6272523563778688778248) (lf 105015642841255) (lf 105015642841255)) (node (lf 69826438324271) (lf 8781587036667273412678) (lf 69826438324271) (lf 69826438324271)) (lf 94566053412875)) (node (node (lf 105563922071696) (lf 1026919677798449204) (lf 105563922071696) (lf 105563922071696)) (node (lf 9445602264933595480224) (lf 6272568601973985820684) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17248952513) (lf 131948912230411))) (node (node (node (lf 4630683653) (lf 126450682920984) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1035933474257174592) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 828753600967917590) (lf 62127843434573) (lf 62127843434573)) (lf 3522875)) (node (node (lf 3288473609) (lf 85769960620060) (lf 3288473609) (lf 3288473609)) (node (lf 12953460881) (lf 1035953265466703948) (lf 12953460881) (lf 12953460881)) (node (lf 129757741859012) (lf 7674737338654227218470) (lf 129757741859012) (lf 129757741859012)) (lf 3187075)) (node (node (lf 85772310036618) (lf 94566053642284) (lf 85772310036618) (lf 85772310036618)) (node (lf 4228210715) (lf 7305586267904576503816) (lf 4228210715) (lf 4228210715)) (lf 132507192107217) (lf 98965107179572)) (node (node (lf 1351717) (lf 1080962874132316212) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 891813890684928012) (lf 1613893) (lf 1613893)) (lf 3260681) (lf 131949449314311))) (node (node (node (lf 1122439) (lf 131948912394264) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 105561170034752) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 1071957876451164182) (lf 65426780905495) (lf 65426780905495)) (lf 3424585)) (node (node (lf 1204243) (lf 8855464061865049227292) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1080989262411497558) (lf 12148170899) (lf 12148170899)) (node (lf 135805726941383) (lf 104465416306736) (lf 135805726941383) (lf 135805726941383)) (lf 98959536357387)) (node (node (lf 103914654638221) (lf 1026915281094344748) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 6272631650169745866760) (lf 8523358271) (lf 8523358271)) (lf 679987) (lf 100063611633675)) (node (node (lf 11611185285) (lf 1080962875072053300) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 7453160227091591118868) (lf 127007486173379) (lf 127007486173379)) (lf 3227927) (lf 810742494416699416))) (node (node (node (lf 1269899) (lf 810733699665920028) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 5771984968) (lf 7449468967) (lf 7449468967)) (node (lf 1576329145188204574) (lf 828753601639006240) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3514795)) (node (node (lf 29138736029701) (lf 810742496027377708) (lf 29138736029701) (lf 29138736029701)) (node (lf 846777897163571364) (lf 1035953267077333092) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16175177901) (lf 13960151120) (lf 16175177901) (lf 16175177901)) (lf 85770967253020)) (node (node (lf 6375858207) (lf 8412535051706494795828) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 882806691161735176) (lf 175926223028256) (lf 175926223028256)) (lf 16577781943) (lf 9060565064)) (node (node (lf 12282290339) (lf 100063611781174) (lf 12282290339) (lf 12282290339)) (node (lf 12175328513094792527882) (lf 8781388850795878055956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3227941) (lf 1026919677798285336))))))
set_option maxRecDepth 524288 in
private def p23207 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1adc339465f8d6e197a319c6b70c6519ae35b86848ccb1b0c33546158d8618522d3c6af0b4d17fe35785fe8bb31abc2ec461d8d7e1872326c6bf0cc9192e326864a8c7f193431f462d8c9a18b230dc64d0c350ec633f83b08cc719fc33146878d521a6233ec6a90d21198635486608cf71aa434345618d8e158233ac6c70d2519be363868a8c831904337464f8cfa1a7a2fec69d0cf517e634e85f88b4b1b042d245ab8d8217f22b0c6ab0ac111d633a84748763193c1d8400f8b56003a2d4c5a9001d169e2d3800e8b4b1694007418d817a015c0c64dff80b637fa6adc0811ab508d604082349aaf02046ab409b80fa026a201c0830805082e031820a847b020411e4237810208da11cc081047108ee040823a82530184094409380fa024a04cc07d013104fe03f813e87c701941f143e580ca0f921f0c06507c1352e1dc8d4a9a8f01246a34d2b80c634aa305c60b0465175e2dd86c10bae04020c6c18d00d93846075812580c20492707c62b0c331aa430c4db3817e36ca6cbc34b04c516f602180c901290f9e2de86af0bee063a1d0c06507cd0e661d0858d073117a635f85e89aa7365c1178d529b4f01d405c824700720222304c00f1b4e18226a1c0e10256047a69ec0811a790aa60248d42813f027c29b82a89c1b10dc2784e0b848e382605c8d9483f3016c0fc45d18ba2027a703c04301923592702c0db085a02ca300c6010119380e15780b29c030ac405945db8d3a176a329c6530b7137be6f7819283fb07f404f4dff84ee365a333c6c10ccd37f6190837880030c3400045d58baa027a2e5c09f0b961afc2dc806e9b63015c09781208c3b172c04f42a98c3a0aa26cccd9903f1369608684588d5b1b0c35685608bc7015c019806c8b83015c6c8400180ae000433e860903ee00240018da48003015c2e085e3000107f66d881fc9bf70a1c1bc4da9801e027c6d485a48c2319f43084dab810236aa6fcc0eb024d09460d68250824f018409346518d5e19426fbc0eb1bb1196e320865a8c03180404f45cd8b9a027a145c0810515375e6f6838284a30204128823a831b375c0c64df5850e0dd26f9c35f06f937c636486398d8618e26f7c5df0bed37b635a8646851706cc145823c9b4f19f42d54d6b9b4e064231bcd6b0c6d1ad635b86b48ba7174c04f4d51859a0baa305c60b1aa20a926f5c37d1adf35bc31b4de99afa0ba26f3c19b073d379616682e89bc718b432686bd1a6137362b58dcc9bc3126469d4ddf85a20d9c1a1415d81960572362c6c70d8a360a6bdc2cd068635ec31b4ddd885e02ca6edc4251b2516b606485ac9bb3018418c81249bab0b346ea460d8466027c6d4860c8c0b1abc3024dd78bee372635785bc9b67016c6e4412380b2027c6d981229bab0ba40db83429ba71b1c31b4dd1851a0dd26e7c33906f137366be85849b6f18346db82a69b9701146a34dc9806201b22e2c6c10b89364e6c982a6812f01f404b45b78b6e1b142cc4dc79a6a1a026dfc07900b606946df82331b8b180c360860c9b6336c43024dc383360e8a6e0c07d009a025e06780969b7b14246de4659813e022c300c5cb0d7e170a2d6c07d0086024a2d1c50911d5001630086090b4616b42dc86590009173e2e7809e800b001403746578d5e195a6dfc1a503f136f64b2896b0a2e25ca6ddc0e51a9900060368001023d36e604482a50b8a36de360861e9b6b020c21580b29a9b353404f45df8d5e177a6d9c5df1b631abc2e74d4d8ba2353408f46238b5a188a002c00507b5359603e809682bb01f40ae8d648bbb1afc2ee4daf80b2181a6c8c06d013e36442dc45ef8d3a17ba6a9cd530549025603e80949b5b1afc30045eb8d8217aa6d5c1ad0479194e35f86529b531b042e64da7813e36442f94607813e172c2d185f3031d17862f0869d0c0d369608f806d1b47177435f85b89b4317d436085d69b3f16b43044d9d833612526cdc6c90d2b1b0c34a4d998c12027c2d685d29b2f06940fb4d95854a364e04f861d8c3a364635f85ca9b1f0ed425f4d658096024a353c0a506f116c62d886a69a6f15ac69b4635852a0dd22dac5b50c6906de6b28636836b06d40db85689b1b0f3c6c5c49709e136266b68d879af61b126c2c56d0b05360e2b585989ac3358431b4d81859a35fe2c382eb1afb1acc313c6c30c4d16be35a85af0c8e0df26bdc5b70d62161a6bcc29706f935de16d83009aeb03dc1754d738ad6161a6b8c1af005935be2db86429adb15dc2cc4d6b8b6e190c1bf4d6986fe0c4c321862f8d8e18ba314c62906fe16bc3234d678d8a359636386249ac70b2c1754d1f8a1e0f5c68f45e782360c4a2d9c5b30bcd358636386b09abf16bc31983128ce31b1c33842c58d6e18a2159c2c5056602ca11ac28d04693576151818b0705356e14582369ab315dc1b283109aaf06b412982349aab0d2417f4d538c02354635f861c9a9f0d2c2c84d4d8d3a17820d8c0ab015e00b20d7c1af036215a26a5c06508620f826a4c43b0165351e068807380be01ca33bc6bf0ced035e06b82c68927124c2c84d4583ca131a6a1c05f01aa01ca6a0c3530b2134fe1a685909a7b0a3c11c4d3b8b0a12cc69cc6b30d071b0c3414d378b0a165c3588d358d8e1b12699c56f0b0d34c62b885869a5f0a7c29e4d2d85a20d641a04d2b83660a2c1054d29853e0922693c3d707e1) (q (ReplayFast.packedGroup 6 0xeb4091830f0616133e2c185610d61132e25284c081d3198c35d40e784e201542e685d31ad216946cf84cf0996039c07481f70ac23bf435885830de513be1fe86670c05000613e800089d713bc2b184ea990f00bc6c84c5398a604bc6434f1599ea0fac67d416182c2024a2a4c0a30a91171e0a585c69e27019460e4f119dbe1622787c56b0b293c3600f801109fa0f326c1c35f1b053c2e057801f08053c2631382e89e0f12642584eb99d7216222e3c08b0b8e0402782c6291aa10f6e02f8b82801b017c5984003801a000c1ed4f0380c2017c5a34f0180be2d7277fc34b057a0e8a5f8c06100be2fc277ec117022636a277dc3ed17293be628085909def1ed47334bf197b22fc4594806100be3bd60958b3897e301845ec805f16a92f665f8812f02622f625f8cbf1025a30aa596cb4302562cb2779c12d18b13bc61be8eef8c961b3a644c12f02622f825c0c06500c2017c62a8b81025e3222776c6eb0dc60f5c3734eeb80c6018416d832e9dd301940318ee7894a13b26b4c2710d31001600281f88cd305d40bb8d688ca3068413f81f88087010c0648072878f106c20283fd078e19443344dfd852237f2772c0a7014a14ca2a9c0e3029204ea2a7c54f0b16154a327c1571cc5148e32785229dc70f2c02884c49c87390c2c44ee182b2398a76fc6b30d0612c26a7c5a11a9d3b7624d84b09db70f0c2584de78b1e162c6f34e1582ce38540b24ed9894a12fa3c5c2c50cd61e2c1754ed78a12398624d8e6109e93b5616f810706093b4e28384a109e93b461b2837e9d9f013c04d4ecd8cd61a92765c49b09661ed63da86889d9301f4040850103d609a2763c1dd04c13b160ee83069d8733245e2824319b53b061238bb09d7f110c29c4ebd9a6a165a75dc4fd0b212fa65f88be9028a2e6275cc6b30c4e354275bc67b0c55099e1a5807d01020af41334eb5859603f41754eb380fa01fc0b4464f8c9e174a6f1cde31bc93ac66f18d509d5f0d9c69b4cad979609146564ead8d66189c6f24eab845e13da754c57d0bcd3a9e041807f08e139961a6819b1cc93a962d8853884cf13fc1334ea3845e0d1c27b8ea18d0e18f274fc49b09653a6e2b88e9a9d3b18e43184d5f9abe1b2a2dac5b506253a6e18985870b6b16d435e4e998ae20b441758e978d7e0c4a74ac57105a20d646b44e6580fa01fc0b341bb869639920dcc1b9037615a2749c09706a6025266bc27d02fe173a1b8c5730b2d0a1e6448cd719d20a1c1c583709d23011c0394e8f8a1e2ab2362c6c50d613a3624d8d3a9d1712dc744cd390b093a1e24d84b49d0b14ec741c5b10d713a067218d309cff12642508a1c9cfb16942dd4e7b80a600b273cc4ab1cef15fc2b44e7584de068c12082329ce703c40924431886e0f921d0c431074139c616d8351060139be12d80cd1ac939b62c781651cd712242364e69858a191a6c4c3671b11399e24c84b28d0319bc3404e65856a0e8a17fc1dd05fd398e076813e8f6314242cb47038e061ec21d0c3b907413986258866b0d2d397e27e85548f6b18b4174478b8aba12c2381c7030f151cde1af83448e071ed4359863908e61cdc3814e5d8b3e0b042a64e5b869207941834e598b3a164272bc2cb06ca0c4a3dacd730f6939561a485909ca70b6c181476986920c023a9c63b058a354227cc50909f11cde3da807700f20d1c6ef8345059a1d4c1ab835f0e6e1da419a83510b4239460cd839c9c9f163c2c6854a9c9b167c16083a29c9712a4253802c9c9301ec03c84f89c8f390424a4e458ade161c721cded06fd39060cc80b29c7f04341824e3d853e092a71dc61b049938e616683469c6f01ec03c8e2e9c6b1ad434b4e33856a0e6a718c6b50b0d38be24d84fa9c5b0a341bc4e2b87660f82714c0cf0cab013c04a46538b8a19521edc3db0ca601ba713c03700b202dc71386910bba170a713c14b01113896078813e9c47029c052852e9c4303d409f4e1f817600ec208808c9b3309040d18d989c3b013c6b244df891a164226cc4d909be15a270dc2b51ac90eee1dd85688bc30c340708dff0bc2047a1cbc3970722164270cc2db05fd385e2dc841f0c3938560258d649c270e342c84549802202522a3c5490a8e1642705c49909690966066804d04b23592307c1a30466183c0e843d9874a0f626a4c2951a91171e2ec85c69c0b0b341a04dbf829204026dcc42d07c136de05283749b6300ac1e64daf804e07ba0d7c1af03dd368e6e4806e875312442c84265875212c2130c2650b1e09826ccc26f1b6e08ca336c66d089135ee0658d649aa7009c079830103dd350e6e4806c8d3f0f9c03645d78062175c036460b848609bc03c869f0006182a363cda300d91b0e325837e876f0edc2b446c1809a097c6b246bf8c5e1892307c5ff0c1d1ade13886af817200e4123869e866318140fb43298652159419846ab80b6354a354c1791b5d182e137860a8d3f01d46dc469d80ea382a300c0750c011a6602d8d9883fb016c0fe46938ae235ea002c05d00091a460b78d428d1f0194702468b82de36c2342c2771b7d01be02b806e80db015c03641f780b607da046c075011908ce03c8232827701dc09d43db80ba0f6a044c07501110f6602e83d887bb01741ee41fb80b607ea090c0590241047e02c811e87fb01ec1fe408b80ea022a1ffc07b07fd19fe35b868e8ce7) (ReplayFast.packedGroup 6 0x167c2a841ab8366356a0b0c0f11bb1056e1a981218b3a0582036c1ab041500c629480b10a5500362d58602801715b424c8edf0b09000600582550002003403683eb0062123403085910cc6319a018c485091e0184018812102e631ba090c061185d00c62478061185e00c4051806100223a4c5d24031826202f4018814b0d3d01b6030805f00162d1a006c00b1e060954005806107da31b2005c25500160fac1f6800d1a2a123c000800b025a09541f58031001a03842428c97017a04840ad400b8002095400682570256002a006c06d00020a1c12b812d00be00345c94287800204ac12bc25500ca018c3738eed0de6117422f84eb0a0a1be40afcd870b2901b603682550002007c008843d02be04ac1e686e51dda110c25286ed1e1a16742aa8ee909820e542c8857f05ee0cf20afc28704aa095c12a83ed00be007c00883cd1646028c00885491aca066c280815e850f09541f68f0b1e0212241f6805f17223bec204845d0f11095e1f68f0083e7367c0fc415b82de03840ad85df0bee063c0a58bcc824302f409086c702b70a1c68b406d800203dc0368bf100be0954030815b16720fb42478ef282b701b4000812d07b501b603683da8243198c05780a3002211447498e5880db09541f6806d017a33fc2478c8e80db0004018806d04aa0fb40328f1519fe123c0ad800100c21b442dc85dd0b7609541f6803100c601546458c5919721a440b780e102420f441e981f30b49056e33185bf0bf20004030848d090a164412b8c2b18b605cc0c7814b02862e8c0ad8c2884af000436885b90bba09540708257191a0a1e0be845d0241095e00080e10b7217742dd803104aa018c02a868b0d2205bc1e8845d07a6169465d81f383e6187212ac00100c201941d48c55061604b412b8031091e33dc06086e107520c2c000806100ca315409680e104ae123c67b80c1091233e40be841f0baa0d5c0c085dd023e0c24143806500c632dc02f8055003a0a5c138861d00f201d46638bbf0442095411a45d580c2019462a8063196e01541948ce904fa0c343698d4c875300041858257091e0ea42ea812d0da21224096806500c601546608d1d19ce348413880c11b6605f470b43dd853e0e0a1d4c3a90726019424783dd0baf344c1f78d1c87bb02b4051801f00223c34163850107990ea61d48393015a028c00e819f092216441a98237043201940308c6b196a33445e7812d048a1b6a0afc0a3033e12440af85908753028c00880951cde35941a983a884af019464d830b07ba000405e803104ae1756032806118d5174e0708131017a175a1eec0010282052c0328549179d095e0b78256875f05bc05e825682b7006c0ad813e861f350c2fb42f9829602dc04541d3806e36fa01dcb5716b60fa45ac400183a63084032805f00022e3c005c05f171a017c005800d891e2d72005c3e90ba500060e9805f1706074c032805f171e000400584770302162c24a800d0b1602bc05183af08a100360e9805f00762c8a005c0011842074c0068591091a0be422e800a85f3018402f8b3d04bb0fa45a1400b9842074c000830f001a16442ce85a10f4e1e8c3b1856b0b0e1ae42d8879d0dae0004212817300aa1e2422186e70a72062c00540e79d0614e201dcc2103a6017c5c680b700ea000461081d3061e05cc781845d084a017c02a83a50076097410c8b7b04e21754073865b07b909761f4800d015e028c031805f17263254112400d80c2017c5a3845d015a017c00e82f9001a2cc4591821919262dec11b871704862dc2006c05f04ba003459842f988ba163c02f8b3116d2131c17c8c930e2e1ccc0e48798861f074c031805f16d9074e03280631c26330478c80351c260004032806103a60c3c247848d1e2602f40b98f1d181e31542c88f1b1e3e0d3c770800d04ae31ec0a28bbe9e3f006c00881109e3701840328c55017a3c6a78ec0bd091a0194030801b00223074635859105f2044478dc14104ad3c4e0328c9a861f3c641f78e13061d095e097869e83a7384c78d8f1303a606940d080ad00ca00746688cb504ae08da78dcc2100ca3c52370c5b900d9074e78c803507de384c000806500c2015400d801118d634740be848f193602f409786d100da16ec2df85ab0bf2063c0a0811105ca0bec19b86e7196a1b8408e81d307821692046c24701193b6627e8ed89e33308470980651a253c5e35c85889c270fb41f580011842018468a8c6708ba123c64b812f0dcd308600080611e2e115c70983ed17ca308422e848f0dce04bc5fa4e1380be115c59843dd87ba00240fa8122872b0e547094f1788ae3c4a77ec1a103ed36461178d2c9a37143c2684cbf81d20fc264ac54708a1324e00d8011069e0d4c0884b95834a1a62362ceb7096d198e05780a31e1a114232bc6c51ae50ebe05180111d26025c0b0c4ff0b210036051801102c1000602f8001001a12145ca400d801a00041d7865707d2017c22b8b8c8caf00042e9c05f17250ebe185800180ca018c03083af07de0fac2e98d1b197e31a42448c99017a04bc0b786f30dce15bc2c186b11a6a1be400085988ba701942428d20875f00341d7848508ae345403283ed1a250f9e64983ed19290ebe22b8d16875b0f9c2f1430f80ca3472185c06500be2e3a006cf13001a0fb461084851849002e266827f0b9e195c1ee800b075e))) (q (ReplayFast.packedGroup 6 0x49c19746298c520ba27c0c45f1f013ece7d989749caf15dc72b4ce586b228da671c35f06fd2de65bc8ce307d633927dfc13d1f763ef67a984709f7711ac2368403027a06c235fcdbf0d7e395a2dac56b0b6a35ca7cdc22f1f353ee62bf8faf0ad13ea61af8fa89f6f0ecc7d84fb5845e27627d9c22f1631040e2608567094e12a4182810300593ec616e82df00593eae1a883c91f553ebe17082e300593eb6299854e9f5704347d14fa986ce27ba7d3c37506553e961af85991be20d127d1ced5060a0b740164d899b12264a7d0c10d060d3e7e2218d269f3b0d7c1a040ef81de15a250bc56b142d3e6e6f2835f19693e667568d729f2f0d7c54f4f958ada2baa7c9c35f1a6d3e462848f8f86ca34da632c6c918c71a0c76e46c58d8a0ba259ecc65167a0fb46314f8d9476278c08d881c9f1727ac412811b14b53e2624d8eda9f0f15ac2b78af49f0b15ac2b88a349f07033c70e4f818ae62ba27bfc3f909f50dde05283769efb259c0e489d29ef706fc1104f7987660f8a7bbc49b09e93dd61148e9104453dce79d85829ee30cec7264f6f8b42140c72a455196ae07b41ab85509edb072463dcc7b0aba3af27b5c36506f92dee2838b7a9ed325c40e489dc98b31a0c62c461b8c36093a50bc5750aee285a660ceef0b2d1b0e1b286c3198116de23b85b69ecf167c15983a2850f12ac1434ebd9d7a12ca709c59f1c251ed63da8e869ecb19ac1628f6185de0ba407b855d1ec2116278bc29109d53af633d8f168d431a842c44d39818e14dc13a8d92899f15c426746a19a723a7a2fecebd0d4117462e885fd08f93b7e0e48ede9ec704e40b24f61877e12d259ccb391ebf126c27b461b8c361a22765c1c91d953d7614f8d2f1eba0df22f2c6270bc93d762d886489eb7079426141ed8a123a12084c10903da0c120b4cd7b009e05a27acc50919813d5e2b98a8a9eab0a7c29d466f8cde1a827a9c43308053d467938e831b093c8e09c8f229e9f12942614f4d89fa132a7a5c4fd098d35ee0b28d7b02d13d2628485389e8f01241124f45894a39da7a1c1e7098d3d062bb85969e7f128428b84f68dc700043714f3d87c213aa79dc56b0ae215b45154f39895207642624f3788663cb279ac4a10a0e13da799c4ed09ce08142974f318ae215bc4f34f2f853e0df20c7c1011b42063a796c3b508053c3e2848f0e9927324c2014dbb80b236ea795c197073d3ca62bf8207094a13a26bac55f1ae93bc677885969d4b1ae42218ea49d0b3a146b94f278a1e14e2792c4ed09d210e41f040e781ce35ca6bacd7508b1347e2218d1e9e4706040b24f21877a12fa78fc00b12c53c7623988f09e370f5c3694f09839215ac7844d539aa60bba784cd731a761acc2ae8f089e33222478ac47313613c4e48d8eb50fd93c3650e8eb5109d3c2e282854c9e0709046df4f01809603340494eff877e116277dc0f71ac53bce25481d909812b16470847315893bb62508e929c0338047434ee981ee1162442c9ad08e62212770c05300a21162649c4fd1925366e28b8db91b360dc276fc2c51b7d16be2d785849d133a2476e4ec99b72366c75bc5170ae61652267c2cb099d032e06580929d270f5c74985869d5f19bc3584e938d7219f42684e5b893215b469d457b859615ec2b04e3b8586155270bc4a10a2e2dea709c2c10735380675b82ee9bd315fc1974d8f8afe363a6ecc2c31c0136266c489989baf013404d4dcd839236fe16582e89b73128428b84f49b6710a46c94d9f852e098a6c7c20709d9362628b8990812b033c04a4d87896234e46b94d7d8ade29826b3c42b08051b0e36186ce9ab707841314b6986962da26a9cd7d0b11350e2c18d730ade15c450c4d21831233da68dc3390651345e1ac8e809a2700043c34cf980021e0a3b0c0010ec133de1b28e8099d300043bf4ce7852e0e0a66bcdd70b0d331e15c826a998315dc1b28596997713ac1038980996f081c2754cb5836e381264dc35f1ae635847024c959b9a3542649c3bd1b1d2c8e6148b230d9532366b385969917143c69b4c7b9bd21622637c6b50b11316e34a8c598d4614e23b1c2b50ec530a62b9850f0b293086539850f14d9303e16282ee9543142428b8aa0979b142428b89d0977f167424a4b919c7206dc6f24b7b87ae13425b8c50902bd2db66b985830ade270a5b4c2b504d50c2e1858aa696b302b40164b578a1234da59cc6870d9a165a591c6b51ae52a7e28783708f4f0d7c6ea479d80021cba3ccc1e1098d1e262b58d3a8ec70784135473380021bfa38bce3509f11c062848eae8df737c42cb46e78ad615c44c346e18aee362236bc0eb1aa51b4e2b98d1a878f0e9c1e3460b80b6335a2f0c17b0bc10ea605c860a83a710f41d4408d81c6074a01cc03901190be601b82f88da3167c77f46c786ca35b234fc33b1cb51a461468d568d170d3c764452980ea01e438286fb0a521c02331c04d03dd196e20185df876a11622eec21f0a9d000e26680028baf01dc03c8e388bab029405382370056100a2ddc4371c55154614b839e8a930724126452b81ee0bba294ce37039238ec34d448d8ace13b2002c53d1d061622001c0030009117e2bc856f0aea2c4a1edce670966126c56443a987da175a1cac30b154a141c555430b8a1e142454f42f7834209f40fb4287895a00b20afc56b02bd095e1d98db884ab) (q (ReplayFast.packedGroup 6 0xea609f8325802a106a190cbeb17da0fb459342bb85a20d0a11bc2c90685060e0c08b28823f2fc436c409d80a600b41e49046801306042d0903301a60024094812706720b8c01383a307320d241a58325064215a404e8222813f01e403b8ba6813b12ec82340098302168481980d50192115c7e684950b76034c1bd811f042e087411b85dd0752002460584f3189d002604e818300b609c400482bb013e307a15dc14b09e61adc61e409f98462ffc20e869c801309c402d80750a5a13342138d69013e1a740048c3905762ff2296c27100b614b40a584f30d6e30da296cbfb1836108434e4183830614b460084f3188114b613a807500ba109c34e809f193d060e62284f31805027e13a809e813b13ac0b78949013a31ac0c18c42813b05bc04e8c390a5a2f824a4c16f013a30f45f3852d82961aba0c1c4cd0a6e239c0c18858875313ac5dc8baf179e2e6c5e88bd30a6e133442c812b174908de0c085a12066047c19c80c908ae3f3406980a7014a08dc1bc83a889e7038415d43a9809208741cf90490b1e0ea409f841b80520f3211bd03308ae08da1d4c4cb0a590aee0b7812b029600dc6d08192823f012481980d50192034c2d08181092a16ec22b811f046f029c32d8470823f06042d083a30696163c1cc8fcd014a0dec09f8469004e00a406f80f506f208dc1e683091e8a3b9412a811f00ea0ea402c816f057630246038c131822305c121841b1a710aee09582ba875325240a58c4d18ae312462f84f3075125265f08bdf17ae2f545f384090a6e090c4a442bb8576052c3e687d90fa21f7468f87d4823f2e8c0b78b991bde047a5ccc12b1731414e28084be81e303c409343bd877a11c42368f370985414627e8e5ca09f016402d8314a09b0984825c0430441365e27f8d96a093167c6a382a9073e163c2aa504780a607ba822c47708d5410e2c784c08cf3043473845958ada145c2ca43bd88da11c41de8f5288fb11f409d85eb0cf13b3622183c30a723b3425850419a6e3dc4742503f845e3d7a81ec4050a713dc61ab8f70a07708b47024cbf997e160a817c349205d40e61038222a06f18b46f250358582167c7a685550a9a131c21785331dca0a4c1129033809201ca818c29501b1371e54f8dc71ccd35de19a8d76a05f0cd470c502d818e107c6ca5009893619ec34390090965316e62d84f48d7f15dc35f502b899a33ea6afc5771abe35b22e5c0570b9540a6071816d0275407e80f86449ef70a5c7bd4d818ade36021adc35b06f940161ab9004a04f04e480d502586b2406a811c1bf044940861af8656a03f18e480d501d85963fda80dc2cd0685406609c8ddea02f0fac68a5015869a04fa809c53b1d073a0c2c2501182560dfa5aec12d02562d72807c5670ac60cba806c2cd0ac139f631382cd1aea158201ac0351cfa01ba805c2d106b20c42804cf5f037e08b4131500789fe167c15e854ca00b019403180610afe3f9c2b383329dd715fc7754f71852e0e6a6cec1b9047918260d0860905ed1d8e1a587629a9b0d247b8410986a20422355c5a11b3900e605c803883b714040ed46a980b23532334c16d0cd108c611886aa8b8f01dc35443ad817a0eb215dc0370b8d0ab615d82ad0165400e25583e0a00303f46a84fff808a01ca17fc34f05fd3ff61a7859081b303646ee4ffb89fa13027fcc2cd1fef03f46bf4ff5913a3fce2398a0882b313f40ac835103ca13042b38e3e9fe30d7c7784fef8b1a1552158c2b10a4e153a0acc4fd02b23f2e1a98e589f2b12947a1c57f040e3c92649c4a7079212fa5acc34d0336393259bcfc908e1056627e8ef302b206c45ac8ed90792167459b855496b306c40ac84fd1de616742a68555089a324c25f84a708b214cc08280a916b1324e0ac84fd0b3a15541e481b11de62cde2428fba843304c40958b36836313f41e58f4282b313f40ac84cb0432083410d81d9037e0b0c76c8e1d07960f2425282c1052e115c792857f1f9505661418159036212a625481d903fe0b840de41b189fa0b0415881591f2a0f2c1e48feb1f7e06c464985331c9e3fb6242846a9fd713f472c4f95898e12fc10682191f293fa6194820d09820cb62b385630659056627e8fe903ce076472c8feb097e129c22c81050362324c0ac4feb9fd20f2410d82190586079c0ec81bf05820a5c22b8d651f973f2c2448fba9fd30ac416182c109fa131c26083cb0952082c19e8073044d3f2e0b18e731f953e062b58f809fb713842b44fcd869a066c0b54fcb82c62ca409c8fcd1fb6218c3f98fcb10113f6e6b986b30d7a3f6c3258df29fcf15fc2764fe58f3a33e40008de30e893eae1e58faa83b712a40ed84c09f4f0a2c77a84e89f2b159c2b18fa69deb149c11e4ce599ca29f222fc45f1f293aae28b84a11d5532361af8c8d1bc92f661178736849308bc1244b5599522f141228cc896532f645aa8ef516510566238815908b136866d081009fc70f5c57b4ec187921162661c2411c0932866618ec119413f86772854e9f93020c7e44fdf8b1a15327eec35f06853f6e31c86271bbe37944bb4fd9845e13ea7ebcd4b09d53f5609e846c85070a0c11c4fd381ee354a7e8c22f0681329e25085171d452eee66a8bbb048e329a7e7c1ad04753f3643088070fe23f2e1178b909f930ed40164fc7852a0de27e2c28d04793f0e7da890a9f83) (ReplayFast.packedGroup 6 0x134a61fc28f04c1308e2848c591db92e7e2d08e548bfb17f429c460d80f218325a5cc2316962e7a2f2c11b0bc92dae63f8c3f025e2daa620c47708d9300e1ab8c02987b0b443564c3983921a0c3138f60986f15747bf42b38566167c5d44543857e0e8a2a0c5430a821642619c2cd0d8930c62d0833c984b01947db4c23810a2d2c6188247188d307e2848f5e983b0d641b38a469837059c0258164982f08bc79a4c1389ee3a841a041eb9c9607ac5ef4c11869e07ac7d14095809602522f2c0fd026617946b143bb87760f8a002c4430009186e30d84b2981b13fc0ef8cc698170d640c48e809813167c27f82bd0aa9301e1a4902f00a235da601c22d068130060c48e4297ff0d4c0b24bfd8b1204cc2d986ba867f332419f8c7c97f70d3c0ee831a975b00a400c81108a8b15145dc8bad04822ed25fcc8f301fa27725f7c58b0b1e0e6a5f6c34d02d5135e1eb84d697d716841a68e5097d30af41cd4be789fe11425b7c27716dd2f9609c833f08e20fe46cd4be39c1e0ba25f0c5070a712f7e28084c497bb0d4471f4bd78a123afa5e9c0c31b2516d61b382d1023616d25e8c22f029507a60f4810f06092f3e0678092975f159c2b1832a975714040f084ca969f107c0bf861c9017202c1b38b4e97530d341cf45458a8a33141228ca48a8b091c1218ca285130a242a282c6973b0d246bb42a784de0a9a037c3ed00dd139606d8b9c89bb137427285689743136c7ed442188420a042e74b9d851237721ecc3e907b12e6606085ca81e703cc2b44b9580f209e42e743b7876e39ea037c0c100dd0a9e12082a696df01e45ca47538ea6406a047c353011e05aa161c2c30aaa03541154b6189fe0ae42ec40b7816e2fa25afc35f14d12d4e511835914d52d461af836713d1243e5a8890f06ce24ca5a8c35f06b224825a7c80b06b220aa405c80b10352d367d48ce496972d2c122824117412d2e5ce824318652d266298b7e968b030c6cc46a980f21aa2405c35f1015178609685e0968703547ff46c383121b0a5a0c5751ead2cd64f9847311252cce1f683e917192cbe1038228965707942654b279a6235846964b2583ca3d323b1c5010ec51b1e1a8810d1d6506360c686c68d5309e43544b21848a090c5fc4b1f8426098258ec5650ace139a3e8cc85025e3142320c12d181917de27e90348a6717dc2998b1d04822c82299c243048a2d82246c565091902a605480ab0a6518860128013079917e61a58e328bef2c7c5af824716dd17d610382b909fe0894021826b04c216342aa854d01aa3bd400b80728be70d2476a45eb8ade3a222f1c13f08e117661a781dd04c50b3e1af8cc119c503ee16780fb05d506562ba811b06ca0df40ca86468b930d7c80f8ce28abf034474841a78342069c174442b819e10ac2284553900e072442940d98a4e0362199c57f066513ce166822f068d133665e8c5d061a33b2260c507207a3b4a240c3591a5a0df41168d9e88d33a24225c3bf1cf9112673184708837005c6d8438d817e178a176cee905d90c860f0831d8a0213020c7c4430a79060e05f80c3018e2d6a070c0e102de063a0a5c36705a20d0205bc14b016e060a18dc3371c31052e0a581828007109c001430f816a01ba147c28f04790be621683e4852b34b41ac8dea84330ce481c41958c6619cc18981918abe11920c6ceef1da1060e5d58143175102de0a48c72811b052c0a48c7481173a0c29e400988ae0022044c2950a5d01fe0c885f90c4100de1a681668013060c04680b70012053c1bd84f3031a01d404484850b7600dc0788129032a2d445a68b5300ba107418c831d169e2d2c0b8827d1ad500de05b808503020dec5a18b3f1652107401b817102da2cec599838900fe037410c84691682102417c85c90c82112422580010a6e35245a44037806e02dc0c885f50bd617140458409168211a42a98b328113060c04680b70012053c01b837b09e606340c080750b42125412b87d1168a2cfc594817300ba10940c885f50be6171430e808908d608fc215838d043209cc1218b3b166a38b418d8b98832b05b40c885f50bd640a2046c0b70012053c0428fcd030600dc1bd84f3031a06542fb85d90202023406f8127027e2cca0c6c37b016e060c01b814f02620c3c0ca4183816e00240a7848103062c942d08181092a16ec0c6816d02de0c84078841b17c1063601785a1030212542dd80b706f606442fa85eb031a133407881270642037c09d418d86f60632592c0b700122cc20c1c5a10302125423b80851f9a0dec3e688b5117e2cac5938b250306046c19c8892964f02dc0788127164e037c0b681910bea17ac09d4b2b816e00bc59781710cae2302240c485090205b40b98bcf01e22fba240c0b70012053c0428fcd09022cac017837b165f06446d185f6965712145978257116a2cac22e8b250fa303c42364481887a02dc00480851f9a053c1bd83bf17a203c42428bd3179e06443e885f3164a2cbc33b842508ba120446b856b0b0e1ae433083f68fa303c45d787d117ab04bc5f24baf81e2095c5d78be497a703c412b8b2b17ba00bc1d74bd1890a11b25e7c17302de2f8a5d7cc2508ba30725d3c24304de0a925ccc1b90469064e1878192871b0e342a380db08a125262158f2c8d6f0fe423545dd89fe24fc0438a848a5b021c3f844cd825e322420dc3ed17b9)))) (q (q (ReplayFast.packedGroup 6 0x31e46d287330dc606245b58c2b19061d141868e8098f31e746228cf918a731e407b80011b021dda622cb7f077e33e40008761014606040cf8c830e8a3694622879c96ff1d846298b7f030233e4641c06100c60ca41ab80011c8a1dda5a4c06100be2d22629cb7f0dc60604000874519f21d843bb811b1d292dfe030805f18f2115c5bf8c530dc531e6030805f16521b8a622c5710b0e1acc313806300be0b2c1748f7b19ad1a0624c83d709621a043694b9389fe3ff2266c35700c6018426647498ade15c43a44b8f83a62e4c80b8d1c9667311c68841d383a62ccc5c74bb98316335c05f81368d7f046c35f44f589ea14e25dbc28b04c502ee05d8bc3018e2eda05dc0b9017633625bec0771b7505166418bb9028a31e24dec56f13791aa60bd86a88467161435986952026090427b41a5834a09dc11946418c822df2360c34f1d89194e360816a851304b462240b58512194c70f4003816a000a27ac40509e9331675685828fcf361471a8f348fcb1fbc3f987eb0fce347c3f24cc1921a241448488ff1a3e24022f2c9370fc6244447e85e510d92c865908b9a988f31346234cbb866e39c265cc33b16b132962b2856709d1328e0df8de4990f321c22c8353069e22341a588b111ae03dc6a8862519460d7c47b4ca39ba634d480d813908da23dc23b8c9f8aea1662643c353069e22341a588b111ae321c4508359059a115c3ed8ea90c6218e480d81390cb711c423684330cb5321e1a98c8700520ed42f14c8786a623bc1a983bf069e223446b834b11ee15d464388e917560f3447080151dc2178c2fa83f91dae23ca643c4a1059a22c447b835f0a2e304c2cb8be58d9218e45f289ce83b716342c782b90a9a0d4c2c6858f03c2076c3cc463786b218dc6174c85a03e0dfa63fc1e105723d2c2a681db83b6397c7148c3e98eb01f4130460d8c1a0dfa0eac1d503be00b25fecbfd11660d9c4484c4386ae1d4a5fccbf910c930be1ac82ba97fb0d7c1ac88a2974f2fd45ae8c2e96db33ac66a853719dd2d4e2b98517059d2d466ef8df11ad92866192845893b70c942f149d98286338a4ebcb5116a5273e1af901a851f15946ce41b98ace15940dc828b051e13a24e3c3671ad911a624d8468937b15c42b58a189363285c2be8a36934715cc621499381722e9a444c34d1e550f660bc813a861f009c4444289883a0f620f4c34f03d1036e06d8288857b0af46cb402f805e0c3a04fc075013d040e1a8810293030b8c2b449078ade3a4a444c0151f7d1b5e00a86d688bf15ac22f48038766116239dc0511ae11ce602783b50799158e2b1856707751ad60858105050d190e671860d9bda35ca291c29b0a2214ea24fc5051e51122e21e853c88c313fc6a0438186b207f21a2c3571d510b5e08d8bfc85430d3415f81970745001600289d883fb0b4475441158aea0d7c6f98eef0b31001600289da80d303dc7b1400580d211dc0af8657022a00120e7c33917d500164d884610009045623089d70a1e14542898537139e0d7c4c9829706ae01a423089d70e76045448382a106d60d9c4c081fd0672081c1cc848b197104562d0835706960e7c0cd8f1880d311844eb873900d216844ec899313b6045414f829b054611b46b981390d661af41af86390c9634dc32b8343068a0dfc28982d702e6183208ac11500d2276c4ec856b0b42264c0e783811c62191a0e7c11500d2276c4ec856b0b42264c23089d70e721cec1be88030c8e190c0c581850d6a34d469985970b32144c28a85d0800b275c00289a2822b01a42d0899306be276a035c3e916d901a64ed89d90ad6200c63a846113ae1ce439d81cf1ae61acc35c86b10d06199433085b10ce214f429c85130a2a148c4e389b1134626f41e18edb1d160fdc2ad849d093e01a4035811508c611ec34e846b07f2105a2fdc2071a35148e4ec880313b611844eb8c751ea2273c6b986b90b6214e42828f29130216d44de41cf93b611844eb89d918ea15ac2c386b90b6231fc63a8803039e26c42398d411111073e4ed89d90ad6161c35c85b1190a11844eb89d90ad6161c35c85b10a02271c29c85130a7a0a8c14d823f13621ac433886610d661a0c39c873b1346148c4de83c31db612dc1e883f70ab6127c0348115039e118c2fd847b0c39321623089d718ff34bc4834c7588c231d44eb4115823204546d44c759346110c4d8452393b2268c28089c713620f0c65f44619006148c230899298e713fc6a7446188c22762291c523139e27644ed89b1134635cc78c86b302b21a0c4e38c6b89323b6a291c4c913b2276c1af85350e721cec2b586571a6e161c21486bd0c96390c6f9818b030a09d429144619e3211841a68e5888c3268c23084fd138e26c44ed8c6b0d663c54341863911123b6c2ae846d02720d0c7ee835713260b046f34c6b9ae6276a62fc1891a6637b46714461890a1674230854b13b211dc282815f13b52db624c84d088c311dc4ec89b109fa271c4d189db137a15d41e18b6d02be361c35885050ab612643388463139e200c230811b079e32ea62cc50106960ad46ad4be98696167c5f44b3785c204fc59b4c578ada002c1df8d85189f1acc73e86b0978f072477b424399962f1c1218cdc989b3134587851716293136284850f1619311e5898b1b0a0e2c623e8c7d116f9311603a8057016a321a621c4a10a2e) (q (ReplayFast.packedGroup 6 0x325407e880c846f04e4620406580c2019411b82bb0c1a1a4e1b38b6b0f29183615d89a90f2a3db435889410c5e0ad43e6883b06ae2a0a15dca0113fa0aec1ab89791e12244415a87cc8577280469b850913f508de1a68a9d13ee267c1b38693192a04e407b8a8480cb018433580650f2a1acc31c823705a20aec09c842b0c19171e06185c68c1b15c44d48a471afe3db474080f7128206045ff42378f2a1acc31c8a0112f218347848c952036060448880f702722ffa030c23700c2248c1b38b6f918211cc54345f3837e38bc2f983f90bc5248e49185710b062dae32b86b3169311dc31c8b37857604e4236492390761e54358862f150508de59a8061846e248c2b8810d06a2160c35986b10c7218bc0308ddf02722a160cd816480c320ec0308a8383fa2a4a491c237021a0d4433585710b061acc31c82bb027205940c08d17148e10ae6208656846f27f411b842b00c30d5c030442b9402195c23b810d1f9a10ac35542378cd628046b986bd0c961acc31c89e3021a0d443068df303020a7c0b28911027208dc64148bd856a412c5b447cd8b42066c5d447a386ce0b442b58f8f1a62345c35986b10d7a1b840b986390c5e192c214814b062237cc0618b6e8f3b1b243d847958b0a35cc2b88a008f070a7c7b5460d940227fc30689e28cd719ac60e89e2875f00cc1d7466b86b20d7c50044b5893618ec31e866b0c321a1c25a8549081a13ea3bbc47315091da62398a7e8ebb16ec275475b8932315a3a8c7cd08e620b23a6c3811a5a24dc1178a8c8e8b25e4488874503923ab2386c70d11791d260948c5c8e8b27fc69989f48e7f203480089788e7706241ee472f86fa381414b822d20991c761178e2e828b0a7c0a242b785560adc059470d88e62a0a37fca8508e622fa37ec8a50de711cc51c401d99f62f146808cff18ba007467a46ed814e067a204cba3186a091462444058dda1bcc204840517791bce678841117811bb65e18cfd081a33ca215c42b08d51bae1df8d75099d1ba621784508d431a8400246d58daa269a032ca9b153228f44fb8065133d1b6e11386db04451b8e113822300921b6e06980728db3043465d46d5839224fa35acd47008605aa12dc04304b6089216ac2bf05a9026606680988003000439d41d58002075234fc0010d691a260008b368cd3000481846538002376230dc001182107ae00081ea8bd30004723428780020a1a159c001056517960008db4876f00041db44e580021392266c0011f710e960008e4a85ab0004701409d8002027206cc00101b10ab600082ac8207000408142d380023f2213fc0011f61061e0008faa829f00047d7413580023d9a08fc0011c8103ce0008d4881670004059402d800200b205ac6950d1902be81b8688815b062407e8f0481470b4461783591d3619a41bf80e5028e04ec2f48474811b18e4813816480cb0d642b882cd1afe1a4c2d78e8101ee04e414f818117fe24e2031c49b1d45017e19d8349056a077402f406186762faa02fc6c10456372c1d1405587963b8c22c404b81363b3c0258458806b248c3f185e5031221b200ec45d0169006e7528582802303cc093400389422dea000c01d00060d3405185a1033616440088001021a194c183400180220074001819b19f20004629872e8023007419d879d00020ce43a282cb19f215c43c18003069a16842c8819b002235fc07b8e6f02d5000e032803500c2017c031801d0f06004400d800302221b8c5f8838b06521d2416080550eb5019601a8d130f060a5c0f68ce880bf1b6401a801d06721d2400080030e8a015600086ff203a1e7201ac0110036000c08880a30f06007415a80930de61c74386873f01fa01545cd40038f060074030833b00062e7401a86f30f461d745f8811b0716133463040358f06007419d834900060c1c03180650ed2123471081bf0d3e2e743a48035071633b4266874d1bc21d4201ac783003a0ad414b8bf1023e1b6c37486eb0932186c046814f17e9000e00e833b0f060b0405780ad006a3bac2988d03006a007403180611a360cec3c1838b06ae3bac00880a30f06007415a809305821bb402f813500022e045e28003170504d6031806100be2daa001c27f000500d6008801d0676028c3c182b50126018401a86f30e3a1c343d1875d02362e8c02ac0870f2900d63a485870d621aec31785b30dfa1b6400080f7003a0cec1a48055006a1bfa02ac001030204cc08d8776806b00742d0800101ee01545c0839d08ae0d5c36a877716923aa408d83a505aa0b4c0998135030e00d23c1c783003a018c02f8225045206fc19c8fe48f0f167c72f4783803a018c02f833b04511be62d0834d1b851bb637986ed0df2322c375477f822e05fc74d477d86f22fba3b0c3eb19310c36043824e803f141c7aa401d8002007463c877d061a000419b874500021e0c3b087871f1e145c3bf401d80021b8c3ce8cc701fa1bfc0008783003e004400e8fbb00021d8423b90210f0d332e2808d40998f000463c877d0f0615b42c386b30c4e35443ce4c7998f233e2641c1dd17b931e6000878700c60194275850500021d847c78d37200a1d12622c4071cc130ae0c482d697270d4c13146e58ada141c80946d98dca11cc36c4b7f82ca1d1e09c8c2e8dfb1bf423987468e6716745c9430d8ec2018c030805f000233e45bf83bf188a) (ReplayFast.packedGroup 6 0x20ac3b98c3d14c1344e53b86bd0c961ac43178d131265243e6b986b30d2a2d5c28489d7207e243a4acc959123517766b986b11a6a15ac3d185dc895b125c25584ad096219ac77f47478e8e05a261ec2d1187a11540d0495993d60a7c6f9493392661fcc1c089589a270a7c1ac837c99fb0d7c5ab41918236064475445dd93ae17723c1ccfd08e6227443988ad0f0623c267eca4f15a6251c3c18a0899f30f7448d4c2f981230bc1ac8d17028e21c40fe87c88d7f121435f4889814a0de44444cf799b226e266ec0f90341128e66e88ce834318bc08d8ea9062a068413e81f90c06169425184530ac133ce40b8de3100933c608d8e5699d711cc4214ce986760d240ee82b505fe06e41314ce5913e23b443a8d91115d33762398ab295872b0c23988de99b3116407b8eb08b0f379431686bd0b0e15c42b68a1a981b0d4c0488c0c976f2edc1124cd7800a26344808d9112f91e562508ea286ab0d5475d42939822288a036c2c1045608a4036829305221e5266ace211cc60c02663c84707022af265accb5130d065e05280a7032e0de41594cbb97a2293a65ac9210392288a64cca4b08e622a263fc34f09fe2d840ee82b91a562ef664c826a8f332b2450389451812293232ac4ff0572076c3cc81e10caa09aa3eacbbd0fa9307644d8473140d257627f8c7e923b3c3c35b84f88287345c0a190248e131b8c7a7470788e6210c6908ad687f7294423988ae876324744f68983106228d2100c201037a34f460e823886db2c0450f895d1812299a0e0ccb91f0a32d426482cb1d62378c65d8587007a06fc38488ed10ea1c1c46487d911ea1ac435d8f4f038203e431788d5077e3aa408d836d062a07e430185a509460f4422983fb0761330e70e80a5019a0de43e64cbb8ae211cc80e88429973282c239889e996b26cc239888a85bb0f2416e866a921300144848bd113bd30fe63c833d187e08041114c9980860892641cac708e6238a63cc33d18af010c1154c53941e11cc45149e9922e2874511856b0b0e1acc35e86390c962fa4086835113d2288c4eb837f1e462f62624c473149520f641e87d2986b15c480e883d88e620f2042c89908e6281201bc139010a00da60ec0b11e79095e2a6820d0a96095c2754bff86ca3e3c5ff8656982329ac5828961181308bc5934be997d2288a5ffc51f1a621af43258f8f085233dc7b5817317a52fd61bc8bf1814a08147ba4be993d225fc418891681b303641cc4bdb897615a25e1c04d00a205aa5e0c4a51dce0ecc7924b3787922cda468cab508e623425dec473107d2ebe2d08d3e97470d5c5f5431b83ca0c6a5c0c33916f70ad437c4b6b8a02353a5a4c1e703b200b259bc4a507961332376c6ed09292afe1a88e58950b10ec0cf8494950713f46498f949503266c239887e8cab38a432a80cd1fc108262bf8527041213a21c4c59f06ae0e247858d36948f0f2c1d24935a00e30243348be88f0f0b043c34923910e11cc4d748319ae61af432586b30c720d7c7cc8cc31be520be46d8473157d10ce23684330891203660d8d65006d1e562cf8bef0a990ea622c83a908d91dfe2c78fee8e8b011422c43198b1e3f7a075c2db0632049c07583008cd7043c33546e189d613a421b90028dab113c22680b28a9f153c15482248d7f359c235405380a63d1a35bc4770d6d1a4e19a86788bf717ec5d780108cd7041c0164637833a0ce415f83988be737947348df28803120c23586ab0802359a2f2c105005906be77081ae8bbb29943d88a6a8b8f26047e0448b8ad61be45f5829706ae160c32b86b908ee16c424586aa8a8706742a14547950211cc45d44cf86ae1f3222dc86d08e624d2070c12b01c10186030808d13fe019422d82d115620d9c2bb8a9b18e620e449f8a910236133c4d38e971b99133e45f8c73127e2e7c2ee8aa9045e052c31e86190d0e17cc126445b80ca01842cf808d13fe2ac41b38a9b1972269c5548461127e37341178cb480cb0234558845b00c202345588a9b13fe01944d3859d148a20e423086d50d7e2a42032c08d1562019422dc637117d01960468ab1148a0dcc032408d811a2dbc59a8d7302270aec358408d8b8e01842a3808d0d2635cc358862f0d6615c40a086571a6e10a416883130bca32e40898835105e1fe424d845b099d044e0be86390b6a044c4ce847d2035179641885b5151102363358357069a20ec0cd8cb913522a4c168811b1d523a6431880f70119151e2e38061140219ac1ab834d13f6167c32b8d3708ee141428b86ab13f2113c23585910a8e352c2f28f171bcd1a4e1ab866b85821f322e3c6930cd61d142e3881d0b6a28ea2e3c14105a234c43708f8f0b8e3a6c359877f085216d4089863908fa3f723a2c83b05a23a6c08d8a928b8f0b4469886e11f1e190c74d86b30d7a10a431c864b02963f746f9826f0b8d1a4e03089f70d26056c3a2469393c6280408684592042190c23b818108d625245df4647845e2ce2306c11b05a20d9c3068ea88c6f27fc522818d031220e2030c06113fe18dc55842bb86ce34d46e982bb1ad918de168836710722a44754811b0c1b18c45a48d5e857711dc59b418d831a08dc31b40659072043422c835113fe0d9c35a8a91025207f408d863317b62cec323813119c50186032806105760b443498571118226a46bf80fd10750aee50089791126))) (q (ReplayFast.packedGroup 6 0x1274098812d1b52390c0bf846283832dfc0c08d1682fb00142c486b30c4e1a0c75882eb143a157476d8a08823f299456e8a1d109e046c72b8b0480bf03dc00880050b121ac43178f6d18f60734173805f125a1fb448d895306b23aa202fc1bf00220cf404d805f06a63acc0898c8f091e122408f81291a02106462e817d00b23e2c19e8cff0b121af432583831c860a5c1398c7901762f142098600822705040c0816b02ca010c7398b83075e317204dc01102260d1c04d814d8b3a0d5204dc011022607041a3809b094a0cf42c486b90b62053465c8b3502a214a419788908a5311cc07e880e865f21ac44a8253888634ba0a8cd53182a06fc22b84c2829b1624358862f0d66189c2b882cb1b7e3ac40df80f708b23b3c3718bc503e206ac0a8831516aa1f2408d887081371b9c2c186bd0c960cbc19e809b182a053443e84731315053635e864b04a611cc0a689b307ba23fa04dc33d08ae3d3c67a81e701362f1420a8200868f070408984c9068e162435986830a522cd40428f6d1f12244a294c4e31bc63ac42b885890d6230d4294434780221b9c2c186b30d0607041a38b350bbb25fc7c4897a868f004408981c10dce160c35986830bba0d1c4cf45dd950217647c480f71102262c3fd8c2b135514a601e862f0596413c3e988cf0a523372271c5890d66189c341849b0dd63b72197c977130623e43fa873b10f50a3e380899884a721f44458f91111d07060088113067a00140e08589051e1acc7a681b10c4e06fc04d82531b7e2f1444e808714110a3e2c486b30c4e0a3a0e0c1130a8e004400285890d66189c14786bd0c961e0c0e0428f84a63db478688dc84a73c4c4394113847e004419e81130a6a13fc15c859d0aaa153466d84df091e12142278c3f04a6323c6808e911eea332406181731706138c03c826f00ae376c67d4113865e2eac2ee811317561ba44eb885516ae1c1a089c0110a9e0a3c08989211439136607e88d3070222b2089c459077e0a3c4de85890d6218bc3598683096e0b9c26c8113102917760088bab0bba0012197c0f71d72004407b854f175616243598683065e01922a7ceb900090cbe197854e8dd31624360c6b30d0617622eec6e70b061acc34188850bb33bfc76e454f939a25fc4e48f91131d13664de8ff711a622744568cf111e110ce67a8cfb07d233fa197cf89040326cc4c5897b1f2226da011c33b0d82043c15a82010516008a0c3c6c7030d0cae239889c85ff34345c583eb1a110aae42084730fad0a3e43188f11462302c53b420185fe0774110804300e63b1c052828e83d311242018e63086502562c585d880bf081415582228023004404a8ce90b16017a04ac011069e077404a84ff05722edc021826a812b00441008da517f62eac046809505fe06e40118297137a160c2e386bd0c960cbc08984ac812b00445fd8bab03ba0d3c100832b060a07a46d2808d09b20254273cd4b08910256275828b0426085c7638095171d1366711807309b21ba45c74201802207745d5841b04022d8415c828b1dea153a100c011040200445d58621077e2fec046834f03ba3b5426487a317ba06e427385050bb9139e2b3856509d2139c1098c2501223b1a2eec5890d661a0c2ee880b1dba275c69b8b089017238c51645dd937a006c4058edd158e1774502480b937a2b4c0898a088f47178c2f5c3b508ae3d4c1d4432b85e21162100c4570d81008e0ee8c571d8d004600881e50996163c2528f5b00433b541e483cb0402008c010420184fe080401640219daa0f241e58ea700590046195802100210cae008829385b615fc19b820706560dd46fa8bf08023004414983490676384c1608bf4852726f404685830d661a0c31c834706a2043422c83bf02d204e414989e91d1212c451889eb0aba3f72149c3bf137a160c35986391bbe26f42c186b10c5e0a4c744886315e20e0453b434789920d1c2e3c08518a617ac23985c713c917ae44b889d112a0f0c2f545c788e6203c62f8a02865f0e0c197837c868f26f42c186b30c720d1c64c84ad0b8e11cc1e18e891159171e65d8924895b22cc2398a54868f1e8c4de85830d6218bc1498cc708e60f0c74488f0865f20ac40540eb8506088a008c3470022008616d857f066e081c195881b065d00461a382db0afe0cdc103832b065e0d5c00880eb024e171c1a880211f0e160c3598683095a1c1e53388511802237a1b6c86714f60e0457a43479ede0db20a3c147068d122e476889f10ea2f4447a436d80223e142c286b30d060db4245810d08b20efc76e87071459122e7c285850d6618e4672848b13da205c51a835f1801238e7c2870782262c5a245c70707f510ae1a88fa08023122c00882db0afe0cdc103832b065e0d5c078842a80230b6c2bf8337040e0cac197801110370d24075401185b615fc19b820706560cbc1ab8df51b6e206c0df801101d6125c1a88ebd10ab21545358c0111c5206e19b8e531ffe0882245c4c909151dce6d4845508c9122e03089bd0b061ac43b9881b06920cec2d0848b121e0aec7fa492195ba16d4427490f96ae3dc40f6481b937a160c35e864b121e25644de81138226160a3b9cf6f137a160c35e864b05261dcc518881b124227c4744829f077e0df41ee8da5105706245fe47738b061ac431786b30d2a24cc6898e891d1a126c71b83c51812) (q (ReplayFast.packedGroup 6 0x213a089c6b30d0622ec47288dd18d6231a06bc00701ae13fc15c811303b607841358c7f18f1044e08980071e76160c359868300c2050c0f582010bba0d84408875b10250d8679d8ff8840321ec44d875b113107ae002889d1ff220520a1c0d700c2044c19e80071e76160c358862f03d608040a181bf1d1a161c4dc898f065f0e043ff41438b061acc31c832f1d6203fc271814310410cbe2c1847305721ae433e832f09420d840f88221008609841168b2713150d8626a83d713550cbe4c88c0b1001080610084e305cf1f4c467838111510806441887d07021f2a0f5c5830d6218bc35986270d0600141978eb105ce13640f941138e66035e06b833d03d607840038f3b0b061ae433e8113040230741aa8983113e3fe440b42018b061ac431786b30c4e08041b083af1d6a33aa1d7c8d5115e0e043ec4361932a222c6058804840307842c186b10d7219f41aa87030402378c75888d103421f521aac4a10fce141c372822d09a60a5c13081f1209508064c888011816221a089cf3b0b061ae433e8005022627ec44e8a25145a205450983d71fee28c42ae86d282273ac407b820105ce11641df811306aa217c07f88ec86ab1ae43308f9f0a8d044e42080ff118d035e0f581e101ae0f241e584570225035e1a78ed501ae043c22c432f91ba213c75a800485cf239407e88568403234c07e884883d702340038f3b0b061ae433e81eb040209f650f8a1b143a000c5084201811a3cec2c186b90b6219f43598683040201ae76e8f89141601ac5034201944a28b450984991e3628c20f5c08d000e07ac13e8200851f298c533800314ad09f679d85830d7219f42518ac3000620ba100c8dd109e302c53241eb811a001c79d85830d7219f4359868303d63b747c483bf08b203dc1008a4914a2000c52642018b061acc3418f8904022ae44648c2b108508062c186b30d063b747c486b90b6219f40358ab5107e0b5c0c488c480d7141c0358be083d7023479d85830d661a0c0f58a6d03f331ac52741eb8d661a0c0f5885703e731ac42041eb8d6218bc1c086b30d062b946358ab6838315bc4d84187830e36920bcc029061d05a602d860882a30b8c344411f82f211f2089c68b0c3503fe2b8901c81af1a2c0f540038af2000a04dc6831eda126c76e8915077e15bc73e405f8b121ac43178f6d04fa24b2006cd910fbd001e04d8011067a001c0ac800d02b605642c486b30d06004402f80d701fe05640088be881ff01940f98eb881af28747b6891a80bf056c002897f12ee3a7c1b98cb506be33b2006c4c90b121ac42b8800d1d62378c02f84e303f2026c2718de3037e3ac41658571000e056c2c486b30c721ac426480d71b221c640d087e881af004419e85890d6218bc67b86e303e23564571405f8b121ac4317805f023d0036003809b00220cf42c486b30c721a0c002808d001a262c0ad8d9111fd00367c487ff051e26e2003c0110136001c0e080d7175603fc2c486b90b62003448889fd13c63d542848a00801b026c0038011067a12940e0815101ee3b0406b800d13da0b9c4f2400d8022026c00381c101ae2eac07f85890d7216c40068a0b12263d542848a0e801b026c0038011067a12940e0815101ee162435e864b0d66189c00681691bc9035e19e8bab19b2378c22b83cb037e132c36d858f040a1ad4089822b01ae323a0e0c007175600442c486b90b6207044bb898312f225ec12988f88383004407f8007067a08045d585890d6218bc3598639001a0f240e087f90e9a26220e0c011067a026c0e0899505cf110c35f8cfe8383004422b8bab0b121af432586b90b6205a40e0828f0fbe094c679428f82361d220e0c9bf04a624020b4c1bf0996163c35a811319ce08aa006cbab1e9e33d4207841519fe37045e2400780c203fc0b481c103e6001c50f8a110ade281400d85091445001e00880ff00c205a40e081f30b121ac426485711bc6003400381f98ece20840d08a56800f132400386b30c7236420d0c03d0c5e0b2c8278cdc800f1fa4003894e801b378c2b8806103e6162411f800d1042001c52b400d9bc606fc2b885890d7a192c358862f0d6618e419e900b06b207c43974007807a1ac431782cb209e1acc34a80f90236068418a80071c92194400681d083e7162435986270d061ac424d8edd1d3e3e2427183bf05ce35d42b0856f1405070675c816882fb03dc3604169802203fc0b48995051e25da0b4c06102d200442c486b10c5e25fc3ff8381137105a62c486b30d0603fc7c48011040203fe00885890d66189c04d833d000a03fc2528bab02a203dc6f281bf02fa132c2618f8b0b1e05a47398c5c82fb1af432586b30c7206fc265858f0382044c67c8a2c81ff018400880050b121af432586b10c5e1ae42d886b30c4e13240be81f314ca2b743d48a1d109e2c042b782cb1bc6046c6ae80ff1d520c541b08363034e07e434c8603088216ac69781d083e7004404d806102fa00142c486b10c5e1acc34184c91eda31ec0e681c505ce0d1c0f9832f04fb1fb448d838112a507ce2c486b10c5e3cc47c5882513d61db43b58e9b062a03e4007827d03e50cbe008832f00090d1e1e0849d09610cbe1a980f70b121af432586b10ce21ae433086b30c721a0c0e08815142628b43ab87551412357407c856f14620f0c221801b1db60fdc28985150ab6) (ReplayFast.packedGroup 6 0x19f433086b30c4e03ec1eb890709aa146428d805b03e207d4006832f1b7e358c0fc81bf077e0fcc0338221052e0df41c1836302620eb2006c5830d6219c435986950c721a0c76e8e37068e138c0be800d078a0b5c08d818503161dca07dc6b30c7203ec099c4e319ad040602f80a30942035c01a80071e76160c35986390d0604340a38459077e3b7407d89070a2e304207dcd91129d028e02f80d7006a001c79d8583014603ec0ac87030b061ae42d886b1020204cc0f588590fd634bc221883e82671ae42d889d1120a34bc22189ae82031ae42d8895115ce34bc2218ab481f7160c358862f0d6618e407d810109c60e0400641018e0621340f589c481471ac431786b30d0604340a38459077e3b74080405f81ae00d40038f3b0b061ac431786b30c7205ec19e800500be028c09981590d6218bc427838115b904ce35c85b1030e0f5c099811b0fda2104129885e830f254c5768253156d05ee08683510e8e11620a3c1e5030d035e01a80071e76160c35c867d06a6035c0a38a41147e05ec19e8121011a290c0f0835482f707740c3808c828f035c01a80071e76160c1a986bd0c961acc31c808d03c2140424040d7806a0d4c09080d6826f1c0c0bd899081af001c79d8583006a035c08e8147067a1ac433886b90cfa068409b800307ae209c08d846708ee11ac7ea8d4b024e315209bc13714b906860038f3b0b061ae433e803501ae04740a381130d621c0c0bdc82303d629620a3c6b90cfa1acc341810d03ba1ccc22c8187077e3b74147411d9e76160c35886710c5e20947c58a5b06c229b206bc03506a6048406b40fb9376138c56d40d7800e3cec2c186b30d061ae433e85b10d6218bc338803501ae047419e823f0c4e03ec0a383af059636fc82781bf06aa1bbc5ff8866828f03ec0038f3b0b061acc34186b90cfa16c4358862f0ce200d406b811d067a3cec2c186b10c5e0e0411f81370f361e7c5ff8af4826f12842c186b90b6219f42838be106aa134400d81bf03c20fa47458ab281f7001c06b80fb10b23e4442e40fb826e001c3818f3b0b061acc34186b90cfa16c4358862f0ce200d406b811d067a051c4e880fb135d051e35986270d6236fc0d08d6281f73cec2c186b30d063e241a986b10c5e1ae42d884430a7a0a5c08081e10a0203ea09bc00701ae2b9c7c88aea823b04340ee873308b2061c1df8edd0202047400183d710a20d640c8411d95be2acc2838ebe820321341c08ada81af00d41a980071e76160c359862701ae13fc15c8733067a00146df81bf01f7098c1358d2b2095035e01a8141000e3cec2c186b10c5e1ae42d886610d6618e4313868301ae0cf40028dbf1ac600f405180fb07ae04cc08d811d0202210442f85db088616fc29e838d07e904ce35886710d66189c2328d751ef2048e0948c5481f708fc5768ab71d7e31ac288860f1a59035e358862f0d721984003810d03ba11640c383bf0146002c5608add1f3e2c02051cae50702215a01ac0071e76160c35c867d01ae028c19e8035028e11cc4f280070146035c01a8f3b0b061ae433e833d028e1acc313873f000e028c06b80351e76160c35c867d067a051c100833d01f620443f08f6d0fe903ee79d85830d6611cc35e864b0d7616cc35c867d0c4e06246008383052e09cc4bd80fb01fa3fdc1778bb9026e04cc2ae81bf00ce05ec11081f103b613541eb83d50e96048a0edc9191eda286a0a3cf3b10d621ec44b889b113a224c0a38f6d07ae128444c84d509a213f48158c9307c500d605181db08e600d44c580ff103d044e4c689910006265201ac113000e3cec2c180d70146076c17381f3006a053435c85b107ba20cc00f883687bb1af432586b30c4e3ad40c483dd13490ebe40280030ff90b9e00280ff055507e635986270d6235d42bd41eb9bc6068475840a3800e07e405181eb040211cc4f242019e76160c35e864b0d7219f47f9847313e6203c5018a070312000c25083831972241c2ce829709fa3c2a0f5c0a3000e225c44d889d1126128448385171145028e05181f901ae001c79d858303b607ac37981e5000e3cec10084fd1ff63bcc2b184730f3208ec4928a49045e0f5c66842018b061ae433e847307f629340018a4883b7028c06b80071e76160c359863903b622946c8886c81470b9c10080a314810b9e10088ba83b708040038f3b03e622ac45384a103b507ce06b8201000e07ca100c0071e76160c35886710c5e0b9c1008a5b104a3e2c1b0c3d70322119c232855b1d26164c53b4201800e3cec2c186b10402028e0038f3b0b061af432586b30c7211cc05142e795ca215c1c08a6c840319c431788ad0fae239446983d703220d9447841f98226171c0464147913e225c001889a828731ac504411381ae001c089808d03e6050c6248f3b0b061acc3418f89103e160c35986831dba0efc7c4863908b203dc1688925149208bc0a382d683e73cec2c181eb8d661ac43178639185d050e79d8143114a22a445588a70936076e74985171165050e79d85830d66050c04685830d661a0c0ed87d31f121f3a0edc5830d6219c431786b30d06076c63582e683b7128446183d70236241c0c884670a2e14641b1847f0cee11d20a1c6831172236c7c488c48227001c79d85830d661a0c0898a4114da07e453241139e76160c08986b30d06302c42b883503e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd6624787d083830704430430197421b6a0fccb4d1665075e79b83a8820f0ecc1e64063820e10440f281dd07aa078c011806306e6001c5a6810d1b4a0c046bd86b5059204e41ac886110d21fc4653885a80c710440f281dd020e0f540f181d700460dcc0038b4d021a369436381f910060c046bd86b5163a0b2409c83590a0a218442980630fe1104e0b78606860f00c4011800706e60c1a208c42b020d09166668cab048a2f22204c86110a621a432387f0880f2e2c6488c610ba630621fdcbcb1a1e104468443f5814a029c29840db89d6036c11443f3888634521f5cb8b1a1e0fb468640678456019c11343e98bbe178a1eec7eb0fde1fa46e387f287ab1b5c092427d9466046c579419595aa2aec506894b15b2294c14f8194820f041c13e802306ee001c5a68cec878b11cc3ed4307969a311c6774107820e0c1c180845903ae078c16f82d30bc5041e08383c5027e39aa1e2c023000e0dcc7088b4d0fa20ed63ed847310890ec616883af845e145c60941c1838221921d6cacb08e623a21cdcb83191e04bc62e438d87d234621b6c6a707310d663208c50869300c40e38d0286770fac6594267974e04c45ea425584aa099c1f583ef1a1509566838b8507da3412079c0f304a90b761f783ed19c10b5e64b8b8d025e319a011c02306761be45f586791bf5008e19d802284ff2d745a34267970e0fa45c440238692008c134827c84bb099c36840238692008c12e8d55060e3a9c5cf827f05ba0d64281427f84ba089c12e8d55173e0d242b3902f0b42008c13f839b05220de213fc2c10986140a0facb3d05ae07d212ec25d069235342448cd508d9097601181e51edd07d612e8b3e838f07d40e341f984fe07e21b1c08d10710d866368c6708222e921acc2c10455099e133893486ab1a9c228432f8a06137a18ac1db1f8e3cf2185cb6516ce0fa45b142e796ea0fa45bb41f5872a07d216bc3ef07d631a2147c2fb08b10a1e0048c8e850b33fc5c183ef19e909f67488073021e0c1a134c5a10a8507064258869038208ce28485fc8417219457989711466046c2044201970633fc1f68cfa83f319ac18041f7845e25920facaa1155d07ce347849483d7141c2d141db81620de20e3c30b1555069e5528b1112d2094c56641a18796042c22c41879d5e16120bec4ad0dfa05f423988a71c2e22aa0beca55149228e470b8a4c82f715ac2848232828f04041da8470828711d432683fc826f39e414384cc823b13fc08e41339b721adc75b41238ade3bb208ec2b9040e2ef208cc9cf13b23542089c1bf049904260df8c7a820b020403e826882072eac32a41019f7a11b207dc7691169035e08581050749028e11785171ebd026e5a1806b87d62e0a033c2850415017e27e8d44806b0424081400d8a0e3b4c2038538800f00d40038f3b0b061ae42d8867d001a017c4f189f913f602340a3833d00ce244400f815913f9019e0f0815906aa27f202fc00d006a001c79d85830d7219f402f833d0146019c035809b13ce000c1eb80d713d9026e0038f3b0b061ae433e8035001a017c19e80a300ce01ac04d85b101f60f5c06b800d0146019c0038f3b0b061ae433e85b1006a017c19e806b013603ec00183b081f7245400f81591429035e27e8c9307c633ea04dc4a11e7607840ac8355142a241c28b8a3480d70cf479d858300d6035c2508f3b0b061ae433e80fb07ae135402d86610d66189c35889070a32146c0d381f70c0a026c3a7881102020efc7bc8d2707e603042e7811902450406627858281f728447b6891481af128435c867d0d661a0c4be87290e4e25fc47c83d7120e3a7c1a381c30396135428d81f70c06169422a82d90d5901ae79d85830d7216c433e86b30d06056c79d806b04f9019e051800d006a001c79d85830d7216c433089eb1426019c06b891b01f6056451640fb9eaa143c51840d78eb2035c0ac83bf145a3e7c50440679e76019c2c140a3801a00d40038f3b0b061acc34180a3144a3cec2c186b90b6205645138a071d7e142451540d78a0207845ef84591e72129c08585e48147289450d8f89140d017e01a80071e76160c35c867d0cc21acc34a8683021a051c22c83bf00be39fc0338edd142209f46938733122e28142038fd880cf1acc34181431439017e50d8edd1449003601a80071e76160c358862f001a017c19e80671312290451f8f8d0596378c2508315037e07e40f886e280cf001c06b800d1e76160c03386b10c5e1acc31c8c090e9a1f8a033cf3b0b061ac431786b30c721d3441a405f828e0232006c0d7006a001c79d85830d62003408e805f026e019c05181590942160c35c867d07ae13540fa805b1d26146400186b10ce218bc3308113104e1dbc497857b023606446f181c703f2115422984670b4e0efc3058d27088a2942051c11d09423cec74983d7067a36242508f3b0b06138c0fc88211ef2046c091406789421acc34a8639124e26343b281331bc607e452b81bf079605e41d28ffb182e297202fc5830d661a0c086814708b20efc76e8a6314ae1284749851714d5003601a800d02b2017c05184a101ae001c79d85830d6218bc35c867d00ce000c483851706d9019e79d85830d7216c4359863900ce141c00d8f551285019e6c88954801b040419e805f0146128406b80350282001c79d85830d7a192c358862f0d72) (q (ReplayFast.packedGroup 6 0x3c0c48e41238a0e3cd4091853b1356250c50181c18482378a0dcc00514123ad442041b59ee61ae42d886610d661a5479d81b188e606942a3800d1171069600d844303d60fc447283d711a5007e4a68a55159a007c569419f9226377c4a641958b4216420c4cdff1b8a0692010ccc9182a317465e8b830bc233b2008c02100460a4c008409b96f20b74173405f9fc62ac201accfb19ea026c2194011806a004436c805e828b02840394011806a0044032814508ae398c236848508661bfa0a2c03500be0704729411f88ae131208bcc89165900460088bfb0041004600880210636163c6a2801103ca008419b84571ca501f65908bf6802300440118021006a19e403e81e3023e0fe4224811680fb008c01a80210cf2394c08f83f900f9047e22f85830d7219f435986950d06047c41e8c99105e320c1af8db91802237208fc45f023e126c0be84fb028a36e40c48f89045e25120c4ca8b1172317c419414596de3e24117894c823f0aac2a38145023e293a0a2c47318d6239208fcad3156e317c463411788b2041e1e6832507d1034667e8afa812b143c7aa407d821a112201ac337004300d404a8021164a31fa01ac023004202540f28007169a3fec2b3849709fa3bcc5928f4b06e608ec01a8ecf00fa03444ba88f71f662b640438bb281a30ed406888a1145e28a40c48b5281a30344168811f11de0ebc47440d1923e047c43b407d800e2d344988a6f14ea27bc1d88a7c806b079401a807d036a1c8204ac02304160084399827d004602544348a37060618ec31981fd15ed025613e8095004205141a88abf01a2247c517822f020e06040868da5142e39b40b581390e7241147d2410786fe191431c8bd9021a04e473640d184fa045c04a80d1032a18343d087a5020e2bba0cac60d12ad0346581895f17a218ec31980d0831b087c2aa414584fa06c408b809504fa047c477870b0e1e21dc08388e0823f06240c64117812a09f43f886f510321bc41688577022e0504430840917a208bc28f851d0c7618e414a86330c8a0a74189841306fd045e13e83b4812b0084399802304fa27bc53e8829012a18ec31981fd14bd041e168857717a208bc31d863f052a2ce431986cf053a0a6428e8ea9062635b408b85d081cb039408f4065874210c4235403b80760f9c1f787608043008c1b98007169a00840188b32804301940f284cb094a3d3c5d5858f004103464298a2103fa2b8204ac00714ea27bc5e8893080cb008c0fc805f00ca010c10e8217012a0d44086816b060a06642b2856700e60064792409580be019410e821f00860254068834f032a3b1a068c02300be019410f821d042e001c04a8b4d06e6010c068830505be32947118e21033e0494083814481a3017c03282170b1a06e402482a900e6034412a41b9812a1162083cc1918c204ac64840958046017c032821f000e0bcc0218045168601cc1bb8e231c22115c083828f012a2834529836515b102561e18094820f0fec6878cdf1a2214dc56a409586c20fcc122406580be008c04a835105e2041c0ee82fd1d660c141b980650aca159c0038b4d03720bd46128b1d1e6610bc1f542f58032024458f8f24820f0bc404a83510282008c17e800706e601945a682f5020e3b5409285030b22124420342fd821a025217acf830a06124c0b542f19b4a02520cac1b90609025604a819512923fb20cac19508b10a3e5348a2106ca2c2a0ebc2b70449065613e802305e60dcc5a684e705fd0256011805f04fa0bcc0ca81dd069e075c22b83050aca159c0dc828f091a2c7479982131c460254542428f87660a3c792858b04262eda0ebc45909ce2e3a0cac27d00460bcc0ca8373169a075c083c1e3020e0faa0ebc195004609f4179845706e62d34178858d1daa075c2f142f187d60a3e2dd86ed1c55065622c802300be09f41798b8f06e62d3414782f109ba0894780819485e70d8c55688bf148a2ac44ff8aa90a121b0a13fcb4b025a14ca0cacb8f079e09fc1fd819484ff0fec42241458fb6219441481450fe109f6011800684cf04c459d425791de11cc568424584fa21920d8c8a108e62832087caf710d2046c51b40db90c22194284886881a7099c13f8b3080cf075c4ed406385060c6202fc0db00c6163c2c680d300be043c31083070836019c19282f30b020eda087c1e50362043a105c0071699024e748821b0125036e06d8458836b32b4667410f9de60b0c039806681b7018c17e80d300be16342c7810f0b020b0c36d8073036a019a049c44f0aa9017e031858d01a6163c02f8457060e0d3c2c683510b1e008c04981e505e6095c0328525004638ac5d080db0401024e26581d70415017e011806301a6001c5a6837308b2008c2c6805f00ca0d3c00383510b1e0bd417e810f1c220b0c36d8073012606ac12283590602393a122c7f110a621141e18244860f01241548e3b00e50c0e0038975000e2c6453e8d91146d07e6018800706e607e2069c30700c6163c01180d31656019212ac4951c461d72069c06306a2034c17e81c183ca07044ed84588383075c22c40d380c6163c1a880d303820d4422b820b86060b7c2f141c1899617aa069c06306a2034c224845881a7018c0118007169a0d3c1b983511a96070422c81290b5a001c5a68373021e2d0c0398e230baa034c5b6820a8383095421e81c10252) (ReplayFast.packedGroup 6 0x120a6c22f029a13ca0fac6e3044e1d1436d41eb840e15fc2fd4081810231d2013c02705c207fc7e041918c4e18e40344143874e050a0c1c4570069026e008803a80ff0f1c7bb40699aa201a480d403b84d60ad40f584af011a07e41a6819b0f9a1be40b08357047e0dec0a081db04d211dc32b8379014a09b41468451137a160c0c886b30d0618e412d81bf04c209f40808471028e0ee40fa809b0076060c152816f00fd09f609c815708b20efc76e901b000905866fb816102c909ae0f584af0a062ebc0fc426983b60d5435541eb83d607e416087cd1cca065c1bc8191052226f42c186b32046096a0f5c1f905821f341ab8e650b3e12bc32b8477032e076c230837903d611ac0c882910216100c112802b03dd096e34186271d3e28c46df800483f3004410b81f900ce06fc12d86b30d06097e74f800484b734c44bd425588b201446d78110848b106c82341f988e607e410bc10900cd07e6447856b00ce06fc6b98d3b0d66126c34184b7078622ea0f2c9cf046e360a0f1c6b30d7a189c31c864b023106f62b78abc810f021c2a441b189323c6a0d4c4431db6069e2bf82070a0a36341f841a5858208620c8c07320661d120bec57d0321054612f825a829b072425a413f82ea2df2033c01101fe019a08dce65027d019e091806701d1041628484f48207143c75f40e58852039207fc0ff001a02662bf820717823d3a00fc2d308d50036081800d0a020d4c08281e3079605e41d2831c801b046c04c8011029a117c2c286b11a6a1ae42d886b30d2a116407b81a5003e05f42a7800d02a105f60be813317ae33f451f41a588be16143588d350d661a540d281a715ea36044ef41a7826605f20d2cae71b0227420becc950009053622f811b013200441e483cb077e03fc08185850d721984359863902f23a9c08083a5005a053c09c81ff037a08b411c80b11e5a11ac23b814d02fa38e40d3417d8d6234d43598695123a195c0af835f184105360a68973162e13cc4ef414d82be05346de84f3179905360028c9b14e5007e00f81a502663e5c527411b82b2040e08185890d7219f408d814d15ae2b4c55e8acd00062a1a0a6c11b002203fc22f80990206162435986950d6234d435c85b10cfa0c240a6817d0352165435b8db883530794462414d949e1e3c5648ab70a8e2b3c79383d7191630a42878523088e110436984d70c1606a4198411b88be040c2c486b30d2a1ae42d8814d1e3a11cc08d88eb098223d20a6c45f0206162435986950d7216c433e866108e605340d8840f1ea214e428488e4829b23b438688d51c2e239a081c1030299079635e864b0d6618e43138119135d053600880990299069e4db89a913aa3e7c4e141a5928a26bc4188a4c82a3069c53840bb81620dd204cc0990176399415f82af027f100405940df83360d34406409981fe026419c82070e11026605d82b5017603fc10b8151071602640f28df908b1026605d81510022085c141813f01320efc7bc848f16aa037a0a8c01101d202ec0d2838501fe0afc10b83cb206606540a884b9044e0c8c2b441a581fe085c2d080bb034a0e742c781471c4a3fa20f2c32d098506961ce858f098d04fe16080ba81d3048c22c40bb81fe02ec10b9038817702ec0f280fe817703fc05d8501069609ac2de8263051607e206fc1a501d2162205dc0110246116476783bf1d820f8c2fb845f0b061ae433080bb08d6178c2428027034a08ec2a240bb802203fc22f85830d72198410b812308b20f2c1228ec10202389476783bf07c617dc2d083091e6e25242018495017602c420c813f070e351c11c80df034a2d2c5dd8ca1164209fc35441a58062117c22d87e519823fe443a81a510dd091613480730455085e19c80fe83f30ce411041e586721be20eec38f0b21046e47588f511822364466844307ae32fa07fc00716d6046c07f81590022001c0cd85a1069a07940ee82cd03d603dc4de8d7e83cb260c51a8c9501ee07aa0eec0050aa2261a092c9b704a626a208dc11b01fe0d4c2808195000d046e07f80070ae2160c35c85b10cfa1acc313821703f203fc0bc8007024a16840cd834d06f607942b88141002200142a8890d136e20244e1811b03ba006c22180030a1a14f44ea82971e9e1f3461d8c6d1c5a1abc1208f831769085e07f80070c72189c0f28011121207e677d81eb88b2330c7e641e581fe3fac1a6800683c72f7c06bc0d708b107764d281c18aa226a20dcc6a71c3906d61438bc4833f26a422189b682472eb40f440ff800e03fc2808b690b7a0ad45d58c591a56089207fc0070bee0044091819f1366282c46480ff1085067e0918f850b061acc31c84730915048e0918d43137a1acc35c86b10b6234d41de81390d2a18e43138f4f1d9e00440da81b9033e0704466419f83da247414b822d0a8a067a0e0cc53136e3ad442341b59e9e3b3c1df8011036a11cc5b7845b0a8e224c43f81ed038224720dac01b0886141465f853d079e0a5c27581ab0a8a11cc43588790e0221ca091c0111ee61ae42d88123036a0efc22c80f703ba071c207853883bb3cec008801b03ba11cc0f541dd800a3ac419541239ee61ac469a86b90b621acc34a86270372048c0e389f3133614ec6df8b6f08b6090448e41b98372231a091cf730d6234d435c85b10d661a543138123159a281c4a289af03da))) (q (ReplayFast.packedGroup 6 0x1294065823f1506081c7a18a7f1fce2f0400c83b907be3d3c5468e23037e11446b28f9b080a0ce451d4105894a0c844fa80cb152615dc5468505126e03ce5e883670df503ae0df80fe819700444ce8a91019603745448f291bc627d206eca8d09361e2454940cb95222a34008899d037e03fc54481c9152624dc2b58d730d661ae47448a8d152203fc54485b100b21a5454880ff15262a2424d8a7f00ce04141a9811d151d03060098144817f192c316863f023102de2c28d73016d02f6558835f148902de2b68aa4810702dc04184fd0b3a397c2a584350ca502de27e8d6712923c8204fc2711df9024e02c857f00a501c663d86a080a70164257820700e208247f384e91d4e014c22c810b099a00ac7d384390b3a116408580f7040e00440ad81ef0db6024c2c7809f0ca6089204fcb430319024e0ad859d0a0a004472c85410a7e08942f4804308ee15140af8eb91219014e7538059040e01c42748059040e01c47f3843900b201c41038fe70766194c02984cc80e33a9c34f8459077e125c788406f8d3e116202cc09b000d015e0d6801103dd01360e48e0a8093072416687b4806b08bc3f8403397e62d6c0968c2c805f3f3c0754009867200cc00e80090b4213f42fb82c1012608a2004c339003a0124044800d005e010c748855f178a029c06a83f5191e0f9468180090866071a017c3390066012400e828b0112003465e830904522e0c1288cc91bfe36b42dc811b00962f14017804d08b20a5401a404d897a00241cb8c8e809300742d0804d009213f404985f680930ce400e828b0091013619c801d00660a2c11482c10093046c1504033803a00cc1088215040e010c19c8763001a1be42fb82a080670ce408d8339003a081c026828b035600cc101800d041a012420c8171016613f472c844f0efd01265c1805719920dec1848cdb1bf2398c05f826f18ba31f40ba813f009205741cd404d8672046c19c801d0516013416082a0809b0074101804d09fa396436a877e809b0ce414582a08067081c00e83391d820f8c145804d001a079c1068459029e2f6c19383230732122437c804b0065013619c811b067200741038059009a0c7c191822b17b6116202cc2c10062311c681404d8672007414581ab040e3b041f185a107320164115804d091e397c1008bf9006224fc1ca824280b30ce460a404999b6027c7618e09178901162a987f0806733b466d8b8319f634045e28c5d182a09cc212817f0511007619c801d040e011401982bf00e6005400c8127201e3d0a019c045067200740198207009237a419c86f91eea0b8c038814f02220fa2024c5a1067206ec2bf8027024e00540f78218808b01bc19c801d0afe168401981bb0196081c022838505aa01248078059065e125202cc43b1c1901260938df91431011619c85a1037615fc013820707461be411081bf03de198c00a8051024e405459480b70fb61f747cc87ca80670074103806f067206741c58f74803b01bc2d08339061200740dd8049008600cc15f821b00e6323c5e28017002a011411a8127182a2d547138c5c8067012401983390b4206ec1b782930746016407980d50efd01660218f75197a088c66d80a707ea035434883e51a0633fc6648ec3205614dc0fb8684809300cc19c830904520b5420c8cbd044e2e0c647805b04a202f466480791bfe09dc30285cf02de05b462e80f118f900ce19c85a103760dbc1bd8dfd035600cc021821504220a4c02482c301e501265e28c8f199205c466d8c5d195209bc02c816f0d3900ce19c8dfd00920dec1068c8f170631741cd8ca9017a00cc0b7819280930ce42d081bb035637f40ff836f06ae0a4c37c804901e6113c02580dc809308ac1cd81bf0cc63b0c1ee401d80de067419c838b1eea01bc0ce80c10086157c039804900320f8c6fe838b067212242478cdb19522f14123801c818301bc6fe8323063e0e2c19c8489091e0eec1158d010402317467d81bf08ba26745448c7b152101be19c80c103d60ce41cc82af058216841ce85f90c6e323c0b8806f1d2208540fa406f867233b4157806f0652089c0788d57067d05c620c83e50a6233ec2138d0280df06ac664827900f22e0c1068ca9006602f40b8806f0b96170417c813103063052060c3390912123c15281eb01810a966e58d4708b103062d083390bf20a9416a8391083233b4680817f00de0ca411386d7024d01be5c1805719fe03040d5820d199232a403c8279172a00cc6e4806f173233ec7bc8284854b168419c85f917d618dc1bd8ced19b63dd41158d0119fe2e0c13980bf035601340bf841f00ae332476180791b2907560ea8260851714040f08c59051622f2079c0b3089a03cc5df42a1811203a4623814702720a9423988ef11d222341508876854b26d4565894b15a20a8616687948197081c2bf82c1034a2cbc7ba802700e207ba05ac0b509ed013602680ca8113129479482071fce10e404482af0a5d022610384a50afe3ca44c08fe7087240e45a483b3097e02245f740d7948e035a14ec50f16090a665cd8b21048e3012127cbad100500de31586250c32374c127803720350a565d683e28527162c2c783a2851f3e042cc428d86d20dac816411b8b421be415082af02350a1e63287b0850732bc65883ed061509f602f8b1284db2aec1eb8aca84d715ac6be425b979a) (q (ReplayFast.packedGroup 6 0x23604689f704ee28f4011877b00390236184808d153509e6008899e84ef2a5c54e81190a123e4c54d417786ae2a741b389f7067217e205cc36703d500fe0e4849b059a08bc6f28b910f6a18ac312803f0c321a1c6e98549049213dc27d8e05017205242068281084605dc32c42719fa61162108c12918a108362878e84836306fc033417b8022028a082c50f036219bc29c40a3900e028c13888048147099c3ff880702f601640828801000a126c051880510121e240df81a481470164002817b0b422024051850906960ce4820417b901208344034105800a201c08287f71012145c7c941059012201c6c286b90b621acc34a8005093615b469d81bf06f61b7c36e80a30a2e08fc27b822d057a041440240a3900e1f7c10887f7013635cc35986830d2a001424d8e9f037e05ec40281a501462002108c211100d09c63fc85890d7216c43fd800517ae2022133c08308d6120c753859d0ca6121472f40b58ae6145c05a42638022269a12dc0050a2e278205ac4a1016a1342128c4a70989090e7a58e5f055208aa11ac8450a5a1f6a113c09300cd088e4ba835f126103be2878ecc819f033c077422186ae073a10cce89000900ee10c89df00761cf41af8009132900ee4ef8d3704b600ec10c89df093e34da10cc9df137e260c2da88048077272410c89830076265469886b10c5e20141c089be8433272410c89950b121acc341863913be26cc110855d204208dc7ee42219db6046210cc73d0039039e28480e6830708bc0c1421586be060a108c37b041b001c18480050fee15ac6b986b30d721ac434186950cfa34d410887ff1d3e126c744820d1002145c4d183711d6e13446dc82f7084a0eac20584ee841b001410687df1ae61acc34187f7000e1a543588d3504221ffc74f849b02f620140df857f00a6019a108c21110023ca42828f92842304cc002420d847e35cc35e864b0d6234d42b580050fee1b7c36e835f0c863e4c6c18df30f6205cc28e851f17a5061e2b6818709a507de015801903dd04fe2508517027d07d61c08e9d1b2104fe11782d1027d03be5f38096800303bc00040639a7a018a044c339011107ae11781c78a120d04609863f0aae1b3c3d841bb86be17f20dbc2cd06be145c250837117ca304a0d6c6c9030206420c1c49b16721564609417f969e19b200ac015162503866ea901b037e18e413186451af100560bf801514de0d7c0708de51baa189409c8d35035903860dd82e5002a29bc0c180e112ce3df414f8afd02b22c3a070c01514de0d7c0e38e050c7219140dd8ce30186060431d82c51aa200f407b81bf02820d4c0b280e1036e04f422c8dd1024e216c35a8266838f06fc0dd822d048206dc4b341bb802a29bc1af837d0c9606ea0dbc2e5002a29bc1af818306a606dc0e3864b0c7e338c0c08068838f060c00a8a6f06be1b3c0dd829702de31347c0859683070b940c141bb8d9e0054537835f06fa191431c901b02720054537835f035906de00a8a6f06be274c3128d351ba6406c09c81ad98820a3a0c1c01514de0d7c4e988e9015a216a00ac01516d6060a0cec501175d060e57e819d161a060c5148b13188e15dc1b385970d9218e434a8f7707f24064238419d98e600561d6801502fd03361688bd106ce18ec3198ea8802b259c0c18a29002a2bf476f863b12ce0334586401592ce2c3400a863b019900560c18a2910b60b2c3d982c50c6636fc6b181bf01ee3f345748ea906ae2ebc3e68e6f002a013c0c6c0d7098503ce2bb80f283070eb434989d3030616840cd8b0d031a259c0c9c339037506361d68d51036e03320c1c0f7173a1ecc004417f8022274a066c2cd045e13cc1a0813906ae066c1a687cd02ce033460d8e1a82eb197c1fb4171802200120b7c4ff172501f613f829900f90576691838d1a49051670e84588237139421d849482332abc556811b1486008c08c811b1486008c4d28aad1ae61acc3138ca301fe2ab208dc35f02362ab469b8aa7155a14141bd8aa11e52001a08dcaad00220466557856b0b0a1acc3588a99134a11a455340dd9d1e2a8a065c0cb01b903ee0758de28197046c51d811915122a4c07d90510bee06fc0a289f51b7e189469a8dd30a0a032c5a083671bbe08dc2cd414581f6046c51d82c102322a242cf8e5f028a05742fb81e7179e414449b83391a7a3b0a0aec145023628ec07d859f02322574544414581f604640ac8a88827f0d9c60940fb81f62a3c5498a9101962a2c2878d3706ae2d0408d8a3b20260a5c3e6411b82362a4a096c1e101fd046e0658b4102322a24166835f023632342cb81bf0d921b3c31c864b017e3e746f988b5045a0a5c12089370a022e4a08dc0cb1516145c54641198eea1de40658a8b15262d0408c8a9106be190c64d8f6d1a6e195c2d780c302e609ec2878db282330b3406584af15262d0454587790eea28ec54880610b0a3e6478486b30d7206fc49b83390c7216c41a58105151e384c60182bc820b2c8c28785391a6e0a3474240dd80222672065ca9301ba2a3c08c823f019614143bc8775152215ac7428d3702be1614139817f0d7216c429c835f2059037608c810515262a240658505151a2a442b580dd1a6e16140df86b30d2a3d7c11682bd06be28ea08cc937002226740828a8915263c245484105802204145d58936820b2a4c4ce81050afe) (ReplayFast.packedGroup 6 0x1d411380b70d6234d43598695002201c44d4800502662682038c07100ea16740e4806708c21d6c49d4075837e01c6008807080db1acc2c4406b99ea01ac67d405397c634a200ec0110039011642283c5006b014c41485a1033600d41338865199621a4200801101461fc4430805310521bdc16681eb06ae0b545d44035908a214c036807501ee214c0298829108a218400880a30dee100401a8139029a1fc41568c430f9900d6434805310520d342d0859100ea042c429819b006a218400881670202051c238846d1cde0ee4242884b0f9a0474021857506ae09ec143804518e6219203ac85300ea014c414886109362114639886501b63b3408e407580a620a41a6819b02ca04e44308853108a0044051814d0fe100d60df8011014602bc01a885310c206fc743884500db0f0c41c403f804e00fa01ac1bf00da01d431586250c32374c02988290b4200d41a58ef8806b004405182cd10c2014c41487f1006a09242798fd1049a0a5c1ab81490f9a1f6a03ac1bf0022015a036c1bf0022028c6078053105201b41a5850100a60654414406d8022028c3f8863b0c2e21840df805310520b341248fd1045e0a5c1ab824d0f9a08d202bcde50145014e43480110146014c3f883b500ae21940ac80451f36218202bc7f106be004405182cd03d62182029c05302b60ed2029c3b506be219400880a306a6212c2ba886101b601463d881ad059d00e60af8c3103b900be17d8051022203b45d68100804f01b435986650d0600bc02b878f004e00e41bd800700f601d43c08c6b07861c0c23984170afe1c1422180530f6d015e017802700ae38da017c027007200bc03b807901521ef2017c027005e015e6378696805f009c01c837b000e015c381802f01aa392424f87ae805f009c01c80570e0601dc03c802f01061ebc054cd7301521aca041c02700720dec00384a51e9a082403d80791b56020c669402f804e00e41bd87c31ae61acc31c802e80af01ec03c84a109f500e6013858900721acc31c8113022e052c008863918e6036434a86390c2a009c03a8079013638dc02b85490009052e2eb81e2822f004435986390bae099c0bf41138072045c35981130296009c04d87a9004e04b4089414b8696009c04d869500f601e427c87af0b423be2089c1130e2a1acc31c807902961c92089c1a50022009c04d86b30c2a01d403c8735022603fc013411780721acc3418117033a1a5471b86390bae00120cec2db205e06fc73384b30e06125c73b4057895e01dc03a80790bae1c4c6038335205e2e7402b8bb10c9e31da08bc0110d66045c0ce8005034b1acc31c85d6833b1a5401380790fce392424f8702822f18e400880d98bae1cd206ac02700f601e438b8d72807301b43598639002200e2036c589004d011e6b78df28073175c395402f80ee01e439b876e804f009c01786131ba600e2017c0470e3e01b43b8807500f238f43e082670f561524017404780721f1403c863d0d0e0504643807b0242011c3e040a98c721cda036c06d004f009c387406d8f7200443a0806d0f5638dc34d863f0bad01b60ce871f0f7201b41ab819b069a01d403c80110e8202a4309824b052e1be419c86f50ebe0b2c3d282771d5102a603b8dd309e501b63e682b50e3e1f143e6829700f601d403c82c10f82092c3098675008f13e43dc40398bae00be0088740804f11cc3cb401386de02ca000cea70026000401c825d005e009c0d240398f0e0aa476c4027808e15fc013402f80260b042cf802f0a9a2fc43be402f80260b04000859f0a4a149c3be855501aa02ca000c0130582167c1158229165e0814753877d1cba155427084db01b237f43348e4d16520d345d6800080270974160802f045601b411481ff0072004c054905103dd00e6017800900d900be160802f1d22029405380d51f5900be021825d005e0b042cf837b0486336c5e28cc91d86264c30f85c51952045c4af80391b4e242c49f80fd0786305422b8cf4822f32a46d3814100cd00be0d5802e819303744d340739a8e01cc064816a8067045c019427b85060c2c1f7833a84f307f413bc1910c61093e12783e084e7004401d41e3802205fa013c1ef0672009a0d0c4590e7211c20bdc2eb0009057e008833c823b20d40bd815f0232099c3a8883900c220ec6b9849b00b21e247b686b9037e1f8c1a984ff0572047480485171065057e41c815f00c220ec6b9849b0ad6142435986b91d121a542d884f51059057e3a88839095e20ec6b9850903da1ac469b82971a6a0d5c3e6881d1eb20372046cd730a1207b435c8d3702be09cc23985b1011a14e20cbc3671e8105fe01d89dc82ef02840cb416fa0420d7c1178bd908ee3f4409c8c3708dd037603080dd02dd053e522829f127d037606e85890d66189c075c0eb1bc9037613387770f0a0b940048ab1148a02f406e80f71aa21d4c31281391a6a11b423b8c9f0195037645f81a10f0a0464760814f01963d142ba801501ba0b3c7cb8ef103021b2414f8191190e24fa0b7c061140227fc07f81bf1f310236063841f02fd018613c808d153a018451e835f153615ac2c28f99193616bc0f181bf045a0a5c12088b702de24e2030c061011a167c54e8a9b0ad616147cc81770d6606fc31c903b057901860468a9d12722a6c030856b0b0a3e6435981bf0d2a069454a8eab152d)))) (q (q (ReplayFast.packedGroup 6 0x166436486cf0c72192c1a1837f030203d2031c01113960b340098a6906be050423d80630c4e18e417582e91f3a0d0c071803d034604ec2f685ff00fe0742031c477002629a41af8011139619141bf8181046e1d4c07b845908da11ac39c8062802700441bd80cf14d2004c4e58a210596066c2d0804502520bac07b84591f9a10040dc80d882532884165819b0b421894317840115c20d1406c40cf8252033c585412998e62c1a009ca69170229a45d78a690252004c58341298a6a140a067cb03069a066c00889cb033a2e04510407f94d22d7c57085750022272c01180f708b20c9420d807f027232146ea8047030209040318fa5009e11dc00f407f9cd6033a011c7531aa204e431285b708d9004e0cd8b0316160d343d68ae10252066c4af87ad00461aac24182b30166004c510813f05620052011c19b069a1eb422682b30026008c1ab8a2113960644168863100fe214a094c0a702ee0ce409a406382722fb40b58a6906a20d4c4e5895f00c62c1c14f8b0b008f011c4e7406382d60d4c5f683511616257c4e58a6902722d7c3d389cf0c7219141be82970482091c5af831900c618d45d940f58c4e354407b80d38272033e0d0816280d728bc1b38b18801b297c006806b14ad003600385890d66189c008898d004a0032035ca5f14b6162435986831dba0464524403996e632040978c4a805f258c4b5895b013e25ba010c021028a086c10e8e910abe0db40034021828a033c0088021007200bc22c4039804e0a14035842d049d00860a2808503b2079c0f08007097a3a9c1e4802d019e00447e784bb1bae06fc4de8129028e07a407a85690b02008401c80d3198a028a010c02702d2008424784dd0401008618a81290041033e042812d0022051400380cf032a001405185890d7216c40d2819f17c214f429c89d5052e14144c385890d6219c431786f90f9a083c1ab84eb079e05f44e141a583da2d5c14b84ce832b051400381bf1aa603dc1a6819b178616847e68d6504b22222067c0cf002205140df817f1f0a33120a2c0ff0109033e1338085800e065404285a10046022c1a68401033603641ab86a701be04e43a980f7028a05aa045c067048a0952042c0850116066c2d0834b034a03dc0b5808f056a024437c87cd06ae076c32b8477092a033c1c48450834b022c64a8194811702140ca809b004e31cc5848ac70136288c2b885850d66066c1a5844301160a5c3e68357032102160ca809b00ce06fc6f18084832b008c0ca809b12fe15c401389c90b061ac431786b90b6216840d2834d033626b4221853d052e0e7c051835703fa26e20d2c023013622120cac023013631cc4bf8903139a00146b986b30c722f420a7c433004d0476284800481070a6c1518537010602a42e186671b4e0ffc20b40c786be031c64d41198786009a072c57706ce271c03f8ddf0b2e039418940fb8886009a06ec6bd0c961acc31c8ce31be62d147ce40c980222732063c56b1a6e32547cc85af0a2a00f4120860e817f02fc28b8507161102fe14e8b0080ff15d41b385e680e300440044061859a2f1a02dc29f1fe101467cb80bf0d9d01060638230804f0144008802700c21624359868300b6097c4d480051dba01042c486b30d061ae42d8869500fe01c408c405b80a2009c03080590b121ae42d886b30d2a18e4313868318f60734064821701ba0d4c038805b023201fc0348a4080ff3b74284807f1e910376028802700c203242b58f6d0b121acc34186b1127a032e76e849b0895032603085890d661a0c5558edd077e126c31386b11aea032c2b7900c804f014401384af01f60372013c267023200443968005019221fc01389a8819300440028267023203242d0834d03360702064c011025a23f400282670232262414f81ed135101a6321818100d102f60218fff02d501a61af806880a3098c0648ab100c2069452281950232014449f814f039217ca028cab10eee22fc065857506a606540d28a45023202f4554850900a1032625782e5023a032c558860d0191069637f8023134e066c2d081951552069455881ab032624fa0d5c2cd023208840f541a59552008c4d3819b032a04641a689ff156206762bb836703221e720cac263032a24fc0ce8061039237943128dd3059a2ac437f81a5148a3e6c55441a5832a24fc3c2819b08022aa415983571fa106760ac86fe832b13fc7e586fe830f030c06d4169836a12fa0a6c5890d66189c0a5c1b11bc903665d48ea705a900366f281bf0019027e2878499061216240c38b23041a396c69b86b9013e19f42d886050da63c9c20e80c701b105261e48250822f081c0788332804b16243598627004a03fc0df852b094a3b047a1411385920bb2012c01104ce00ec01285890d7216c408b812502662624089898a82670a7c0f68004824b04944cc411797560044133803b0b121ae42d888ff11fa044e24f8ebe8223243447f8bd711f902366978f49133100960088025150600ea012c535094a02240128f42804f009c0464109804e1082076c02702d1036e0138da881b3009c30540d5804e16a205bc0270b4902a601385cc8107009c30e400f804e003a03dc0270b4d01e60138d9280ef2ca4022405b80e204647b685a106720d241038cbd00b601e4084807680f3009c49e89410a124104046834d10d901de5bd806680e3) (q (ReplayFast.packedGroup 6 0x16c4013800100162c24563896104a629aa00fc01d0b121acc31380010022002c00f82c90042116407b82eb007600144c78cfd0191008600f8567003a00bc020801f0ace008400e802f040e15fc1e683b309d9010601080191e85007e00e8021000200bc0bc8ea7003e051c08b81371cf237d46e8809103a900be01380010022002c0188065005e02fc69183d71372295c56e81b715c500be000800b005d007e7538021004e0004005845901ee042c09b803100ca007c1fc846b090a057405f802f95f2298c0688afe803f002c2c486b30d2a004475c803b000a3b4c4e2401d82f23a9c008812d01fe05640df81d9013a09c400085890d7216c401380110076001400e8443011a044200ec001002200ec4c588ff026626da000c0210022002473280210b121acc31383390022019c0df8057000200240138011014202ac0608451049e080200dc5890d66189c35e864b0d6234d431c800e802f005c4918473111e3e5c43e4017935e26dc7cb898a801f01b46f2400b801601d40338059006a16243598683001601d40338353001e006c00b8091021630340b58459004e06047c4801d052e098411e848901623cb4235401d8b121af432586b90b620e0c0c78a728037006c22c80f7004e162435986270d0600440078edb1f1215740bd401b8b121acc34183bf096215740088edd000a002c03a80670c4e3a9c1a984af08360c9417580f70d6a007c2448483011e02cc10181d6801f002c257800f0136162435986830c4e006c349801d037e12dc74f83db04be0efc3c8857f022600ba00ec2b50102007200dc067037e31ec0088067037e1a82007c00f03f2019c2c481bf0d6631ec34184b3092e0f6c12f857f05b615a2007c05900160d4c00d85890d661a0c313804105b6003c76e83bf08b203dc6a8898b19fa26da020c0410036162400886b30d2a1a0c00583530282003c76e850901ce2dc47bb841f02850106020800b06a6004400740418b121acc3418e9f037e2f744db85890d661a0c76e83bf0936162435986b1037a39f2017c06f0ad1006e005802f06a60484005802f003600d4528402f805e05340f1402f80ce06fc2c486b30d063a7c005801b18e6293a00dc01b005e053456b80930eb62b32017c01b002226da00dcd730d7a192c3588d35001608fc00d878d156e360c6718df31f2611ec23c80c300c5006e6b986b11a6a1acc31c868300163b7474f83bf037e019c1a98da50242079401d400f8b121acc31c8627000a293c0348ad28017003c005809b0036004419c85890d66189c5ac814b0009006e007800b0582026c19c85890d661a0c74f81bf0df2019a007c00f0b121acc34186b10022006c0bf89730ad6032c007896b0037006c00785890d66189c3418d5101ee00bc2ec896e805f006c005809b0b121acc3138de5039a003c6a883390c721a0c3588309095e15ac054807b008200ba03dc5890d661a542848b710d6e3dda020c207197a062471c8e0501c603b200dc00b01360ce4008800f121a027c4828207197a001404d85890d7216c4359869506120dec7a48c1f008207b2007c00b0136162435986950d0630e4007801b00220ce4002825f1dba1424285850713aa081c65e86510e3a180c20583a70cce0ff200dc5890d6630e4139400f802216243598c390d2a40fc002400b801e002c7b68082801f003c492800b001e004447d80590b121acc35c86610d0624bc3ad8119125609ac2588027010a006a007c00b0106162435e864b0d7216c400580a312e6003c1518383018a14f2007c00b0b121acc31c86bd0c96028c16680f500fe189c6a880cf0d06036463d81cd038a1c8c4b980dd00f61ae42d8814101b60494084800f0a7210fc4a6400f801601fc2c486b30c4e3544067872318f607340e2868301b2003c30880d50bde25cc31c81410a1639d409d8e38821314ec084853c824b1c8c16680f501aa17bc09d834281eb0d741bf816d0685037614d835a81b30d1c01340cf81f21fca054c49d04ca4032051cc7b0b121af432586b11a6a1acc31c807f00db05041af8643192a326c80d8d831be6030c07183d90be218443118e7519fa0a9a005c07f00da1a0c04980a3019e0efc22c810d01520464005894d128e06dc4a240a380da30e405140cf9dba3c7a054c0a31eda024c3ad892a81470044005c0930146033c054898b00162642067c9b713aa002e08c800a815302a42b5802707860862054c53511fe1cc44d7835f1b0a396c00586430cae34dc0e581c3030a062c21485170a42009c06e80a907820b6405b408380fe00442c486b90b6200ec04181251219020e02c85890d6600ec35c86610d0605042b5809f004e020c4c58991003604640d440858886069a041c5890d661a0c1a386bd0c961ac469a866506be360c6f98f930c8633f4797842902e61c4447f8119010612da03fc0110b121acc3418067037e01fc08c84b680ff07e403381bf0b121acc3138683095e12cc733855d05d226bc2bf81ae80c709d403c403596d6066c2d08193056a1f340ed819b0b42064c15a87cd0d4e009c0cd85a103260214009834d00220ad43e68357006a399403f83c3017a353c059829100c605447e6407f9576283413c89b480c7115c5bd819b0b42064c0428035069a0ad43e6816105ad004e5628b0b15c215d40098a690022272c1af82cd00c6) (ReplayFast.packedGroup 6 0x61a040c0810022003c0124081802202cc011801500020114020801f010a0d7c05983cf000a060c0668505196e020a03fc5f5037e1b12032c06900020724032407b803e0044020835f010901de07c80da80e3126c038853918b61a8c2058c6280e3103c622406b8ace159427484390919013e765800480870014012808501a201040768214806b0724619403181ee04343a9817e804302ec7e28317056e04dc0278260803f000c0188021003e1be419c82690f9900c600f86f906721f3401086ab069a066c018801104ce113c22680bd06f20a4411281f7080611aa018c03500050086008801f08ee00c419c800300861f341ab86a7004204e43a9804116a2020a018c01f0df2000a00fc01f055e000c5f5806b06f1007e018821307263a9c15785a105aa007c275843703e5001e003802480630b0401880d5008a010c6818393043e309c5cb8c9d025e37e4638406b9cca01c202dc17f01f6027a021c0f700b6000c7e6819b069a010c0b280f100ed016e07b845901ee000c7e6804f006a168469f8e6f1aca1f340528dce803704e42384007800e006a013c3f1004d01461e88026809b0f4c013403b8882009a01bc3c1004d008e1eb8026804300d406f401f8156046a007c00f002e05fa007c027003e0004007809e803f027c280804104ce353c0bf8027010a110c1af80b30aea007611980048037039c002817f008203cc041801d003600540428f3f0d0e1b341b8835706722fac001401d800a01040bf80cb0036021404483390002060c5d180028037016c1af855903d5003e22180410786002661180048007000c2398011013e00dc007801100363a9c004401b800611cc008809f006e028c15d86251d6a0112001c011003e013400d803b000600840288037003a15d4753802301ee11641df8b370002018614380048077013400d8ea7006e0d7c004803a809b007401b860d008900fe13380010392046436240218026021c13380010022007c0e4808d0192001408c803f1c01000e753803700420054026826700a2009c00180e30142023403086d30d1a19fc31386a5012a024c0088009013e011475a80a280c300542508004800701341338051004e005401b8473003a040c352867f00060012026c021002a00040308473010e004400f81c9023202bc02640618022008405080150002018404f406580220102028c08b08e60242010c021006f00dc23980588043009c00b802100222dac00a806508e6024404f80510125019600a8573011a022c01d850f088606ea010c027002a000424c8065004211cc077808a8043009c00a8091013a038c2878681020a348c1df81d307ea3ffc22c40178e6631cc009847300b2027c007c09306be003a009c0d90241003e0568044800b026c007847301b20014090807e800b005c0088005008a008403d857501020d7c01180f708b2196c1df80270272110c80d85c90c7604c40ba400f801e01fc0098017010201ac14f837d0c9216c404d818f004d004e00b808106be0082007c00f00d6056400080170102008403d857502e20d7c16681c9004618a46ea80f70302034a000c001002501de0008076808b000402240ed8002096a075c00104450056000801481d3000413e40e780023f0a072c0011ed1038e000826c80bf000402f40dd8002043a06cc001190d03560008c4681a300047da40cf80023eca065c0010e850326000870a818f000438d40c580021efa060c0010f8d02fe0008af2816700044e040a9800229e2051c00114190286000894a813f00044da409d80022aea04dc00115a1024e0008a528123000456a408f80021e4a046c0011195022e00088f2810f000443b40858002265a041c001130902060008a7480ff000458a407b80022bba03ac00113dd01be000897080db0004498406b800225b2034c00112e9019e0008a7c80c7000458d405980022b6202bc00115ed012e0008a36808300044f0403b800222c201bc00111ed00be0008956804b0004485402180022c6200fc0011119007600088d6803700044504017802e00d40074017800225b40088005002e004c0e4801b1bca18ac30c88ef15a2012c1868087008a03a4091829701fa0914590401b8002006c1ab81cf00d5006e0cd8001069a0504008800512da005c00981c9059a2c640c88de50c621b2431280371ba60a5c37c8339008a0394517401780020044002800f0336099c58a8017145e01ac58c8577069a0b340c886310d920c4454f8d6d032e07c400a84770a0a3f5c23540178002099c58a800f03360d34008800516321eec00d835703221b2454f80168037073c007401781120052007c00104ad002e000897112da14244ba40078002278408e817e800300041338011001e002c04540018002001c2c486b30c4e003c005801100ce06fc00d81af0afe379400b401b8b121acc313802501d6005e2c486b11a6a002c0008011002e00ea007c00b00ce077c0f080110246041c074400b8036056c00e85890d661a5431c80010022002c00780051206263c0b780c8801f002c00e85890d7a192c3588d350d6618e43138eb901ee196c09c801f001e2c142798960803f00040058a6509e624a200dc01d003e00840058001002200bc533801b007500be2c486b90b62009c000800b005e292c5eb8a64805f33f4008800b018e0012010c5890d72))) (q (ReplayFast.packedGroup 5 0x1ad40588239058e01f42e480688027002c009816b08ae00040048ea7001604f40c6401381e2011409e800900023a9c00f8e0702ae2ca422c8ec102be0f2c0168e6f044a06cc254400b800a00240008159003e11b4238810108ee0fe46a58f37005600a400c81490476049c2c78489008a059c70a8e07012e388c0a7815f0132005406a8ec9019e00e2004c00100123b0407b81bf02b2001400382ef002618ac2d880a100de002c07d853880270b34117808900a6018a004c30f00023a9c5a440018012005c009801f01d600d4002835f002601ec000805902320122009c01f002200d4000804500260104059800f004a15d400280e7008607d459c8015010614142bf820709d61b846a5846a8027007402c82cd0012000c0a08013007e01a200ec2cd0012000c0a0801d013a004c01f802e803b00240018035008e011429a80210002056c00e81c9018e009c09c89cf0c72012a013c57508da021c23b86c90d961b3c31386730c9635448088466803b009c6ea40098022007401b8009000201640328119186500de01a802500f6016c7ae817e8013007401a8009013a0284048829f008d002601a835f0002002405f80e50f4e009e7b281390d96021a00ec003008a009c007803500020d7c026809d011e02442ba8047009e00dc00e835f007614dc01e8596809f000401a835f00c10136007803506a608fc00480bf018a011c025835f0c7206444e781391cd5012e2ba835f0c8a1b2467185970b32030c0c2827508f201e2004c0090001009e010800100b2018c08c80fb004e19743418edd000900d6001801f006a0004049807700cd00d600f8093000200440428119003e00d40364021809a008400f820b06e603740af82108043013c026804b01d2081c1848081000211641df8059059a01fc0318c33038a017c02b805100ba073402283cf0afe03ec04580f9016e180c0fd8cbd037e106c19280c1004213c428280710009008600f8567095604040108116811735443c5862b0d4a19ec29c84b10a0a362a025c003009a015c060801f00ce011404083cf000203dc6a8862b0c4a19ec31783810096016408c8f07002a1a7c6c7404d808a013c00f800300020134049801f00ef0504009800901510136001804f010205040008013009a027405f8009823203ec004404d86be0132027c081059a0004027807681133e6c00240878aea31042cc4077803e020400080eb00da00bc0348045009b011c2ba805d009a014401e85990b2e11dc23d827508da04e43d38c850ea607140e680c300ed011e08a8237008d00f636486cf0c4e18e43258de51aa2381480d8ce3038a00f407c826f02da) (q (ReplayFast.packedGroup 3 0x2cea009c139001b0004003850108da121c6a0400b8006000402c80c102b2018c004c0fb008a00040038ccb06a6140426f848709223f5423680d701e20154829845700e600ca003c0110002099c003801f00ce0214036800d000202a41668005045e02e403a8009002a3e5404c8e790afe081c25281bf00d63ccc5c88d4b0035002601180b4800f000c00480011d4e002c09e80d72086001c2c884911d4e0004005813d01ae001c0048149098a1644009816b090e387423580a70805004e00480011d4e002c09e80d7023d001e00580f1008a007c09c800102b2001c004801303020664244815302aa11ac22c8ec10806) (ReplayFast.packedGroup 2 0x1100060004133801f000a02a40498ea70011001600280070016003c000850100060d4c1af82cd001a071c116801301c10036005800306be001c1a9800f003e00041338501001a04e407880450b921d4c0708031025604c46e884590d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23207 : (runProg 6 (evenMask 217) (s23207,get4 s23207 0) p23207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h109 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4794 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R (R Z5453 u100 100) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u109 Z1908 109),Z7100,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3498⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4941 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2426 u48 48),Z7433,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3775⟩,⟨⟨(R Z462 u42 42),(R Z5199 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1337 u122 122),(R Z5857 u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u126 Z2816 126),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4099⟩,⟨⟨Z758,(R Z5323 u117 117),Z758,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6841 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4832 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R Z5497 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),(R (R Z7165 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3548⟩,⟨⟨(R u71 Z318 71),(R Z4964 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1198,(R Z5699 u100 100),Z1198,Z1198⟩,⟨(R u57 Z2518 57),(R Z7502 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3826⟩,⟨⟨Z515,(R Z5221 u127 127),Z515,Z515⟩,⟨Z1384,Z6720,Z1384,Z1384⟩,⟨Z2843,(R (R Z7830 u52 52) u116 116),Z2843,Z2843⟩,(R Z4248 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5358 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1657,Z6906,Z1657,Z1657⟩,(R u126 (R u112 Z3306 112) 126),(R (R Z4613 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5594 u100 100) u117 117),Z1077,Z1077⟩,⟨Z2036,Z7220,Z2036,Z2036⟩,Z3613⟩,⟨⟨(R u7 Z341 7),(R (R Z5001 u100 100) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),(R (R Z5739 u102 102) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7616 u52 52) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3868⟩,⟨⟨Z652,(R (R Z5257 u100 100) u127 127),Z652,Z652⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6758,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2908,(R Z4307 u124 124)⟩,⟨⟨Z869,(R (R Z5388 u107 107) u124 124),Z869,Z869⟩,⟨Z1715,(R Z6995 u28 28),Z1715,Z1715⟩,Z3357,(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R Z5624 u107 107) u127 127),Z1123,Z1123⟩,⟨(R Z2210 u44 44),(R (R Z7263 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3656⟩,⟨⟨(R u1 Z389 1),(R Z5045 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5805 u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2657,Z7705,Z2657,Z2657⟩,(R Z3990 u76 76)⟩,⟨⟨Z695,(R Z5302 u127 127),Z695,Z695⟩,⟨Z1558,Z6795,Z1558,Z1558⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4422 u100 100)⟩,⟨⟨(R u84 Z903 84),(R (R Z5417 u124 124) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7048,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3427,(R Z4769 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4798 u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5460 u102 102) u117 117),Z961,Z961⟩,⟨Z1928,(R Z7118 u28 28),Z1928,Z1928⟩,Z3505⟩,⟨⟨Z268,(R Z4948 u117 117),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5674 u100 100) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7446 u28 28),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3783⟩,⟨⟨Z483,Z5205,Z483,Z483⟩,⟨Z1341,(R Z5861 u127 127),Z1341,Z1341⟩,⟨Z2827,(R (R Z7774 u52 52) u116 116),Z2827,Z2827⟩,Z4111⟩,⟨⟨Z770,(R Z5340 u100 100),Z770,Z770⟩,⟨Z1637,Z6851,Z1637,Z1637⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4836 u76 76) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5501 u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z7178 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3566⟩,⟨⟨(R u71 Z325 71),Z4985,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5703 u100 100) u117 117) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2542 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3830⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z5241,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1388,(R Z6738 u28 28),Z1388,Z1388⟩,(R (R Z2872 u117 117) u127 127),Z4255⟩,⟨⟨(R u1 Z827 1),(R (R Z5362 u100 100) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),(R Z6922 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z3323,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5599 u102 102) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),(R Z7228 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3617⟩,⟨⟨(R u71 Z361 71),(R Z5009 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R Z5743 u102 102) u117 117),Z1235,Z1235⟩,⟨Z2613,(R (R (R Z7650 u28 28) u52 52) u116 116),Z2613,Z2613⟩,Z3882⟩,⟨⟨Z657,(R Z5265 u102 102),Z657,Z657⟩,⟨(R u126 Z1539 126),Z6763,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2924,(R Z4334 u107 107)⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨(R u106 Z1746 106),Z7001,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3380,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4903 u76 76) u124 124) u127 127),Z156,Z156⟩,⟨Z1127,(R Z5641 u124 124),Z1127,Z1127⟩,⟨(R u109 Z2336 109),Z7273,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3665⟩,⟨⟨(R u1 Z402 1),(R Z5049 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5809 u107 107) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2661 u116 116),(R Z7734 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z703 u110 110),(R Z5306 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u29 Z1568 29),(R (R Z6804 u52 52) u116 116),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z4451⟩,⟨⟨Z907,Z5437,Z907,Z907⟩,⟨Z1819,(R Z7058 u28 28),Z1819,Z1819⟩,Z3441,(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4807 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),(R Z5475 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R Z7131 u28 28),Z1937,Z1937⟩,Z3524⟩,⟨⟨Z290,Z4953,Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R (R Z7459 u52 52) u116 116),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3789⟩,⟨⟨(R Z487 u76 76),(R Z5210 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5867 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2832,(R (R Z7796 u52 52) u116 116),Z2832,Z2832⟩,Z4189⟩,⟨⟨(R Z782 u48 48),Z5347,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1646,(R (R Z6872 u52 52) u116 116),Z1646,Z1646⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4843 u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1038 29),(R (R Z5505 u117 117) u127 127),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2016 71),Z7203,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3574⟩,⟨⟨(R u71 Z332 71),(R Z4989 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7541,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z557,(R Z5245 u124 124),Z557,Z557⟩,⟨Z1392,(R (R Z6746 u52 52) u116 116),Z1392,Z1392⟩,(R Z2876 u127 127),(R Z4269 u102 102)⟩,⟨⟨(R u65 Z847 65),(R (R Z5369 u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1680,(R Z6972 u28 28),Z1680,Z1680⟩,Z3335,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4891 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z5605 u102 102),Z1103,Z1103⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7248 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3635⟩,⟨⟨(R u71 Z365 71),(R Z5024 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5748 u102 102) u117 117) u124 124),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2634 u52 52),(R (R Z7671 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u46 Z670 46),(R Z5280 u107 107),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u126 Z1545 126),Z6772,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2928,Z4350⟩,⟨⟨(R Z887 u20 20),Z5409,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1767,(R (R Z7029 u52 52) u116 116),Z1767,Z1767⟩,Z3386,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4928 u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1135 7),(R Z5646 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z7292 u52 52) u116 116),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3716⟩,⟨⟨(R u65 Z424 65),(R (R Z5053 u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1317,Z1317⟩,⟨Z2665,(R Z7742 u28 28),Z2665,Z2665⟩,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z5310 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z6827 u52 52) u116 116),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u57 Z3022 57),(R Z4463 u124 124)⟩,⟨⟨Z917,(R Z5442 u127 127),Z917,Z917⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7072 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3447,(R (R Z4782 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4811 u76 76) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R (R Z5480 u107 107) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1977,(R (R Z7143 u52 52) u116 116),Z1977,Z1977⟩,Z3531⟩,⟨⟨(R Z297 u102 102),Z4960,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1184,(R Z5695 u100 100),Z1184,Z1184⟩,⟨(R u57 Z2509 57),Z7469,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3806⟩,⟨⟨Z500,Z5217,Z500,Z500⟩,⟨Z1373,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1373,Z1373⟩,⟨Z2837,(R (R Z7817 u52 52) u116 116),Z2837,Z2837⟩,Z4231⟩,⟨⟨(R u112 Z799 112),(R Z5351 u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1653,(R Z6891 u28 28),Z1653,Z1653⟩,(R (R Z3234 u61 61) u64 64),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5587 u100 100) u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z7210,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3591⟩,⟨⟨(R u7 Z337 7),(R Z4997 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R (R Z5722 u102 102) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2592,(R Z7592 u28 28),Z2592,Z2592⟩,Z3862⟩,⟨⟨Z599,(R Z5252 u100 100),Z599,Z599⟩,⟨(R u84 Z1425 84),(R Z6754 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4297 u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z5384 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R (R Z6990 u52 52) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3351,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4895 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5620 u107 107),Z1114,Z1114⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z7252 u28 28),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3649⟩,⟨⟨(R u71 Z369 71),(R (R Z5028 u107 107) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2651,(R Z7692 u28 28),Z2651,Z2651⟩,(R Z3974 u76 76)⟩,⟨⟨Z684,(R (R Z5284 u107 107) u127 127),Z684,Z684⟩,⟨(R u29 Z1554 29),Z6786,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u57 Z2941 57),(R Z4356 u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R Z5413 u117 117) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1787,(R Z7043 u28 28),Z1787,Z1787⟩,Z3415,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5650 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2418,(R (R Z7351 u52 52) u116 116),Z2418,Z2418⟩,Z3752⟩,⟨⟨Z443,Z5193,Z443,Z443⟩,⟨Z1326,(R Z5853 u117 117),Z1326,Z1326⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7751 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5315 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6834,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u57 Z3032 57),(R (R Z4479 u100 100) u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z5449 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z7084,Z1871,Z1871⟩,Z3472,(R (R Z4787 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4795 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z948 84),(R (R Z5455 u102 102) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7106,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3500⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4943 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5660 u100 100) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 (R u109 Z2429 109) 112),(R (R Z7442 u52 52) u116 116),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,Z3776⟩,⟨⟨Z472,Z5202,Z472,Z472⟩,⟨(R Z1338 u122 122),(R (R Z5858 u117 117) u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4103⟩,⟨⟨Z759,Z5324,Z759,Z759⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4833 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5498 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1993 7),Z7166,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3550⟩,⟨⟨(R u71 Z319 71),(R Z4965 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R (R Z5700 u100 100) u124 124),Z1202,Z1202⟩,⟨(R u57 Z2524 57),(R (R Z7510 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3827⟩,⟨⟨Z519,(R Z5235 u100 100),Z519,Z519⟩,⟨Z1385,(R (R Z6729 u52 52) u116 116),Z1385,Z1385⟩,⟨Z2848,(R (R Z7832 u52 52) u116 116),Z2848,Z2848⟩,(R Z4249 u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5359 u100 100) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,(R Z6907 u28 28),Z1658,Z1658⟩,Z3318,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4856 u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5595 u100 100),Z1079,Z1079⟩,⟨Z2042,(R (R Z7225 u52 52) u116 116),Z2042,Z2042⟩,Z3614⟩,⟨⟨(R u7 Z342 7),(R (R Z5003 u102 102) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5740 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7633 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3875⟩,⟨⟨Z653,(R (R Z5259 u102 102) u107 107),Z653,Z653⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6759,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,Z2913,(R Z4308 u124 124)⟩,⟨⟨Z871,(R (R Z5389 u107 107) u127 127),Z871,Z871⟩,⟨Z1724,(R Z6996 u28 28),Z1724,Z1724⟩,Z3372,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,Z5638,Z1124,Z1124⟩,⟨(R Z2212 u44 44),Z7265,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3658⟩,⟨⟨(R u1 Z392 1),(R Z5046 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5806 u107 107) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2658,Z7707,Z2658,Z2658⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z700 u110 110),(R Z5303 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1559,Z6798,Z1559,Z1559⟩,(R u121 Z2955 121),(R Z4434 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z5431 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7050,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3428,(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4800 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R Z5461 u102 102),Z969,Z969⟩,⟨(R u46 Z1929 46),(R (R Z7126 u52 52) u116 116),(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3517⟩,⟨⟨Z269,Z4949,Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R Z5675 u100 100) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2489 112),(R Z7448 u28 28),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3784⟩,⟨⟨(R u106 Z484 106),(R Z5206 u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1355,(R (R Z5862 u124 124) u127 127),Z1355,Z1355⟩,⟨Z2828,Z7777,Z2828,Z2828⟩,(R Z4113 u124 124)⟩,⟨⟨Z775,(R Z5341 u102 102),Z775,Z775⟩,⟨Z1640,(R (R Z6854 u52 52) u116 116),Z1640,Z1640⟩,(R u126 Z3201 126),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4837 u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5502 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2007 71),(R Z7192 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3568⟩,⟨⟨(R u71 Z326 71),Z4986,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2547 121),Z7531,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨Z547,Z5242,Z547,Z547⟩,⟨Z1389,Z6741,Z1389,Z1389⟩,(R (R Z2873 u117 117) u127 127),Z4263⟩,⟨⟨(R u65 Z840 65),(R (R Z5364 u102 102) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R Z6936 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3325,(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5602 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2054 u48 48),Z7237,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3619⟩,⟨⟨(R u71 Z362 71),(R (R Z5010 u102 102) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),(R (R Z5745 u102 102) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2629,(R Z7651 u28 28),Z2629,Z2629⟩,Z3883⟩,⟨⟨Z663,(R (R Z5266 u102 102) u124 124),Z663,Z663⟩,⟨(R u126 Z1541 126),Z6766,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2925 u116 116),(R Z4335 u107 107)⟩,⟨⟨Z883,(R Z5406 u124 124),Z883,Z883⟩,⟨(R u106 Z1758 106),(R (R Z7007 u52 52) u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3382,(R Z4735 u76 76)⟩⟩,⟨⟨⟨Z159,Z4922,Z159,Z159⟩,⟨Z1128,(R Z5642 u127 127),Z1128,Z1128⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R Z7276 u52 52) u116 116),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3672⟩,⟨⟨(R u65 Z415 65),(R Z5050 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5810 u107 107) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2662 u116 116),(R Z7736 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z704 u110 110),(R Z5307 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u29 Z1569 29),(R Z6808 u28 28),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u57 Z3019 57),(R Z4453 u117 117)⟩,⟨⟨Z908,(R Z5439 u117 117),Z908,Z908⟩,⟨Z1822,Z7061,Z1822,Z1822⟩,Z3443,(R Z4779 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4808 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R (R Z5477 u107 107) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1939 46),(R Z7132 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3527⟩,⟨⟨Z294,(R Z4954 u100 100),Z294,Z294⟩,⟨(R u71 Z1174 71),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 Z2500 112),Z7461,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3801⟩,⟨⟨Z496,(R Z5211 u102 102),Z496,Z496⟩,⟨(R Z1364 u28 28),(R (R Z5868 u124 124) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2833,(R (R Z7801 u52 52) u116 116),Z2833,Z2833⟩,Z4191⟩,⟨⟨(R Z783 u48 48),(R Z5348 u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1649,(R (R Z6876 u52 52) u116 116),Z1649,Z1649⟩,Z3231,(R (R Z4545 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4844 u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5506 u124 124),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z7204,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3575⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4990 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1217,(R (R Z5719 u102 102) u107 107),Z1217,Z1217⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7547,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5246 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1393,Z6748,Z1393,Z1393⟩,(R (R Z2877 u117 117) u127 127),(R Z4278 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5370 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6973,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3337,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4892 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,(R (R Z5606 u102 102) u124 124),Z1107,Z1107⟩,⟨(R u57 Z2097 57),(R Z7249 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3642⟩,⟨⟨(R u71 Z366 71),(R (R Z5025 u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2635 u52 52),(R (R Z7676 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3915⟩,⟨⟨Z679,(R (R Z5281 u107 107) u117 117),Z679,Z679⟩,⟨(R u126 Z1546 126),Z6774,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2929 u116 116),Z4351⟩,⟨⟨(R Z888 u20 20),(R Z5410 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1770,(R (R Z7036 u52 52) u116 116),Z1770,Z1770⟩,Z3388,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4933 u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1137 7),(R Z5647 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7297 u28 28),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3719⟩,⟨⟨(R u65 Z427 65),(R Z5054 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R (R Z5814 u107 107) u124 124),Z1319,Z1319⟩,⟨Z2735,(R Z7743 u28 28),Z2735,Z2735⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z5311 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6828,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u57 Z3029 57),(R Z4465 u127 127)⟩,⟨⟨Z928,(R (R Z5443 u100 100) u102 102),Z928,Z928⟩,⟨(R (R Z1842 u44 44) u52 52),Z7077,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3469,(R (R Z4783 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4812 u76 76) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),Z5494,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1981 7),Z7153,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3534⟩,⟨⟨(R Z298 u102 102),Z4961,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1191,(R (R Z5696 u100 100) u124 124),Z1191,Z1191⟩,⟨(R u57 Z2512 57),(R (R Z7472 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3809⟩,⟨⟨Z503,(R Z5218 u117 117),Z503,Z503⟩,⟨Z1374,(R (R Z5872 u124 124) u127 127),Z1374,Z1374⟩,⟨Z2838,Z7824,Z2838,Z2838⟩,(R Z4245 u124 124)⟩,⟨⟨(R u112 Z800 112),(R (R Z5352 u100 100) u102 102),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1654,(R (R Z6899 u52 52) u116 116),Z1654,Z1654⟩,(R Z3237 u61 61),(R Z4609 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4848 u76 76) u100 100) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5589 u100 100) u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z7213 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3593⟩,⟨⟨(R u7 Z338 7),(R (R Z4998 u100 100) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1222,Z1222⟩,⟨Z2596,(R Z7594 u28 28),Z2596,Z2596⟩,Z3863⟩,⟨⟨(R Z621 u45 45),(R Z5253 u100 100),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1431 84),Z6755,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4299 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5385 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z6992 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3352,(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4896 u76 76) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R Z5621 u107 107) u117 117),Z1118,Z1118⟩,⟨Z2202,(R Z7254 u28 28),Z2202,Z2202⟩,Z3651⟩,⟨⟨(R u71 Z370 71),Z5042,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z5802 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2652,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2652,Z2652⟩,(R Z3982 u76 76)⟩,⟨⟨Z686,(R Z5299 u117 117),Z686,Z686⟩,⟨(R u29 Z1555 29),Z6788,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u57 Z2945 57),Z4358⟩,⟨⟨Z897,(R (R Z5414 u117 117) u127 127),Z897,Z897⟩,⟨Z1788,Z7044,Z1788,Z1788⟩,Z3417,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4937,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5651 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2420,(R Z7355 u28 28),Z2420,Z2420⟩,Z3754⟩,⟨⟨Z446,Z5195,Z446,Z446⟩,⟨Z1328,Z5854,Z1328,Z1328⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4055⟩,⟨⟨(R u7 Z722 7),(R Z5316 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R (R Z6837 u52 52) u116 116),Z1606,Z1606⟩,(R u57 Z3033 57),(R Z4492 u100 100)⟩,⟨⟨(R Z941 u20 20),(R (R Z5450 u100 100) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1877,Z7088,Z1877,Z1877⟩,Z3488,(R (R Z4788 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4796 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R Z5458 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,Z7107,Z1925,Z1925⟩,Z3501⟩,⟨⟨Z247,Z4946,Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z7444 u28 28),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3778⟩,⟨⟨(R u106 Z473 106),Z5203,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1339 u122 122),(R (R Z5859 u117 117) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2825,Z7769,Z2825,Z2825⟩,(R Z4107 u117 117)⟩,⟨⟨Z764,(R Z5325 u124 124),Z764,Z764⟩,⟨Z1634,Z6848,Z1634,Z1634⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4834 u76 76) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5499 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),(R (R Z7170 u52 52) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3563⟩,⟨⟨(R u71 Z321 71),(R Z4979 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R (R Z5701 u100 100) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2535 121),(R (R Z7520 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3828⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5236 u102 102),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1386,Z6731,Z1386,Z1386⟩,⟨Z2857,(R (R Z7848 u52 52) u116 116),Z2857,Z2857⟩,(R Z4251 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5360 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R (R Z6915 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3319,(R (R Z4615 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5596 u100 100) u124 124),Z1082,Z1082⟩,⟨Z2043,Z7226,Z2043,Z2043⟩,Z3615⟩,⟨⟨(R u7 Z343 7),(R Z5007 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R (R Z5741 u102 102) u124 124),Z1228,Z1228⟩,⟨(R Z2611 u122 122),(R (R Z7641 u52 52) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3880⟩,⟨⟨Z654,(R Z5263 u102 102),Z654,Z654⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6761,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,Z2914,(R Z4322 u100 100)⟩,⟨⟨Z873,Z5403,Z873,Z873⟩,⟨Z1728,(R (R (R Z6999 u28 28) u52 52) u116 116),Z1728,Z1728⟩,Z3373,(R (R Z4731 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4901 u76 76) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R Z5639 u117 117),Z1125,Z1125⟩,⟨(R Z2213 u44 44),Z7267,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3661⟩,⟨⟨(R u1 Z398 1),(R Z5047 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R Z5807 u107 107) u117 117),Z1288,Z1288⟩,⟨Z2659,Z7713,Z2659,Z2659⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R Z701 u110 110),Z5304,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1560,Z6799,Z1560,Z1560⟩,(R u121 Z2957 121),(R Z4436 u107 107)⟩,⟨⟨(R u84 Z905 84),(R Z5432 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7051 u52 52) u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3433,(R (R Z4773 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4801 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R (R Z5462 u102 102) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R Z7128 u28 28),Z1931,Z1931⟩,Z3519⟩,⟨⟨Z270,(R Z4950 u124 124),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7450 u28 28),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3786⟩,⟨⟨(R u106 Z485 106),(R Z5207 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1358,(R (R Z5864 u117 117) u124 124),Z1358,Z1358⟩,⟨Z2829,(R (R Z7780 u52 52) u116 116),Z2829,Z2829⟩,(R Z4114 u124 124)⟩,⟨⟨Z779,(R Z5343 u107 107),Z779,Z779⟩,⟨Z1643,(R (R Z6861 u52 52) u116 116),Z1643,Z1643⟩,(R u126 Z3203 126),(R (R Z4537 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5503 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z7197,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R Z4987 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,(R (R Z5705 u100 100) u124 124),Z1210,Z1210⟩,⟨(R u121 Z2548 121),(R (R Z7537 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩,⟨⟨Z548,(R Z5243 u117 117),Z548,Z548⟩,⟨Z1390,Z6743,Z1390,Z1390⟩,(R Z2874 u117 117),(R Z4265 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5367 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1674 1),(R (R Z6957 u52 52) u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z3326,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4889 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5603 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u112 Z2064 112),(R Z7238 u28 28),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3620⟩,⟨⟨(R u71 Z363 71),(R (R Z5011 u102 102) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5746 u102 102) u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2632,Z7652,Z2632,Z2632⟩,Z3884⟩,⟨⟨(R u46 Z665 46),(R (R Z5267 u102 102) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1542 126),(R Z6769 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2926 u116 116),Z4346⟩,⟨⟨Z884,(R Z5407 u127 127),Z884,Z884⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7014 u52 52) u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3384,(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4925 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,(R Z5643 u117 117),Z1129,Z1129⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R Z7285 u52 52) u116 116),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3689⟩,⟨⟨(R u65 Z418 65),(R Z5051 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5811 u107 107) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2663 u116 116),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5308 u117 117) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1571,(R (R Z6816 u52 52) u116 116),Z1571,Z1571⟩,(R u57 Z3020 57),(R Z4455 u117 117)⟩,⟨⟨Z910,Z5440,Z910,Z910⟩,⟨Z1825,Z7063,Z1825,Z1825⟩,Z3445,(R (R Z4780 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4809 u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R Z5478 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1942 46),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z3528⟩,⟨⟨(R Z295 u102 102),(R Z4955 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5693 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z7463,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3803⟩,⟨⟨Z497,(R Z5213 u107 107),Z497,Z497⟩,⟨(R Z1365 u28 28),(R (R Z5869 u117 117) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2834,(R (R Z7810 u52 52) u116 116),Z2834,Z2834⟩,Z4195⟩,⟨⟨(R Z784 u48 48),Z5349,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1650,(R (R Z6881 u52 52) u116 116),Z1650,Z1650⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4546 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z5507 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R Z7205 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3579⟩,⟨⟨(R u7 Z335 7),(R (R Z4993 u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),(R (R Z5720 u102 102) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7550 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3860⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5247 u100 100) u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1421,Z6752,Z1421,Z1421⟩,Z2878,Z4291⟩,⟨⟨(R u65 Z851 65),(R (R Z5371 u102 102) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z6980 u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3339,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z4893 u76 76) u127 127),Z88,Z88⟩,⟨Z1108,(R (R Z5607 u102 102) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2099 57),(R Z7250 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3644⟩,⟨⟨(R u71 Z367 71),(R Z5026 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1251 57),(R (R Z5750 u102 102) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2637 u52 52),(R Z7688 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z3927 u100 100)⟩,⟨⟨Z680,(R Z5282 u107 107),Z680,Z680⟩,⟨(R Z1547 u93 93),(R Z6783 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R Z2930 u116 116),(R Z4353 u117 117)⟩,⟨⟨(R u84 Z891 84),(R Z5411 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1771,Z7041,Z1771,Z1771⟩,Z3390,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4934,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5648 u117 117) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u46 (R (R Z2370 u42 42) u45 45) 46) u48 48),(R (R Z7305 u52 52) u116 116),(R (R u46 (R (R Z2370 u42 42) u45 45) 46) u48 48),(R (R u46 (R (R Z2370 u42 42) u45 45) 46) u48 48)⟩,Z3742⟩,⟨⟨(R u65 Z430 65),(R Z5055 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5815 u107 107) u127 127),Z1320,Z1320⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R Z5312 u124 124) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6831,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u57 Z3030 57),(R (R Z4477 u100 100) u107 107)⟩,⟨⟨Z932,(R (R Z5445 u100 100) u107 107),Z932,Z932⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7080 u52 52) u116 116),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3470,(R Z4784 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4826 u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5495 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),(R (R Z7156 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3545⟩,⟨⟨(R u7 Z314 7),(R Z4962 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,(R (R Z5697 u100 100) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2515 57),(R (R Z7488 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩,⟨⟨Z509,Z5219,Z509,Z509⟩,⟨Z1375,Z6717,Z1375,Z1375⟩,⟨Z2839,(R (R Z7825 u52 52) u116 116),Z2839,Z2839⟩,(R Z4246 u124 124)⟩,⟨⟨(R u112 Z804 112),(R (R Z5354 u100 100) u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1655,Z6903,Z1655,Z1655⟩,(R u126 (R u112 Z3304 112) 126),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4853 u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5592 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2030,Z7214,Z2030,Z2030⟩,Z3594⟩,⟨⟨(R u7 Z339 7),(R Z4999 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R (R Z5724 u102 102) u107 107) u127 127),Z1223,Z1223⟩,⟨Z2605,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2605,Z2605⟩,Z3864⟩,⟨⟨(R u109 Z632 109),(R (R Z5254 u100 100) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6756,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4304⟩,⟨⟨Z859,(R (R Z5386 u107 107) u117 117),Z859,Z859⟩,⟨(R u65 Z1704 65),(R Z6993 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3353,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4897 u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z5622 u107 107),Z1119,Z1119⟩,⟨Z2207,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2207,Z2207⟩,Z3653⟩,⟨⟨Z386,(R Z5043 u117 117),Z386,Z386⟩,⟨(R u121 Z1270 121),(R (R Z5803 u107 107) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2655,(R Z7696 u28 28),Z2655,Z2655⟩,(R Z3985 u76 76)⟩,⟨⟨Z689,Z5300,Z689,Z689⟩,⟨(R u29 Z1556 29),(R (R Z6791 u52 52) u116 116),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u57 Z2946 57),(R Z4362 u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z5415 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z7046,Z1791,Z1791⟩,Z3422,(R (R Z4750 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4939,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5652 u124 124) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3756⟩,⟨⟨Z452,(R Z5196 u100 100),Z452,Z452⟩,⟨Z1331,(R Z5855 u124 124),Z1331,Z1331⟩,⟨(R u126 Z2809 126),(R Z7754 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4062⟩,⟨⟨(R u7 Z723 7),(R Z5318 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6839 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3034 57),(R Z4494 u100 100)⟩,⟨⟨(R Z942 u20 20),(R Z5451 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1893 u45 45),Z7090,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3489,(R (R Z4790 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4797 u76 76) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z952 84),(R Z5459 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1926 46),(R Z7108 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z3503⟩,⟨⟨Z267,Z4947,Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u108 Z2486 108) 112),(R Z7445 u28 28),(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3780⟩,⟨⟨(R u106 Z476 106),(R Z5204 u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1340 u122 122),(R Z5860 u124 124),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2826,Z7771,Z2826,Z2826⟩,Z4109⟩,⟨⟨Z769,(R Z5326 u127 127),Z769,Z769⟩,⟨Z1635,Z6849,Z1635,Z1635⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4835 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5500,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z7172 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3564⟩,⟨⟨(R u71 Z322 71),(R Z4982 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),(R (R Z5702 u100 100) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2541 121),(R Z7522 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3829⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5238 u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1387,Z6732,Z1387,Z1387⟩,Z2858,Z4253⟩,⟨⟨(R u1 Z825 1),(R (R Z5361 u100 100) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z6920,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3321,(R (R Z4618 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4858 u76 76) u102 102) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z5597 u100 100) u127 127),Z1088,Z1088⟩,⟨Z2049,Z7227,Z2049,Z2049⟩,Z3616⟩,⟨⟨(R u7 Z344 7),(R (R Z5008 u102 102) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1232,(R (R Z5742 u102 102) u127 127),Z1232,Z1232⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7645 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3881⟩,⟨⟨(R u46 Z656 46),(R (R Z5264 u102 102) u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z6762 u52 52) u116 116),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,Z2920,(R Z4326 u102 102)⟩,⟨⟨Z881,(R Z5404 u117 117),Z881,Z881⟩,⟨(R Z1734 u42 42),(R Z7000 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3375,(R (R Z4732 u124 124) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4902 u76 76) u127 127),Z141,Z141⟩,⟨Z1126,Z5640,Z1126,Z1126⟩,⟨(R Z2214 u44 44),(R (R Z7270 u52 52) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3663⟩,⟨⟨(R u1 Z401 1),Z5048,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1296,(R Z5808 u107 107),Z1296,Z1296⟩,⟨(R Z2660 u116 116),(R (R Z7716 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z702 u110 110),(R Z5305 u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u29 Z1566 29),Z6801,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u121 Z2962 121),Z4447⟩,⟨⟨(R u84 Z906 84),(R Z5434 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u107 107),Z7052,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3437,(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4802 u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R (R Z5463 u102 102) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u46 Z1935 46),(R Z7130 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z3521⟩,⟨⟨Z287,(R Z4951 u127 127),Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R Z5677 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 (R u108 Z2498 108) 112),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3787⟩,⟨⟨(R u106 Z486 106),Z5209,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1361,(R Z5866 u124 124),Z1361,Z1361⟩,⟨Z2830,(R (R Z7789 u52 52) u116 116),Z2830,Z2830⟩,(R Z4115 u124 124)⟩,⟨⟨(R Z780 u48 48),Z5346,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1644,(R (R Z6867 u52 52) u116 116),Z1644,Z1644⟩,(R u126 Z3208 126),(R (R Z4539 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1032 29),(R (R Z5504 u117 117) u124 124),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2013 71),(R (R Z7200 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3572⟩,⟨⟨(R u71 Z329 71),Z4988,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R (R Z5706 u100 100) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2560,Z7539,Z2560,Z2560⟩,Z3854⟩,⟨⟨Z551,Z5244,Z551,Z551⟩,⟨Z1391,Z6745,Z1391,Z1391⟩,(R (R Z2875 u117 117) u127 127),(R Z4266 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5368 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),(R (R Z6969 u52 52) u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3333,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4890 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5604 u102 102) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u112 Z2076 112),(R (R Z7246 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3629⟩,⟨⟨(R u71 Z364 71),(R Z5023 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R (R Z5747 u102 102) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2633,(R (R Z7658 u52 52) u116 116),Z2633,Z2633⟩,Z3886⟩,⟨⟨(R u46 Z667 46),(R Z5279 u107 107),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1544 126),Z6770,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2927 u116 116),Z4347⟩,⟨⟨(R Z885 u20 20),(R Z5408 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,(R (R Z7020 u52 52) u116 116),Z1765,Z1765⟩,Z3385,(R (R Z4740 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4926 u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5645 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z7290 u52 52) u116 116),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3696⟩,⟨⟨(R u65 Z421 65),(R (R Z5052 u117 117) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5812 u107 107) u117 117) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2664 u116 116),(R Z7740 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4039 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5309 u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z6818,Z1584,Z1584⟩,(R u57 Z3021 57),Z4459⟩,⟨⟨Z915,(R Z5441 u124 124),Z915,Z915⟩,⟨Z1831,Z7065,Z1831,Z1831⟩,Z3446,(R Z4781 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4810 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R (R Z5479 u107 107) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1947 u54 54),(R Z7136 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3530⟩,⟨⟨(R Z296 u102 102),(R Z4957 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R (R Z5694 u100 100) u117 117),Z1182,Z1182⟩,⟨Z2507,(R (R Z7466 u52 52) u116 116),Z2507,Z2507⟩,Z3805⟩,⟨⟨Z499,Z5216,Z499,Z499⟩,⟨Z1368,(R (R Z5870 u117 117) u127 127),Z1368,Z1368⟩,⟨Z2836,(R (R Z7815 u52 52) u116 116),Z2836,Z2836⟩,(R Z4218 u107 107)⟩,⟨⟨Z798,(R Z5350 u124 124),Z798,Z798⟩,⟨Z1652,(R (R Z6883 u52 52) u116 116),Z1652,Z1652⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4547 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4846 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u117 117),(R (R Z5508 u124 124) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z7208,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3589⟩,⟨⟨(R u7 Z336 7),(R Z4996 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7590 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5249 u100 100) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),Z6753,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2888,Z4295⟩,⟨⟨(R u65 Z853 65),(R (R Z5372 u102 102) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z6982 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3341,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4894 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,(R Z5619 u107 107),Z1109,Z1109⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7251 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3645⟩,⟨⟨(R u71 Z368 71),(R (R Z5027 u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z5751 u102 102) u127 127),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2638 u52 52),(R Z7690 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z3939 u107 107)⟩,⟨⟨Z683,(R (R Z5283 u107 107) u124 124),Z683,Z683⟩,⟨Z1553,Z6785,Z1553,Z1553⟩,(R u57 Z2939 57),(R Z4355 u117 117)⟩,⟨⟨(R u84 Z892 84),(R Z5412 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1773,Z7042,Z1773,Z1773⟩,Z3413,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4935 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2401,(R Z7333 u28 28),Z2401,Z2401⟩,Z3750⟩,⟨⟨Z440,(R (R Z5056 u124 124) u127 127),Z440,Z440⟩,⟨Z1325,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1325,Z1325⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7749 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u7 Z719 7),Z5314,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6832,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u57 Z3031 57),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z5448 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7083,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3471,(R Z4786 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4827 u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),Z5496,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),Z7157,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3546⟩,⟨⟨(R u7 Z317 7),Z4963,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R (R Z5698 u100 100) u117 117),Z1197,Z1197⟩,⟨(R u57 Z2516 57),Z7496,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3824⟩,⟨⟨Z514,(R Z5220 u124 124),Z514,Z514⟩,⟨Z1378,Z6719,Z1378,Z1378⟩,⟨Z2840,Z7826,Z2840,Z2840⟩,(R Z4247 u124 124)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5357 u100 100),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1656,Z6905,Z1656,Z1656⟩,(R u126 Z3305 126),(R Z4611 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4854 u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5593 u100 100),Z1076,Z1076⟩,⟨Z2033,(R Z7217 u28 28),Z2033,Z2033⟩,Z3596⟩,⟨⟨(R u7 Z340 7),(R (R Z5000 u100 100) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R Z5738 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7613,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3866⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5256 u100 100) u124 124),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u29 Z1461 29),Z6757,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2907,(R Z4306 u124 124)⟩,⟨⟨Z864,(R Z5387 u107 107),Z864,Z864⟩,⟨Z1712,(R Z6994 u28 28),Z1712,Z1712⟩,Z3355,(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4898 u76 76) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z5623 u107 107) u124 124),Z1121,Z1121⟩,⟨Z2209,(R Z7256 u28 28),Z2209,Z2209⟩,Z3654⟩,⟨⟨Z387,Z5044,Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5804 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2656,(R (R Z7703 u52 52) u116 116),Z2656,Z2656⟩,(R Z3987 u76 76)⟩,⟨⟨Z692,(R Z5301 u124 124),Z692,Z692⟩,⟨(R u29 Z1557 29),Z6794,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u57 Z2947 57),(R Z4363 u124 124)⟩,⟨⟨(R u84 Z902 84),(R Z5416 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,Z7047,Z1803,Z1803⟩,Z3425,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4940 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z7413 u28 28),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3763⟩,⟨⟨Z454,(R Z5197 u102 102),Z454,Z454⟩,⟨(R Z1336 u122 122),(R Z5856 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u126 Z2813 126),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z725 7),Z5321,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6840 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z3059 121),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u84 Z945 84),(R (R Z5452 u100 100) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1897 u45 45),Z7094,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3491,(R Z4793 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23207 ok23207)
