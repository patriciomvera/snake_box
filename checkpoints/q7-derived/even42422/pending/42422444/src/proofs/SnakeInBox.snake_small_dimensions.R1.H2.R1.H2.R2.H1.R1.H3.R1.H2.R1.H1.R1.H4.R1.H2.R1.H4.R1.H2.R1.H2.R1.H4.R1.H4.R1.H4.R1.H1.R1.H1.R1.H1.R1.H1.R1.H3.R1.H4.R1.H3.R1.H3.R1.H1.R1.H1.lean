import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s28035 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 94567328481320) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 6845808680) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412361) (lf 891803993939427366) (lf 53331750412361) (lf 53331750412361)) (lf 1859763)) (node (node (lf 1433745) (lf 1116994971498381370) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 837769592020877366) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 91270471270436) (lf 66526963769429) (lf 66526963769429)) (lf 3260687)) (node (node (lf 101165808402580) (lf 12214255656) (lf 101165808402580) (lf 101165808402580)) (node (lf 12819292319) (lf 8412697184591615311930) (lf 12819292319) (lf 12819292319)) (node (lf 53332555800657) (lf 6125012663782550487052) (lf 53332555800657) (lf 53332555800657)) (lf 3178821)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (node (lf 113263121064070) (lf 1026937270118940756) (lf 113263121064070) (lf 113263121064070)) (node (lf 66527500754985) (lf 999900283486847014) (lf 66527500754985) (lf 66527500754985)) (lf 3408249))) (node (node (node (lf 1597579) (lf 125353386082344) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 102157552558725185994768402) (lf 82473304375316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2039929)) (node (node (lf 3288604689) (lf 1053952273028038728) (lf 3288604689) (lf 3288604689)) (node (lf 12953526455) (lf 8043681236124437119030) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278171) (lf 118758396592166) (lf 51133398278171) (lf 51133398278171)) (lf 3211553)) (node (node (lf 2214846491) (lf 116559775957036) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118384) (lf 8412670166292385923136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 7453178241490100633620) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 125355399856260) (lf 125359358771296) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 136347495743574) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288167125515646877738) (lf 891820490707484740) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1105931))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365801) (lf 7822320301741961707564) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544182333624451366932) (lf 130851816718356) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 208915397443676)) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 8265123229802647207990) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 13289062470) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440941)) (node (node (lf 12819095707) (lf 12214648886) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 9150639008433912496192) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 909828290133966874) (lf 55531981545509) (lf 55531981545509)) (lf 3440993)) (node (node (lf 57727649128487) (lf 94564845453352) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246211) (lf 1117021358502264934) (lf 15772246211) (lf 15772246211)) (node (lf 1648378493358686254) (lf 999910174259544138) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12214255627))) (node (node (node (lf 1400971) (lf 1116992772206690358) (lf 1400971) (lf 1400971)) (node (lf 483379) (lf 1116987273641639980) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 93468823470106) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 10256777031044682629126) (lf 1117012563684425818) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356211743) (lf 8633941019886220738618) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 111063962566726) (lf 53332690034767) (lf 53332690034767)) (lf 3359035)) (node (node (lf 15101075617) (lf 119859653066816) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 8634103157169387765832) (lf 13490495621) (lf 13490495621)) (node (lf 57731273482311) (lf 8560054952304818077732) (lf 57731273482311) (lf 57731273482311)) (lf 3391851)) (node (node (lf 8633859947400709554314) (lf 900825483422728232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 13288562758) (lf 5436465227) (lf 5436465227)) (lf 974899) (lf 14630871130)))) (node (node (node (node (lf 548899) (lf 102258474024971) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 119853613269032) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 16443179088) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2007269)) (node (node (lf 1695883) (lf 1008911878707740736) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 837769593094619190) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 108862657576996) (lf 136904298930389) (lf 136904298930389)) (lf 3195157)) (node (node (lf 118759605141652) (lf 14227767336) (lf 118759605141652) (lf 118759605141652)) (node (lf 175926223028272) (lf 9150593969139103825978) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 6272631652368769122316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408201)) (node (node (lf 2751766563) (lf 136353669906516) (lf 2751766563) (lf 2751766563)) (node (lf 48933166964805) (lf 1117009263874326612) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 7969885243834116915238) (lf 57731139051561) (lf 57731139051561)) (lf 3506553))) (node (node (node (lf 7158066364012550996100) (lf 9328967720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 819749697026965548) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 91269397528596) (lf 14698569923) (lf 14698569923)) (lf 206716307046488)) (node (node (lf 11879456909) (lf 116557292945492) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 108863060230186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195173)) (node (node (lf 2080595991) (lf 125355869110316) (lf 2080595991) (lf 2080595991)) (node (lf 869298094524989600) (lf 1008911876090413120) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181492323) (lf 8560262109091584475156) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 56628003282983) (lf 15301656676) (lf 56628003282983) (lf 56628003282983)) (node (lf 1044953874296258756) (lf 1026940568653824090) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407411765419) (lf 1044943977549987910) (lf 131407411765419) (lf 131407411765419)) (lf 9060401163))) (node (node (node (lf 319495) (lf 837769590141796363) (lf 319495) (lf 319495)) (node (lf 35737416572945) (lf 8412616112101741101100) (lf 35737416572945) (lf 35737416572945)) (node (lf 117112149942421) (lf 93468555034646) (lf 117112149942421) (lf 117112149942421)) (lf 16376365244)) (node (node (lf 7748434236364146507923) (lf 123154631229526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 1008906378935009334) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810525) (lf 15570763880) (lf 1810525) (lf 1810525)) (lf 3211569)) (node (node (lf 14966841503) (lf 109963645616186) (lf 14966841503) (lf 14966841503)) (node (lf 55530236715075) (lf 954873079011115080) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134568226422340206628) (lf 8560036935707285307424) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3375461)) (node (node (lf 1333122667527872548) (lf 864791188308672552) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 8634058124478159274122) (lf 16442900502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1958095) (lf 12886007872))) (node (node (node (lf 1206973497100812292) (lf 954865384644313146) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 10335420442) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 12282159251) (lf 123154362843232) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 900822186901176378) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 127556637229126) (lf 15101321435) (lf 15101321435)) (lf 3506491)) (node (node (lf 2617548835) (lf 128655746220096) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 9150639012831959007304) (lf 14295801989) (lf 14295801989)) (node (lf 56631493189671) (lf 7969786163542802956324) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 26941055131685) (lf 1116998268757737512) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 16443490398) (lf 5302214727) (lf 5302214727)) (lf 811091) (lf 15301640199)))) (node (node (node (node (lf 1204357) (lf 116557292929064) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 1117015860944044072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 81373255860236) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 1433759) (lf 109960223178824) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 7822284278442500816950) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 127554355527716) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 10404369013426299748362) (lf 15301640232) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115691421873) (lf 9150639005135377612858) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212065) (lf 8560027917512914272268) (lf 123710025212065) (lf 123710025212065)) (lf 3244363)) (node (node (lf 6778331173) (lf 835670) (lf 6778331173) (lf 6778331173)) (node (lf 57730333745223) (lf 1117012562409111638) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 7969786166841337839658) (lf 136904835899593) (lf 136904835899593)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 136348770959400) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 837764094462738476) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 104463537258516) (lf 48933972369429) (lf 48933972369429)) (lf 1121531563521933496)) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 954863183406465078) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350227) (lf 12349472816) (lf 122610379350227) (lf 122610379350227)) (lf 3408169)) (node (node (lf 6375596055) (lf 102266795671606) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1116998268757917760) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 828753600967917590) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 88858040197222780681601030) (lf 16643981414) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127557845983430) (lf 9150639022727563657306) (lf 127557845983430) (lf 127557845983430)) (node (lf 129207784521898) (lf 1071975470918910040) (lf 129207784521898) (lf 129207784521898)) (lf 327691))) (node (node (node (lf 1630343) (lf 954863185621057590) (lf 1630343) (lf 1630343)) (node (lf 12953460911) (lf 954857684774584364) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 111060741341206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16040845503)) (node (node (lf 1243039678052057092) (lf 136348502523990) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855786745484361882) (lf 8634103147273783115830) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 118760007204926) (lf 15101305051) (lf 15101305051)) (lf 3424565)) (node (node (lf 53330676293649) (lf 123157785346106) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940559313576148996) (lf 1026930672914841672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474425541) (lf 999887084515360800) (lf 128108474425541) (lf 128108474425541)) (lf 3506533)) (node (node (lf 90068884478223274941366282) (lf 1026920777309929512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832672909) (lf 16443015204) (lf 14832672909) (lf 14832672909)) (lf 1949928) (lf 13422911560))) (node (node (node (lf 11610988677) (lf 981886979388424203) (lf 11610988677) (lf 11610988677)) (node (lf 837769598262853778) (lf 9150593961442522431532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 91270202834976) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 12416376981) (lf 1117015860944044043) (lf 12416376981) (lf 12416376981)) (node (lf 12953575599) (lf 8265096210403906191418) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 14898937936) (lf 14967070927) (lf 14967070927)) (lf 3326271)) (node (node (lf 6644097059) (lf 119860189937736) (lf 6644097059) (lf 6644097059)) (node (lf 56630151028807) (lf 1053958868151484500) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 101166076264484) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359091)) (node (node (lf 59926672416805) (lf 1117002666804314152) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 134700241387542) (lf 7449731143) (lf 7449731143)) (lf 2023669) (lf 835595)))) (node (node (node (node (lf 1335431) (lf 119855827861544) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 1117021358502264872) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 93467883945996) (lf 6107619411) (lf 6107619411)) (lf 7986667575)) (node (node (lf 1187857) (lf 1026930675263766600) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8633941017687197483062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 104464745218086) (lf 16711885001) (lf 16711885001)) (lf 3162395)) (node (node (lf 837756402512576650) (lf 100067101294636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557171377) (lf 900825485436059712) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714764448) (lf 7969786150348663422988) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342673)) (node (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 1117015860944044118) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 909828291610361904) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 954857684640038923) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 7822284272944942678060) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 9932767252) (lf 48933972254741) (lf 48933972254741)) (lf 1007675)) (node (node (lf 10134659219) (lf 1026937272601968724) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559963) (lf 1026920777310191670) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 118759067680816) (lf 121510733373595) (lf 121510733373595)) (lf 3260715)) (node (node (lf 10805829783) (lf 12214517814) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1008911876493148224) (lf 13624729795) (lf 13624729795)) (node (lf 1053967672365564066) (lf 8560054944608236683286) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3539291)) (node (node (lf 100067236438150) (lf 864785690750451752) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893198019) (lf 1117015860944093280) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 8191264204709729747014) (lf 1957999) (lf 1957999)) (lf 11543085067))) (node (node (node (lf 352267) (lf 1026920779659116598) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 9150539918246993887276) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 127553416003606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 15973728446)) (node (node (lf 1237015) (lf 1026940568519524363) (lf 1237015) (lf 1237015)) (node (lf 105565801365676) (lf 9150639002936354357302) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843421) (lf 13153992772) (lf 1843421) (lf 1843421)) (lf 3359031)) (node (node (lf 15100813471) (lf 136351925076026) (lf 15100813471) (lf 15100813471)) (node (lf 15369543875) (lf 981894676775387208) (lf 15369543875) (lf 15369543875)) (node (lf 1099005867797004484) (lf 6494019616045590200356) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424615)) (node (node (lf 129205167038635) (lf 102260353220648) (lf 129205167038635) (lf 129205167038635)) (node (lf 14765605004) (lf 2007224) (lf 14765605004) (lf 14765605004)) (lf 1900720) (lf 1106006))) (node (node (node (lf 81605370723245044590002182) (lf 102263641915450) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328146415636) (lf 9150638997438796218412) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287348809) (lf 108862389141536) (lf 53332287348809) (lf 53332287348809)) (lf 3326221)) (node (node (lf 12416458901) (lf 1053967666190827620) (lf 12416458901) (lf 12416458901)) (node (lf 12819325111) (lf 1026922976333447226) (lf 12819325111) (lf 12819325111)) (node (lf 53332690051161) (lf 130856380121176) (lf 53332690051161) (lf 53332690051161)) (lf 3440961)) (node (node (lf 15235063971) (lf 128656283091016) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 9150566961834990714964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 8781695104366632828964) (lf 66527500755045) (lf 66527500755045)) (lf 3506547)) (node (node (lf 11068532859376786243596) (lf 116555078336552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 1103490771363348516) (lf 16040714443) (lf 16040714443)) (lf 2023651) (lf 15704612970))))) (node (node (node (node (node (lf 286731) (lf 100064618266664) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 128649974693928) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 999890384996515878) (lf 53331750363153) (lf 53331750363153)) (lf 1728691)) (node (node (lf 1695889) (lf 900825487650652224) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 8043618185729653817398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 93469494558756) (lf 66526426865737) (lf 66526426865737)) (lf 3293455)) (node (node (lf 118757994446996) (lf 12482723880) (lf 118757994446996) (lf 118757994446996)) (node (lf 7084410014100092207262) (lf 981886980193992762) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332555800609) (lf 6272586616372495335436) (lf 53332555800609) (lf 53332555800609)) (lf 3227975)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 8634103163766457532500) (lf 113263053914246) (lf 113263053914246)) (node (lf 57731273269289) (lf 1044936279760633894) (lf 57731273269289) (lf 57731273269289)) (lf 3424633))) (node (node (node (lf 1335443) (lf 125351036780555) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 819749695953223724) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 84672327663636) (lf 14698586323) (lf 14698586323)) (lf 1693419988264484952)) (node (node (lf 5436088337) (lf 1053952273296474184) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184567) (lf 8265042165009354391606) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 122056931524646) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 2214846487) (lf 11543429164) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118368) (lf 954868680964603968) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6913040483) (lf 8560036929110215540756) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 1026915284114751620) (lf 15033221216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 1117021358502264918) (lf 128106595147973) (lf 128106595147973)) (node (lf 109412288176132714901618730) (lf 972885284000301124) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 9060024331))) (node (node (node (lf 13221798021) (lf 1026915279751708683) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 900814489246040108) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544200348022960848916) (lf 84672461881366) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2007261)) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 8412697182392592056374) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 13557497930) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 14966579355) (lf 128655075131446) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 954873077937373256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 8560262112390119358490) (lf 57731139018789) (lf 57731139018789)) (lf 3490145)) (node (node (lf 57727649128485) (lf 1053936877918584872) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772377291) (lf 134704670924888) (lf 15772377291) (lf 15772377291)) (node (lf 1958123) (lf 8560262138778398425162) (lf 1958123) (lf 1958123)) (lf 12483354682))) (node (node (node (lf 1663115) (lf 900822189115768890) (lf 1663115) (lf 1663115)) (node (lf 417811) (lf 8265123224305089069100) (lf 417811) (lf 417811)) (node (lf 52232641470535) (lf 96767358402586) (lf 52232641470535) (lf 52232641470535)) (lf 3260675)) (node (node (lf 10256777044239291965446) (lf 1026943867054456839) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11732417495893935505438) (lf 7822320309438543102010) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001999) (lf 13288210502) (lf 53332690001999) (lf 53332690001999)) (lf 3391803)) (node (node (lf 123708011454609) (lf 123158187999296) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 828759099465662500) (lf 61029942616135) (lf 61029942616135)) (lf 3441003)) (node (node (lf 8633913991695816810634) (lf 954868679756480552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 16443326538) (lf 5436465223) (lf 5436465223)) (lf 1007715) (lf 15033491552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 1117012562409111592) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791076880) (lf 134703462613062) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2007253)) (node (node (lf 1302663) (lf 105562176798784) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 8633913996089433210934) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 11006509092) (lf 15101272277) (lf 15101272277)) (lf 3227925)) (node (node (lf 1269787) (lf 704552) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 8634103149472806371386) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 7010501415318493364236) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457353)) (node (node (lf 6778298403) (lf 14630469718) (lf 6778298403) (lf 6778298403)) (node (lf 57729259987013) (lf 9150639019429028773972) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 8191246172719034187814) (lf 66527500509225) (lf 66527500509225)) (lf 3539321))) (node (node (node (lf 1089541) (lf 128651921014824) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 8633895976193365557292) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 93468420816916) (lf 14698569875) (lf 14698569875)) (lf 136905775456473)) (node (node (lf 11879587985) (lf 116554004594699) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 954863182332723254) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 111062083518506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227941)) (node (node (lf 4228112411) (lf 11543560236) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 1026926274868330560) (lf 5570601027) (lf 5570601027)) (node (lf 7181459523) (lf 8559982887014198624278) (lf 7181459523) (lf 7181459523)) (lf 3408215)) (node (node (lf 56628540153895) (lf 128658162139236) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 8634103167064992415834) (lf 118760746303684) (lf 118760746303684)) (node (lf 130857656139978) (lf 1071965575314260038) (lf 130857656139978) (lf 130857656139978)) (lf 123154362793995))) (node (node (node (lf 581639) (lf 864791193073483830) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 900814490319781932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237829) (lf 96767089967126) (lf 121510599237829) (lf 121510599237829)) (lf 16577847519)) (node (node (lf 1220629) (lf 125353386082390) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 8634085132875273601078) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321755) (lf 15973417070) (lf 6510321755) (lf 6510321755)) (lf 3326257)) (node (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 8634031099575349706824) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134550210374361710628) (lf 909828290536620064) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391845)) (node (node (lf 1400875) (lf 954863182198259752) (lf 1400875) (lf 1400875)) (node (lf 14832722117) (lf 10067337238) (lf 14832722117) (lf 14832722117)) (lf 1958063) (lf 12885426187))) (node (node (node (lf 1206988890263601156) (lf 954865381221548043) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 118757591285786) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251)) (node (node (lf 12282224791) (lf 1053965467167572064) (lf 12282224791) (lf 12282224791)) (node (lf 12953575611) (lf 8633977048683239768122) (lf 12953575611) (lf 12953575611)) (node (lf 123710025195679) (lf 130855172161606) (lf 123710025195679) (lf 123710025195679)) (lf 3522875)) (node (node (lf 2885984291) (lf 136352327729216) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 1008922871206690900) (lf 15369543813) (lf 15369543813)) (node (lf 61029808136231) (lf 8560081973902582349860) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 26941055131661) (lf 954873077803057192) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 16443572328) (lf 6375989323) (lf 6375989323)) (lf 811059) (lf 15301927012)))) (node (node (node (node (lf 1335429) (lf 116553870016523) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 125351171489832) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839167571) (lf 82472767504396) (lf 5839167571) (lf 5839167571)) (lf 8121147447)) (node (node (lf 1695903) (lf 981894679258415176) (lf 1695903) (lf 1695903)) (node (lf 135802505322663) (lf 864791189785149494) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930377) (lf 93469628776486) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 120407194820755) (lf 835624) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 7822320312737077985344) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 8781388846397831544844) (lf 123710025179297) (lf 123710025179297)) (lf 3178833)) (node (node (lf 6778363941) (lf 15704342614) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852101) (lf 1026943867054456918) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016073) (lf 8560081977201117233194) (lf 16712016073) (lf 16712016073)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 819749693805658123) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 8043618180232095678508) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 107762072190996) (lf 51132995625029) (lf 51132995625029)) (lf 1121531563521802424)) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 8634031089679745056822) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 108863462883376) (lf 122610379350219) (lf 122610379350219)) (lf 3457321)) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8412697187890150195264) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 7305658333195195957270) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 136355146301546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127557845983428) (lf 1026943867188707424) (lf 127557845983428) (lf 127557845983428)) (node (lf 7315742821) (lf 1044957171689521246) (lf 7315742821) (lf 7315742821)) (lf 1138728))) (node (node (node (lf 1138699) (lf 100064618528822) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 8412670155297269645356) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 10066984982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16510730462)) (node (node (lf 14295408787) (lf 136348770959446) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 9150611981338590085174) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 122058542137406) (lf 14832853205) (lf 14832853205)) (lf 3473717)) (node (node (lf 1297071879269629968) (lf 125356808634426) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 11953940565910645915652) (lf 109958008586312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108474425509) (lf 8560262115688654241824) (lf 128108474425509) (lf 128108474425509)) (lf 3539301)) (node (node (lf 102816082665643) (lf 1053942375476805672) (lf 102816082665643) (lf 102816082665643)) (node (lf 14765605060) (lf 16443031590) (lf 14765605060) (lf 14765605060)) (lf 15973810352) (lf 14228185172))) (node (node (node (lf 774698310208405636) (lf 1008908580172857402) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3422855189) (lf 1026915279886385196) (lf 3422855189) (lf 3422855189)) (node (lf 53332287348821) (lf 93469226123296) (lf 53332287348821) (lf 53332287348821)) (lf 3195149)) (node (node (lf 12416458903) (lf 1117015862219309152) (lf 12416458903) (lf 12416458903)) (node (lf 12953575583) (lf 8412670162993851039802) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 15570108496) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 11208532131) (lf 123158724870216) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1117009263874195540) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118569510) (lf 999900283352629284) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3391859)) (node (node (lf 11068262641749675245580) (lf 116554004594728) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 747687706351681572) (lf 7449862223) (lf 7449862223)) (lf 2007267) (lf 1138790)))) (node (node (node (node (lf 1597575) (lf 119852807553035) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 6863008545114027376684) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 96766418878476) (lf 5839151171) (lf 5839151171)) (lf 2040055)) (node (node (lf 2214731789) (lf 1026930675532202056) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 9150449851752004452406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554312) (lf 107763280150566) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244315)) (node (node (lf 981871590588432522) (lf 102266124582956) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171361) (lf 8633977051981774651456) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709958095008) (lf 8560081960708442816524) (lf 123709958095008) (lf 123709958095008)) (lf 3277139)) (node (node (lf 125905692565637) (lf 14630568026) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 125351171489878) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 109412288176133265261609034) (lf 972878686393663536) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 981879282806915083) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 864785692227010604) (lf 16040452263) (lf 16040452263)) (node (lf 51132995510293) (lf 118757188632596) (lf 51132995510293) (lf 51132995510293)) (lf 1007725)) (node (node (lf 10403094675) (lf 116557293076564) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 100062403936310) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066955) (lf 127555160834096) (lf 122610245066955) (lf 122610245066955)) (lf 3309867)) (node (node (lf 12819112095) (lf 119858981978166) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 9150593972437638709312) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 828750302701420570) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 819750800901554310) (lf 900814488306286632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 9150639026026098540640) (lf 14698537163) (lf 14698537163)) (node (lf 61030076833871) (lf 8191327255104513048646) (lf 61030076833871) (lf 61030076833871)) (lf 11543863340))) (node (node (node (lf 614411) (lf 1026920777309929483) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 1008900880974135340) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587159) (lf 87971265249306) (lf 48934106587159) (lf 48934106587159)) (lf 3162371)) (node (node (lf 47832446984211) (lf 1026940571136852058) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564735) (lf 864793388808405050) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 118760409858116) (lf 1810645) (lf 1810645)) (lf 3408183)) (node (node (lf 123708011454623) (lf 109964048269376) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 1008916274539659336) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099005867797004452) (lf 7010528450110397169700) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383)) (node (node (lf 129205167055019) (lf 981886979388424232) (lf 129205167055019) (lf 129205167055019)) (node (lf 120959836651660) (lf 16443228222) (lf 120959836651660) (lf 120959836651660)) (lf 1007735) (lf 704523))) (node (node (node (lf 1187979) (lf 1053944576446644282) (lf 1187979) (lf 1187979)) (node (lf 20669825044) (lf 7084387493895012302902) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769431) (lf 10738073632) (lf 66526963769431) (lf 66526963769431)) (lf 3162383)) (node (node (lf 14563942549) (lf 1117018060974129252) (lf 14563942549) (lf 14563942549)) (node (lf 12819325103) (lf 102261427191866) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 127558247841886) (lf 53332690018385) (lf 53332690018385)) (lf 3506497)) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8412724220483030745172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 891813892429758502) (lf 57731273498697) (lf 57731273498697)) (lf 3539315)) (node (node (lf 97318390292645) (lf 1053958868151468072) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 134701180911652) (lf 14966972615) (lf 14966972615)) (lf 2023635) (lf 16644104312))))) (node (node (node (node (node (lf 548875) (lf 100059182333963) (lf 548875) (lf 548875)) (node (lf 103915460059277) (lf 136347495612456) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513262256791076936) (lf 1103512761998884906) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1108019663920054450)) (node (node (lf 1302667) (lf 954868683179196480) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 8264979114614571089974) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 96768029491236) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 118759605059732) (lf 12885426216) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581121) (lf 8634058113476532584506) (lf 1581121) (lf 1581121)) (node (lf 53332555735073) (lf 828747003226963980) (lf 53332555735073) (lf 53332555735073)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 14227914836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9150611997831264501844) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1071957877524906022) (lf 66527500738633) (lf 66527500738633)) (lf 3449251))) (node (node (node (lf 1597587) (lf 125353654517800) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 8264961094718503436332) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 87970862596116) (lf 14295916739) (lf 14295916739)) (lf 206716307161192)) (node (node (lf 5436219409) (lf 1117002667811340360) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 900819987877920822) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 127554489745446) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 4228128799) (lf 119858310889516) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305052832) (lf 8634031095177303195712) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181475939) (lf 7453250299084138692628) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 125355869642884) (lf 128657893703776) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906183) (lf 8634085152666482901082) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962059) (lf 972886383511928902) (lf 131407411962059) (lf 131407411962059)) (lf 100064618266635))) (node (node (node (lf 1105927) (lf 94567060521004) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 8043681230626878980140) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200349672429617172) (lf 90170020102166) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2007229)) (node (node (lf 12013756563) (lf 123154362794070) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 9150566945342316298294) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 1507408) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522861)) (node (node (lf 12819095703) (lf 136351656640566) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 828752502127362080) (lf 59930162274341) (lf 59930162274341)) (lf 3514795)) (node (node (lf 1333091880732508196) (lf 1116987273641295912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314800843) (lf 16442818572) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 8560289168072744091736) (lf 16040943823) (lf 16040943823)) (lf 12482723851))) (node (node (node (lf 1155085) (lf 900822184887795723) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 8412697176895033917484) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 12349292570) (lf 47834326425623) (lf 47834326425623)) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 1026943869403299936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 900822185827434554) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001951) (lf 118760544075846) (lf 53332690001951) (lf 53332690001951)) (lf 3440955)) (node (node (lf 1008911880453079184) (lf 125357211287616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 1053952271081848904) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 7010555471708161441828) (lf 61029942616103) (lf 61029942616103)) (lf 3457387)) (node (node (lf 8633913991695749628042) (lf 105558888153128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376005711) (lf 2007120) (lf 6376005711) (lf 6376005711)) (lf 1007699) (lf 15033171979)))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1026943867054456872) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 1103503967784779846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023543)) (node (node (lf 1433735) (lf 1116998270033264704) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 9150422830154240180278) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 118758262374436) (lf 136903762026697) (lf 136903762026697)) (lf 3277077)) (node (node (lf 10404224882845061103626) (lf 14630469672) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 1053944574500454458) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738332016672) (lf 7453223273088327909388) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490121)) (node (node (lf 3020234789) (lf 15033172054) (lf 3020234789) (lf 3020234789)) (node (lf 48933703852103) (lf 1026940568519524438) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016101) (lf 8560181054193896308774) (lf 16712016101) (lf 16712016101)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 128649974317067) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 9150404810258172526636) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 96766955749396) (lf 981901281160872082) (lf 981901281160872082)) (lf 136904835801273)) (node (node (lf 96767761850508) (lf 116557561380948) (lf 96767761850508) (lf 96767761850508)) (node (lf 34638576050203) (lf 8265096208204882935862) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 118758665027626) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260711)) (node (node (lf 6375596059) (lf 128654404042796) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 105559962075200) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 6125039690877872898070) (lf 7181459491) (lf 7181459491)) (lf 3424599)) (node (node (lf 56628540137507) (lf 136354743648356) (lf 56628540137507) (lf 56628540137507)) (node (lf 127556839325892) (lf 9150612001129799385178) (lf 127556839325892) (lf 127556839325892)) (node (lf 130857656139946) (lf 122058139484240) (lf 130857656139946) (lf 130857656139946)) (lf 9060532235))) (node (node (node (lf 1237127) (lf 900819990092513334) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 8633977040986658373676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 12349259798) (lf 119311307415701) (lf 119311307415701)) (lf 16577847487)) (node (node (lf 5704425491) (lf 125353654517846) (lf 5704425491) (lf 5704425491)) (node (lf 855787295844155546) (lf 9150593966940080570422) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869909) (lf 108864402407486) (lf 6241869909) (lf 6241869909)) (lf 3375413)) (node (node (lf 1318945) (lf 12482953274) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 9150539933640156676168) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568224772871192612) (lf 972878685319921696) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424613)) (node (node (lf 58827831877675) (lf 100061329932328) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713357) (lf 16442933274) (lf 13624713357) (lf 13624713357)) (lf 16040943823) (lf 13422878792))) (node (node (node (lf 9731940485) (lf 102260353220615) (lf 9731940485) (lf 9731940485)) (node (lf 12550824099) (lf 1008900881376870444) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 127553684439066) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 100615985488019) (lf 1053965465221333003) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 9150485882748046737466) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 118760812511306) (lf 15101321423) (lf 15101321423)) (lf 3244351)) (node (node (lf 2886000675) (lf 116561655005256) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1026937269984608340) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 855785095276511268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342703)) (node (node (lf 24741897609229) (lf 109956934729768) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 16443621486) (lf 7449731147) (lf 7449731147)) (lf 679987) (lf 15301640203)))) (node (node (node (node (lf 1597573) (lf 9060401192) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 1117018059967332392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107603027) (lf 84671790792716) (lf 6107603027) (lf 6107603027)) (lf 7986798679)) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 96768163708966) (lf 15101272265) (lf 15101272265)) (lf 3277079)) (node (node (lf 120409073901723) (lf 15704342568) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 900825484362317888) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890961569) (lf 7969759128750899150860) (lf 123709890961569) (lf 123709890961569)) (lf 3211601)) (node (node (lf 6778298373) (lf 16643981398) (lf 6778298373) (lf 6778298373)) (node (lf 57729796874309) (lf 123152148201558) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080077512) (lf 7969903260431649685546) (lf 136355080077512) (lf 136355080077512)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 837764092583575563) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 837764095536480300) (lf 12819226795) (lf 12819226795)) (node (lf 51132995624981) (lf 108861583835156) (lf 51132995624981) (lf 51132995624981)) (lf 1007723)) (node (node (lf 5570207763) (lf 1026937272333533268) (lf 5570207763) (lf 5570207763)) (node (lf 105016045559987) (lf 9150539923744552026166) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610379350171) (lf 111062486171696) (lf 122610379350171) (lf 122610379350171)) (lf 3195179)) (node (node (lf 86441664369572614550798358) (lf 109963377180726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14161584323) (lf 9150566950839874437184) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 8191102048734865047574) (lf 15772442819) (lf 15772442819)) (lf 3440987)) (node (node (lf 95668720124038) (lf 819749693805658152) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 9150612004428334268512) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1071984267011932264) (lf 7315742765) (lf 7315742765)) (lf 11543085063))) (node (node (node (lf 106507) (lf 981884783385329718) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 954857685848326188) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 118757322850326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16510730430)) (node (node (lf 14295408773) (lf 1008926172358901850) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 1053942375477198902) (lf 12685107373) (lf 12685107373)) (node (lf 1810651) (lf 127556100358206) (lf 1810651) (lf 1810651)) (lf 3506485)) (node (node (lf 1297089471455674384) (lf 12483084346) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 125907571876035) (lf 1053952271081717832) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 828753601907441700) (lf 125909316706469) (lf 125909316706469)) (lf 3359079)) (node (node (lf 102815948431523) (lf 1116992771199516712) (lf 102815948431523) (lf 102815948431523)) (node (lf 120959836651660) (lf 16443064362) (lf 120959836651660) (lf 120959836651660)) (lf 1949872) (lf 14227767307))) (node (node (node (lf 647179) (lf 1026922978682372154) (lf 647179) (lf 647179)) (node (lf 20669939748) (lf 9150611975841031946284) (lf 20669939748) (lf 20669939748)) (node (lf 48934106603593) (lf 96767761055776) (lf 48934106603593) (lf 48934106603593)) (lf 3244301)) (node (node (lf 14563942551) (lf 125353386098788) (lf 14563942551) (lf 14563942551)) (node (lf 105015911309487) (lf 954865382429720634) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 122060286967896) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375425)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 8412697198885266473044) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563297027211302) (lf 1071957877390688292) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424627)) (node (node (lf 11068532859376786292772) (lf 1008922871206674472) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 1103478676735262756) (lf 13893198023) (lf 13893198023)) (lf 2007251) (lf 15704580202)))) (node (node (node (node (lf 1204363) (lf 123154362794024) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 7084369473998944649260) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 108861046964236) (lf 5839151123) (lf 5839151123)) (lf 16712130743)) (node (node (lf 3288473613) (lf 109960223309896) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 7822320307239519846454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 108862791794726) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 981886983952621706) (lf 105564659515436) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557105825) (lf 954868679890862144) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958062240) (lf 7969903243938975268876) (lf 123709958062240) (lf 123709958062240)) (lf 3375445)) (node (node (lf 94569074278532) (lf 128657491050586) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532535098123534404) (lf 1117018059967332438) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 109412288176133265261609002) (lf 909831590682116158) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1008900880973791239) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 864785693300752428) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429731908) (lf 122055723565076) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1007709)) (node (node (lf 12013707411) (lf 1053958870097805396) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 1053942375477067830) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 12752191550) (lf 122610245066907) (lf 122610245066907)) (lf 3375405)) (node (node (lf 14966595743) (lf 123157516910646) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 1026926275002662976) (lf 15235342531) (lf 15235342531)) (node (lf 59930162520133) (lf 7453223280784909303834) (lf 59930162520133) (lf 59930162520133)) (lf 3375457)) (node (node (lf 26940786663461) (lf 94563771711528) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 1117018059967348836) (lf 15772278987) (lf 15772278987)) (node (lf 13503516619794991923246) (lf 8560262136579375169606) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 12214255623))) (node (node (node (lf 1155211) (lf 1026920779927552054) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1026915279752052780) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 90170288537626) (lf 52232775721031) (lf 52232775721031)) (lf 3187075)) (node (node (lf 47832447049751) (lf 119855827959898) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356244535) (lf 8043645209526441345082) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 122058944790596) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 12953329809) (lf 116561118134336) (lf 12953329809) (lf 12953329809)) (node (lf 14295834821) (lf 8634085142770878251080) (lf 14295834821) (lf 14295834821)) (node (lf 1099004218327990436) (lf 7453250307880231714852) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539303)) (node (node (lf 129205167022243) (lf 1026922976333217832) (lf 129205167022243) (lf 129205167022243)) (node (lf 14765555852) (lf 16443277380) (lf 14765555852) (lf 14765555852)) (lf 974947) (lf 14630838362))) (node (node (node (lf 1187975) (lf 1053944574500093963) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 118757993938976) (lf 66526426882121) (lf 66526426882121)) (lf 3211535)) (node (node (lf 14564139157) (lf 136348502524006) (lf 14564139157) (lf 14564139157)) (node (lf 12819325087) (lf 1053944574500323386) (lf 12819325087) (lf 12819325087)) (node (lf 53332690018337) (lf 130856782774366) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 12013854883) (lf 14227783764) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 8634085149367948017748) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498665) (lf 101166210482214) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 103915728511147) (lf 1117009263874179112) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 1103503965503078436) (lf 16040714439) (lf 16040714439)) (lf 2023603) (lf 16643981323))))) (node (node (node (node (node (lf 548883) (lf 102263641554984) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 1026940568519524392) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 1103503966308384816) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2040053)) (node (node (lf 1433739) (lf 105562176667712) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 8412553067204515938358) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622493385) (lf 12349374500) (lf 123709622493385) (lf 123709622493385)) (lf 3178773)) (node (node (lf 118759605141654) (lf 13422362664) (lf 118759605141654) (lf 118759605141654)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 8559982881516640485388) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1053958868151615572) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738601) (lf 8560145025396877279270) (lf 66527500738601) (lf 66527500738601)) (lf 3473785))) (node (node (node (lf 1597603) (lf 9060532264) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 8412535047308448284716) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 90169885884436) (lf 14295916691) (lf 14295916691)) (lf 206716307161176)) (node (node (lf 10805715085) (lf 1117002668079775816) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 8633977046484216512566) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961290) (lf 96768432144426) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326241)) (node (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (node (lf 869299194036617376) (lf 9150539929242110165056) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778806339) (lf 891813891221798932) (lf 6778806339) (lf 6778806339)) (lf 3539285)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 9150593986731289870426) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411962027) (lf 999907981276201030) (lf 131407411962027) (lf 131407411962027)) (lf 109960223064075))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 188423) (lf 188423)) (node (lf 26941055115281) (lf 8265042159511796252716) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530389) (lf 91269531746326) (lf 119311307530389) (lf 119311307530389)) (lf 1810621)) (node (node (lf 14161240211) (lf 123151745466379) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 8412724203990356328502) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 14497022040) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 8412670170690432434248) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134568226422340206660) (lf 7305658338692754096160) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3539297)) (node (node (lf 10920940892388331929636) (lf 837769590141796392) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 129207314768067) (lf 16442884116) (lf 129207314768067) (lf 129207314768067)) (lf 16040943791) (lf 12483387450))) (node (node (node (lf 9887652990688889487364) (lf 900822189384204346) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550856883) (lf 8634058105779951190060) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 108861986488346) (lf 52232641372183) (lf 52232641372183)) (lf 3293443)) (node (node (lf 10671546515) (lf 1026943867054456843) (lf 10671546515) (lf 10671546515)) (node (lf 11732412989545260630046) (lf 8043681238323460374586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 122059079008326) (lf 52232909938767) (lf 52232909938767)) (lf 3473723)) (node (node (lf 1335331) (lf 12885737536) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 1117002666804559944) (lf 15369674949) (lf 15369674949)) (node (lf 57731273252903) (lf 7305703376888051138596) (lf 57731273252903) (lf 57731273252903)) (lf 3539307)) (node (node (lf 1417261) (lf 1008911876090232872) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 16443441240) (lf 7449747535) (lf 7449747535)) (lf 1007667) (lf 15033524320)))) (node (node (node (node (lf 1138821) (lf 109960491499560) (lf 1138821) (lf 1138821)) (node (lf 846773498580123812) (lf 1053965465221333032) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1513262256791027728) (lf 134705073340496) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 8121147495)) (node (node (lf 1695879) (lf 954873081225707592) (lf 1695879) (lf 1695879)) (node (lf 135802505339063) (lf 7379562420672666271798) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368585) (lf 122056797306916) (lf 14564368585) (lf 14564368585)) (lf 3162391)) (node (node (lf 10404368998033136959498) (lf 15033172008) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421881) (lf 1116994970223165498) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944727638820388896) (lf 7969732107153134878732) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195211)) (node (node (lf 55528357437477) (lf 15301640278) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874311) (lf 1053962166686400598) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 8560262118987189125158) (lf 15638241481) (lf 15638241481)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 7379535393577343860780) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 12349243412) (lf 1744981) (lf 1744981)) (lf 1121531563521933528)) (node (node (lf 1204243) (lf 981901273039798283) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 8412670160794827784246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 127554758180906) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309863)) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1053947873035206720) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 828752501456273430) (lf 15772459235) (lf 15772459235)) (lf 3490135)) (node (node (lf 56628540203047) (lf 15704342630) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296258756) (lf 1117012562409209946) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130857655943338) (lf 1044953873154637912) (lf 130857655943338) (lf 130857655943338)) (lf 1105960))) (node (node (node (lf 1368199) (lf 900819990360948790) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 9150485875051465343020) (lf 11879702701) (lf 11879702701)) (node (lf 121510330671253) (lf 108861718052886) (lf 121510330671253) (lf 121510330671253)) (lf 16577716415)) (node (node (lf 5704425477) (lf 9060532310) (lf 5704425477) (lf 5704425477)) (node (lf 846779546229620890) (lf 1026920777444524086) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510321749) (lf 12751339582) (lf 6510321749) (lf 6510321749)) (lf 3391797)) (node (node (lf 53330676293663) (lf 119859250413626) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953868501719538221060) (lf 1008916274136924232) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134568226422339960868) (lf 8560181050895361425440) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3457381)) (node (node (lf 90067113590792198824411146) (lf 1008906378532012072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832722061) (lf 16442982432) (lf 14832722061) (lf 14832722061)) (lf 16040927409) (lf 13422362635))) (node (node (node (lf 11611021453) (lf 102260353220619) (lf 11611021453) (lf 11611021453)) (node (lf 12550824083) (lf 8634085127377715462188) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 90170691190816) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 1117015861950873696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 954865381355978810) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 14496235600) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 3422871587) (lf 13422477384) (lf 3422871587) (lf 3422871587)) (node (lf 8412670170696942895236) (lf 116555078352980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 891813892295540772) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 26941055082509) (lf 1008916274136809512) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 134700107169812) (lf 6375989319) (lf 6375989319)) (lf 13651140118577370775602) (lf 1106022)))) (node (node (node (node (lf 1204359) (lf 5771689995) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 136347495743528) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933395) (lf 90169349013516) (lf 5704933395) (lf 5704933395)) (lf 7986798647)) (node (node (lf 7600842271574581133446) (lf 1008916277022687304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 864791190858891318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 12349390886) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 120409073868947) (lf 16643981352) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 8265042170506912530496) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095064) (lf 8560054939110678544396) (lf 123709958095064) (lf 123709958095064)) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 123159932829786) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1053965465221333078) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 8560262121186212380714) (lf 1925227) (lf 1925227)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 900814492534374444) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 111060607123476) (lf 46734814781461) (lf 46734814781461)) (lf 1007707)) (node (node (lf 1812127763) (lf 1026937269984591883) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559979) (lf 1008906378532274230) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439131) (lf 11811815472) (lf 121510733439131) (lf 121510733439131)) (lf 3244331)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 8412724209487914467392) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 8560036930209727168534) (lf 15772442787) (lf 15772442787)) (lf 3490139)) (node (node (lf 100066766635142) (lf 837764092583575592) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175256455500754599946) (lf 1053965465221382240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 909835981749305414) (lf 7315693613) (lf 7315693613)) (lf 11543830572))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 8634031084182186917932) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 122055857782806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16510599358)) (node (node (lf 116558232961156) (lf 1008926169741606923) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 1116992771199909942) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 108864805060676) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 12953329823) (lf 128655343566906) (lf 12953329823) (lf 12953329823)) (node (lf 14295802051) (lf 1117002666804428872) (lf 14295802051) (lf 14295802051)) (node (lf 128108474179749) (lf 8560036937906308562980) (lf 128108474179749) (lf 128108474179749)) (lf 3408231)) (node (node (lf 129204227498147) (lf 900822184887795752) (lf 129204227498147) (lf 129204227498147)) (node (lf 13557596300) (lf 16443113520) (lf 13557596300) (lf 13557596300)) (lf 15973810352) (lf 14228217940))) (node (node (node (lf 647215) (lf 1026922976333217803) (lf 647215) (lf 647215)) (node (lf 20669939732) (lf 1053936877919060012) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882133) (lf 12349341728) (lf 66526426882133) (lf 66526426882133)) (lf 3260685)) (node (node (lf 14564139159) (lf 125353654534244) (lf 14564139159) (lf 14564139159)) (node (lf 105015911309471) (lf 9150539925943575281722) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 127557845188696) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 12013838499) (lf 13422608456) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 8634058127770183745620) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 8560181053094384680996) (lf 1908841) (lf 1908841)) (lf 3473779)) (node (node (lf 11068532857727317475340) (lf 1026937269984591912) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 134702523777060) (lf 14966972619) (lf 14966972619)) (lf 2007219) (lf 15704342539)))) (node (node (node (node (lf 1335435) (lf 123151745089547) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 7379517379178834346028) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 118756651761676) (lf 6107586627) (lf 6107586627)) (lf 2023607)) (node (node (lf 5435957261) (lf 109960491745352) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 900819986804178998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 11140726822) (lf 51133398278219) (lf 51133398278219)) (lf 3490079)) (node (node (lf 8043618172539877081226) (lf 109962706092076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 8265096213702441074752) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709823844512) (lf 8560262104693537964044) (lf 123709823844512) (lf 123709823844512)) (lf 3391829)) (node (node (lf 125355869642914) (lf 136354072559706) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101532535098593321030) (lf 128649974825046) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 109412288176133265261412394) (lf 972881985465417790) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1008900883591462956) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731860) (lf 127553281785876) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 893021)) (node (node (lf 14161191059) (lf 1053958868151468043) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 1116992771199778870) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 13154844740) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 10671579287) (lf 125356540198966) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1053947873035337792) (lf 14161633475) (lf 14161633475)) (node (lf 59930162520101) (lf 7453250302382673575962) (lf 59930162520101) (lf 59930162520101)) (lf 3408225)) (node (node (lf 57727112241189) (lf 981879282806915112) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504387) (lf 9150639028225121796196) (lf 14698504387) (lf 14698504387)) (node (lf 1648378493627121710) (lf 8560289158177139441734) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 12214919222))) (node (node (node (lf 1269899) (lf 100064618659894) (lf 1269899) (lf 1269899)) (node (lf 450611) (lf 1053936877918928940) (lf 450611) (lf 450611)) (node (lf 52232775720983) (lf 91269800181786) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 10256632915856606773254) (lf 1053962166686400523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 864793389882146874) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 127556503011396) (lf 53332690034775) (lf 53332690034775)) (lf 3522871)) (node (node (lf 15100813457) (lf 12885606464) (lf 15100813457) (lf 15100813457)) (node (lf 15369576645) (lf 9150593976835685220424) (lf 15369576645) (lf 15369576645)) (node (lf 1099005867796758692) (lf 7969759141945038684196) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359083)) (node (node (lf 6862972516324592599178) (lf 1116994970222805032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 16443293766) (lf 1695823) (lf 1695823)) (lf 974931) (lf 14630469643))) (node (node (node (lf 1302673) (lf 1116994971229945914) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 7822257256844736544822) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 127554087092256) (lf 53332287332425) (lf 53332287332425)) (lf 3244303)) (node (node (lf 14564139169) (lf 11543085096) (lf 14564139169) (lf 14564139169)) (node (lf 12819292335) (lf 1116994970223034426) (lf 12819292335) (lf 12819292335)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (node (lf 109964519030918) (lf 9150593983432754987092) (lf 109964519030918) (lf 109964519030918)) (node (lf 66527500755017) (lf 972878685722574886) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 97318390292621) (lf 123151745466408) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 101166210834470) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 16644137080))))))
set_option maxRecDepth 524288 in
private def p28035 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bae37f86ea8daf1bfc36b46c58dfe1b1209ac74502691d0e3a287428e6f1d1439b472f8e8a1cba392c7450e491c363a2870c8ecb1dbc3b2475b8ede1d6a385c76f0e151d3e3b7874e8ccf1e7c333475f8f3e1d7a3aac79f0ea91bce379876c8e331bcc38c473b8e761daa210c76908411a963b486a48d531e3c35446418f3a19023bdc79b0c811de63c986408eef1e6432047718f2e19022f7c77b0bdd1c6e3bc85ee8d3f1ddc2f746678ee217ba210c71b084104d634f81348017199c00546638cc6002a330c6610015196e32d800a9dab08d42e182eb03c9399e0248e669ce302dc0238e709da7048476944a98c6e12a2711c0611c45387e0308e1e9c430184710455b8c12156a0ddc04f037506de02781b6836b013c0da41b9809e06e20f2c06103c9077e03081de83c301840f041e380c2078a317c6070c5d114e305845281df0134077407380ba01ca2afc6090abd1576304855c88b3182c22c44558c161152228c60b08a1115e30584568c63181c31846338c0e18ca6edc05f1bb5046e02f811a8233017c08c437f80a20dfa1c0c051070137f619c8dfc9b9f013c6e74ed380ae02cc0864ed18a6a00a2753c6d30d871dbc36146c985ae083a35ac6c90d691a4e35b877d0d2604ac02482811d4d3b3e389840a870701441c146ed9cf21bb235cc5c30cb11a7635c869c9d9b191c19046998f1a1a62765c0b101bd101e28384069d9306446f14de581d20322340c0611bc901e634080789d6701247594ec7892a147a346c7690d19054e18381529d8b017403183d89ccf087c733470f8f1e1c3a761c0610456025a760c257012d3afe74183d89cef01e473b80e08793018c1e440e58256015c05b828101c93af614f80f3052d1a0e03c86830e761dac2e04ebb845a175233dc22b0ba9197603c865d0cf506c60d880788d0b1a1403c4eb98cf601e2734ce6903651dce3ca87730bdd3ade12a83249d6b13fc20646ef8ed21bba759c0b7025201641568281021a3a9c736ce790d35197e00580791cda197a35dc73b0d7539be0308e6e9d6300ec1018eaf82ea067233ec67d00f13ab611885d09d5702a412d4ea984aa084a753c0b701bd073e15681ce8953132c20c84df09513a9602c81ce9d47091418646e38f2a1b8a35cc7690d7119e638c86f30cf13a0e02e80a904123a0a750c1610a3d3a7e3c186f89d3b189474dc6410f021e543c94e998da61ace3b786b28cdb19b43924e199c32142a399c7950e653a5e2dc85d28f071e143c14e958d0601e238fc7950e3d3a4e13082769d23098413a4e8f8af2378a746c0a71ce9399603f80851cc93a2e1308e8a81cb011c03c8e7701c93a2e13a8e3f05611b863cf86e09d1309d4743ce550c4919ce3c786728d8f1b1c1264de78bde19046f387709d0b15246fdc5ef1bf61d22741c03b00e53a063c786b49cff24ac0c989a88cff19fc03c47038efa1c0a73ec0b70cc91b263c786c89cf739dc03c46658cca01e273cc77d0d2539de349877d0cfd199633286809ceb0174732468f8f1a1a3a739c7690d391a560c88b928ccb199434a80de9ce304a406f4e6f82ea0792736c78f0cf906c60d88682823b017c08e4e6b80fe096a344c78f0d1137ee3cf8770834b01840d246af80c637ea0d8c1b10cd319a435747618f2a1d82734c6af00f219a434141a5846a078a0cfc19f00260692733c16d03611b1e03c86c70f1a19ea732c03900e5398e028833106fd398600a802703391e463c88640823f017c08f46df8c160d7426d84508cdf19bc36f4e3f9c7e1b8272fc17d02fe181272ec61b0922396e30382a70c6519b633687889cb3182c3244e578196040a72ac7810d9f1e54367466b8f0619ac37c83089ca71754728c23f0611197632e87130811393e30a837308d5393630e8e4b8c0e0a943194e498c3a181c15186329c8f05e40144e4586160a1437a86d98f3e1b62721c4991c6539062c985d08da31b44185866b0df138fe3cf86cc9c7b09dc6ffc6411bfe1b4271dc4d50c9138e612f81ab05051dd63ba85ee8e431e143904e378c361952398c79f0e6138d6055825a9c67181c2c9862e9c6311ac717c71d0e531e7c3944e2d85960b3413681e09c5738943024e298f0a1b42713c25904a2025a712c023004a14e2711c183046e0782710c23503bd387e11981e09c3b136c1b383d2869f0d3c00587010f1a196a70dc4d507860f4a70cc7830f0a1d022acc6090ab1385e23a8e15882610f2709c17702ea0b3a708c2eb0595383e03183f506720f221c8c39119de0e3c67243919c0e33cc1c88ce29c1b0b541674e0b80fe020c27a4e0985ae1922703c399071a33a21bec05106f938163828e038ed21a52700c6410e9a37fe3c2879682f305dc0bc86049bfb01441fa837c9bf70fdc1e44df98ba217641188df787fe025a6fac4d907b137ce09e84f49be313641ee4def80fa022c0b24ded8c0e186c3194deb812205926f4c64106121e4c3ca86f69bcf1e7c3c84de5846e078a6f1c6250a9237863c0874b8f2a1d2a6efc1f50c821b0c3b787989bbb13643244ddb818e046a6ecc6130c4d375e2128427005137563138dd38bc209d26e8c63904ca0b741574dcf82f608cc0dd4dcd899618dc26f8419094d372e6e5847b08fa2c5a6e5cb15090a2ca26e4cdc9153e121455b4dc988f611f45514dc78356071a1cdc3730735) (q (ReplayFast.packedGroup 6 0x1dc47148274a06f063c2a75035865a197a1eac4d500c6017481a83a707a940d6031805d0042003c2c6836f07b540ce1388604a063125c319502f89b23b1238dc71b205b1c9421e502b89ea1962806c5b905b619523e3c4d120191eee3e38ea90f7540a613b90278dae1e2c31350258b721952811c05d001e018400f81a10429408602e80610425407e2438450a03b152474ac74f0da51fe612f82768f8f1fe43e3473b8e763a5280dce291d2140660c98de28ff31fe43d9801f03ce003c0ce818d00c2320a47bc23f0ba9209647b88250af220a247bc5810b0e23da3fcc1cd1fe21fe280bc1bd194d37fe6ff8e90a02b182432450138f0240463678e90a01f14942a4500d80c6017c27484c4a00f018c02f84d3200d402e21f827720131b5c39350078846131a802c00f003e0672754cea92001400e02e80610429400616b805d001e018400f8e091e2208527ffc7650dcd3ff63bb874f0a8d3fee3b2859c9ff308547fbc00f003e068279ecf3d0b393fd67f586249d53191c02e80611d513fce31c87449fe3018c0308ef89fb718e47ed4fef8c260a147f6c6271fd719bc3c54fe9803a003c06b4fe78cda10fa7f2cf7f08793f8e2e185d49fc308cc0bd81b49fbf08b47ea4fdd8bba17a42354fdb8b6a07343c886e1055d3f660c081830c093f5e02c82191d293f560b981b49fa701240b4865a9d970cc47654fd1816e39da7e7c05b07d61bfa7e6c4fd0a0e33c27e5c141058a04627e4c0ab1f8f04ec04b4fc5815604f404b4fc387fa0e027e0c22b0b5607827dfc22b03f63ef60ba81de9f7704ec117831706053ee637b86f90d9e1e0c6ea4fb79bc218927dac5250a993ece7d5809700be0b3a7d8ce9b1bb1043609480b702193ebe11783029f5b08bc12d4e71806a39c27d5c061046a025a7d4c239037539de0238e769cdb04a40868e6d01c13e9e02180289f4b094c16b86b580de084a125c21904961ad47524fa3827e03040774e7b824639ec0714fa19c521be27cfc2e904ce0b227cec5230a913e6e2098473087d3e663aa87489f2f148c7424f9589ae11427c9c61d0b1a18c27c8c0bb02313e3e2ff85589f1b108c36f4f8b884611427c4c74d0ec53e1e31785f90ab53e163938f8384be3e0636b82749eff1c943bd4f7d8996142a7bdc4d30846114a7bcc5b31e553dde21184569eeb163c2ac4f7388460d9c22b4f71890a189a7b7c0ab0a2e04f46fc4f6d8eee1d942d046bd8ebe1af27b5c3670ab93da63728e291d253d9e0ec8e0c9ecb11c428b4f6388ee3d5c21f4f618a5e16aa7afc4d5078613027aec73f0a113d6e29980289eb316e42e84f578e4a3d563c486269ea716d42d04f518f02189a7a7c5330a6200a2760c24f1d813d3616a86489e9704ec0af80969e4313347904f498b96025a7a3ce9f06153d1624585169e871b140fb4f418572192279fc4771e4d3cf63b287769e770b6c1854f3983b216b279bc52f0ab53cd674d86229e6707641644f3184aa1752797c5c30ca93cb613082b2891b12347194f2b80b601647914f298f061d8a793ce9b0c4d3c9625487350f06189a791c5250b413c8620a84ac8007012438387030cd219fc00181b29e3f017405380969e3b00440ce4f1b8c8e0f4a78cc4d5098d0e8619883a106f91a7e3ad869e9e2f0f241998df09e2b00fc0d04f13805a011c04d80670eda1a3e34786709e2318240d04f0f80be13b427480971e1b005c08d4f0b827e030408c4f09897a376a783c60502f200a429881a29da304bc14080de8063027c0188066818f046408e80c70981370602b8049044a04ac0d84db98a6e3b426dbcdb907ca0fbc6db4db99b820f8c6dc4f058c3e194a19ec33d06761812781c4d907a53c0674582ae863b0c743244eff8b92194a77ec22f01560c5c12d43198632192277dc52f0ab13be62e185ae9def132c3b84ef582920c0a779c2ad02560432778c20b0c9137de0a48df68ef305ac0e88779032d3bbe2e280969ddb02e407746a182aa01a433986a09dd70cd41b74ee987f60e0a6fbc23d1bed3b9e1fd83809dcb14bc2d84ee38d1619d2770c261055d3b7e26d84529dbb009c0d04edb84ea1b3c76cc6f706113b5e28381549d970e8c1be4eb9841a192275ac6070c913a2e37585ee9ce310e40684e6981c239b408747958f2a0c0a733c0d10d1b1a34331479f86620e0a3cec01903391e6e26d86488f330ff4198837c8f2f199c3664795847a194a3c9c33107460dba3c7c03b014e0834039478d8aae0dba3c2c72f0e350cde198836e866b0cdc19a86048efb1b6436647798d561ada356ce670d5a380c7384295852a17f414e4775809239a20e7c059039d1dbe1f28eb481cb089407243918aee0e423b6c1231d951dae31c8e8a8b4718d42d1459f8c6a167a2d0c6350b41167631a859c8b3718d42cd44af8c6e12ba255c6370955129e31b84a6821b015c086406b80aa01aa0e8c05903a1043e02b810e86f7012c1bd406780aa019a1bcc04b06f106ce02481b281c3011c07040e3808e038a06fc04701bd0ede02d83b680d3015403442af8c720aba256c63709590ace31c82b2856318e4158411180ae04423b4c7850ee91d663c287588e5b1e1439646dd8f0a1b723a6c7850e991d163ca87788d7f1e5435f46618efa1982355c77d0d551a2e3be868a8dff1e3475c465b8f1a196a37ec6ff0df9) (ReplayFast.packedGroup 6 0x6c2072c38d0802100c06d808f011a022c027804d0032182c37d8cf518aa328466384f51ef6134c3248edb1d661cf47c88c6b00ae04a434185c30ca207946688cad01ca0ab41b988788d07013c650804519f241c411386829d67013c650804d18aa03e463e8eb319a20c3c1544eb385023acc1b9885e9db7013c650804d18aa187c325864f20e23b6c6684eb3808a0a0411287a51cf51bee1c386fa9a8f1e04657c6cf04e91bee06d857708e2112c30586490ff618a41b387810fd61d2c36787af206e1edc16a87c30dbb064474843719bde040214ec0691dc603420c4c7a91ced036e14e837101b618b40c4849100a233041c2801b001a0e1c6a3462b88261b74727418986e2062483f80db0b2618b4027880d20fa07160d58c968313036c2c9804d06e2036c316862b009e0a6c12e829505b641b42388883112a12444478891038a1b5437d804d04ee06241854803899e142a3a3c051009a31641c78c4e85bf014463f838f18f1036e14e80db10b2023c045837109ea362c152849120da11c426a874709aa0e14303808d00fa192440182df1055200e26a801b001a386c1e1836f1dca0f642978eb10ab51d1e30388030e8e1922401c63510222054401841304be209c636c5290f091d1e2cb808d00fa0b7e16f825b0bb11cfe12f818d0b6a40e216fc08d01160b54181801705aa022c08c8019011a079416f85830fdd0b7e027804d18b233546578c6d1d66329206dc0db1b150716267804d0e4a1d0c7cd850b0313032c0a6810081b741b41b88471053a126424882a511062254447884d11222034267825f01b61d1c13a86d50e86142c366825f04ea1b4c3598619101a1b6444e81ab05060c1c0e240db911e104c30c825f099e1e9c2388045068a10f438e87270e3e41f436c87290dae1cfc0d5846b08da09d413b850b05060f8c1ba80dd01b600cc0c480a305be197a836c2a706e212448368d8aa0ff1264426507d8932227281bc5b7206d41de2098e4ea0db0dc424c87cd003600348368d479a8e32fa836c29d00a20e1c6604c3380a230d41c38c329ebb41b44084edb8502217a717c61d054618c242cc05110b2339a6c5c61b0c6121661c78cfa86e30dc40288ded0c360a943178859102a38cc7178ce490b3013c0068019194216340d0885919190dc60288371103a205423c8d3510190dc61b88d7d854e37b21b8ce4d00a234d41b84d2d84be3b6a1b8cd2d053a181c046808b00fa014400d800d0032362c0d08d7d06e20e341c98cd719120dbc0de84db1966096c2e786491c6e0b541814d7d80a235f26c5c0510b1a35f670383709a5b41f46964d478b1a0dba696c0511a5a34d62c983b09a6301440278c9c9a5b0a746be808f011601440278895111e141c6968d7b1b163d746a34d2d811e022c027804d112211846988d351a5a3d7627a80f91ef535f6028804f1a930e3464e429d853a352430d82a520ee35f47ae804f193d41ee83d907ea0fb38cc83e907f912a11d4462507d9c6641ee239847f112138ce30d8e32a0f31e5c13a4d7d8c3620746be847910293d7683c8f5d08f234da83cce3306e121660c88859035623d283bc29d19dd41d60de8cb8a0e73a5413a507180a233e42b58ce4a0df0b6c14f506d917606ac4284f5d90ae06ac4744e2f901a0dcc4134da190ae23a40d5881c9afb38cc4064d49853a37b269bc8cf10a606ac40a4cbb837a32ea691cfd31b421bfa445c2db1c6d221e17582d306491d0627a86568e7b013c02682f904ce0a7a36ece2f08790dc642681ab11390a76238849909220dc414e8dac86e3124424c84710c5a0a9c15280fd01fe35f439e804f06e2227447488bb119e217c26784130c32142439f87410e3e1cb421e846b071632921b8c051009e01344458891118a1ea44548853110e160c267861704be352469b8d8d1a4614240a8814f01620dc43a08e770dba368616f82829117368444a888f099e222c2844da180a2013c2c183731b19222e209873f0e821b3c38f872d087a393c1a2884d04be09d43a3c1870322157c44c473d9afa1d1c0d5884d10ae214c39e88508e8f23a445d885f1116133c12f85090e7e1d043a386cf0e5a1bf413a81bd0612233c2098619050211b26bec81d102a203440884cf082614243a0872d1c9e209a14ecd7d0c3618c42c68da1003600341b7906d053a227445d88f5069a32fa14ec1ab1eba0a72836c05119813d762b5906c853b013c0268f5d053a2132836c04f009a332c1b98651053a214a6d0c01b001a0dbc0288815101a2044413882106e60d346d04f5d809e0134448888f112a227444c86150826133c0d58523109a0be414d886304ba18e43b98f5c9afb013c6be506b801a00640d047858c2a1e14727473d899e104c72785090e521cf2834c04f009a0bbc14a4e45825204ac72250678bfe180c0c2506585aa0b2a831c3fd06f9418630f865485cf04cc11482e6a0bf029c039505d86821812734c0c301dd1cee09480b71cd116f639d85bca0b73d1c31450598eee415e3b2859aa0ab3c5c6fa50538ebe1b327cfc2d31f3d41463c0874b0a8d413e1698648a09b183c311504b869a41262928546a017177c2f0900aa08f187c1778656a08b1784312504382763eaa820c5e9086e153281fc3c307b50d96294859a86ab0d541b28028a07b16dc0c7824503f140ee0d58d82a073))) (q (q (ReplayFast.packedGroup 6 0x48c0508e768e2706742ae46ff9d4a1aec7eb4035806a1f641b987ee8df710b430246a789b2147a34dc5fb0c060a7a345c04d02091a26827811881b7081c06d467f87a219221a3c4d507b10c6e308846b0e5e3d520c4c08b00fa005c0068cbf00e504368048e1681b700343ce4035806a1f6203ac02d013601a201ac18900a201346278cc1011601f400b800d01b600d4672845f08fa11d467384d90a3e01d40868ccd0636319c37d8119097e0b540398df4863701440268c4f0162013c64e8ed10d221a24740822500fa003418d8c1d0f1e01cc1028c8903ce32a40b481ce863700b4068410d86360144046808b068e319c0868303054a1fea086c051009a313c058807d001a0aac16a8073183a00b408684f781a21a2c34d43478116005c15c811880eb01445ef8ddc806b06240288cc101b6122c07f805119c631e4051804d189e048c27b84d90a3600d42e880751cf21a8c0aa407580a2013462780b1009e327476887ac806b01445ef84d9009a313c0918ce309ee02c40278c9d070a011437f8cd70cfe00d40b4906b191100d601a80a302aa1a8c353868b0e320344205834700ea198237fc0a300a2013462781230e8e322401986ff0d42307237fc0a300a201346278123009e32745ef8045079a1bfc6708cb300b60f8446a467f89b2023c00d83dd07a619fc2ae852f09d20f2233fc00d00323ae40ce429d805a026c14e41a98ab203962ff845681b70144671818919820134627867f19ca03fc63c80db09fe0f9405181230162013c64e87ab008a23a46d0881d04fa06a433240db80a20134627867f19ca06240658385011e022c67380db01ca13d424d88ef0846134c3088457068a1ea41cec62310b20e7233fc45f08f211f406d88ee83130624028867f05bf0b7c660467f831219fc38948d5843630b2381c21b0e050e2e1c7838a8e2730cc61c4703843e329a336c1ef00cd11063c38628831319b422080fd031230e237fc08d00fa0c64778825a83132354336838f088206241f78c29187e1c0c0268c210262011407f8c250146102c3898fcf0dfe30dc02a83cd182130be3c5862898531104336818909fe03fc61248d5985219b433fc0fd088119b6220866d089a30ba336ccc503122354336844109ba30bc07d8c7709fe146c026867f1899235602881ad1a4d19b6220818909aa1bec1e584d9198a30bc6618c65094603ec46a84ff18ed153e308862689fb19b421e444189fa062426e8cdd088233ac07c854f09ba33ac07c838518aa41ec1c6845d071222a42278cd899d703e428e4c358c4a395413b44fd89fa11060288441186913f60c484dd19ba145c07c854f18aa11741c688c509fa31ea62ac04d18fa33bc62a84ff0cff119c462454f89ba01440268c7919ca3f34627845f1189100e2db819304f63a542a741898cfe06242018cdd09b203e428f4cdd80a23304663838d198932fe16a81189977186c3174c419d0e1fe261ec01b001a182c304836e985b1bfc767473d8c3e1cf233fc1890806122c0d64401a04e3a4a0c4c4010cfe062216fccbf070e33120c4c40101b623bc02882df1162120c0c48ce485bf100c61e8c41011e022c0288c2d1b76136c16f8450988310042018051188211346168ce49883036c47780511162120c6728c3d80a203f46604c3b8bc209da616c40101b630b44774c318d9e1fe2616c47d1189100e2018c2980a230d23d4c57f11d11c0e0278c29044e086c62085cf185905c60b8816f0ccd11a6333877e880730bc2018c2501fe110661d838d1871100e0278c29187a0134610814d020611c43818497091630e41c78387080631042b58440880701340a681031872122c0518387071e0f8c24b84711842100c1b984408807013c614804d184201143d484030ca230c2220c8fd1176233c2328469088219b43114703880219fe462837311d1100627b80e5080230e2000c7050e06380c33f800101c1100627b840087170e2c66c4cad8a4a16cc2a44be19976329242cc70d0f11100607280db10b21004677485981ca03f4662478d8d9e09ea3a3c01b001a1e320d6c017001a035a072c05101ca06b4660470f8982046a342c3d11de119f61e185aa8b83082c12d44038502089473d41ad81b606b4200c48508f223420d6c0e500a2339c3a3804f193a2f840268c4f0802100c1c280db011e022c0228ce501fa03fc61a8c790162048c656849b09ea127421184d308ae2164332867f0cfa1a1413f82810e1e1bcc666865119d616fc2e08529035a1e1420d8661076e00b467083cd18392166027805110b23272656c051009a313c09180b1009e327473b8859844e089467587ad8ca233323a3c05100b6015c6708c67097e1bea16fc42309e906261c280db093503961c784010806039442c8cc9071e013c6528747071a33dc07e80ff187e0b7c0588123031233540d8c6510ba106260228281044a19940c483730f5903961c3838d01b6023c04580e519b632fc66e81b109ea108c26980fd08ad06c61c3838d19b60e1424d40e5870a036c072849b03611e8e0948fd08df7022c786468381ae04020d8c01b001a0e14072836f0aae0e3c1c684010806036c67a8c8d009e32840268c551db606c4328907111761eb447e86830c52048c3c48743100506c60278ca102d2013462a804519a219540978281044a173c65c81bd0f46) (ReplayFast.packedGroup 6 0x120c5aa504388ee2e5a81fc299204f04fc060811a9fa3189c3c086cf0e3e409a7b6cd470c513d9626c8f649ec71e043124f059e0a1d8a61dc7450ee21e047148c3b0c493606291885895e726cc24086270f021ccc5794cc58d9a09d2579c99d1b9a264a0a5c201076a2bcc0a583f9198a13641e585d50ba207ec2bb8ed51b012d0e23d848516851e363c687809b0308fc0e58eff0cb217e4306861f1fc20b6c2ae82a91ec63db44d0898f133224444d48d81127d3d8e4b483090df21e0c31289b29b03137c0d58d809dab186c77f4cc585aa33e21c8c391198933e671f8efe8297080403183c900363b540a58ec105fa33e20a5ced504020f241a0833f029618242ea8f630bfa1934832414b83aa08041e480150342052a7b1c6050582195a796c2fd203d052e10083c900363b5416a8217079e018c0e9806f012e0b5410b806f0296410c80f414b9e5a0bf40a54f2d85aa051480f4ed584020f241998341067e2bcc1da82c7058a3b540ff81fb20a215741ee86430c0a3d8c7964ec98b0e3b227b1c1cb0cb2187c7f085cf05523db44d6891113523f4449f4e9f861a3a7c3124f2d8cb2187c11685cf055226cc48a89431fa226ba76ac2010792009408d8137027e0b1c00a80d706660d0419f8af303aa0b5476a82171e5a18242ac858d0c0a187c7454f2d87923c2e00a81a09dab0b1416a83cf203d3a2e15481009c7f17c43244af383aa0b5412a8af10792009457985d51daa33e683285fd0cad2bce162811b026e0c92578c3f90ba92bbe2098f628dcf33e408344fd9e5a38fc748420189aa3c2c26184110bea17ec2ff908d09fa13541dd83b50396192432b865304020b6c11a85b903ca006484789871eda2bcc2ae855b068a0d7c2bb858d15de2bc477086e70eca168c294898495e32bc457a8ae315ee1854242837307392bbe31a8aef16e62dbc1308ee10c1e2be62948e8a95e718d45798af9212a2e02587c3730ad91c762c6855a89fb3c2c38e84fc8b431da43b185a095f705d42ae471da11a135426185ff0bf617d420883bb076a072c32486570ca6080416d82350b72079400c908f207e15742ad834506be15dc2c68afb0e3a11cc23b847516bd1c7621e87230e3a1c943b286e10f12168c77085dd0a52188c5874afb95f610f45ab898c95f71c8c38e87650dc2168c770852915f540fe7b68af90c6a254c84a89a895f32be45cd8ee10a5240fa84ac2611dc214a430a8e8aa127164c2ec44fd9e16423426a84fd09853c06046802889fb17fc2fd85f5082213541dd84fd0cae08d40f28019211d13f626a81cb0c92195c10082db1e0215742ad835f0b1a0d142bb89a5136626bc5ab84fd20993c064c98957135626bc31c82610c2a148c780509186be1572847c51b02be410a846c4d5098617d47a64f638c223d8a845c47f08e62d52844c6d704ed421e7a38dd8a10b0dac841c19b0ab9412e2c7835f07593c2e8258f0aa10338a413b507f8ed21d8a83ec1610a35412e26a83bb209640dc28d81370232008c00b81e51d863f5a83dc137012d41c62bf8bb29cf7011c73d5039806a1f32447c035111d3c2e825903720723c2a836c47916e141ae11b85d2846705ec11981e4a073004c00881e50122046281bc08100fe079401181189e1740e426a83dd20960eec81b860906be192416b8f0aa0a3186c32b4fcb8176035a5abc47f090211cc5ab4f0b80c63f2c78586590cae186c11b861f03ca126c01180d70552041281bc06307763f2c81c84d507ba412c78583bf06de40dc16b81fd20a2196411b81e50046176406b83a70205414609b8164a097135416a82c5203d40e626a83bb00de40e281fcfff0b4540ee0e98115012d40e6102903780c63f2c80fd01f0c913f2e11a8fcb0282005c04b4f6d8c6a16cc7b65027887e17b413b4f6d8a4a3db274dce9b0c51407e2f886569faf08dc2ea4c1d8af23072350c09b0d410f5680383d49fa3160481d4f0f82863c3a70fc6011c3d380e0558e0299c31844670466d805e19b27e4c5b320953ed626a903e9cdb08bc7e440b7816e39b27cdc02d00cd073e11081ce8edf028c3b74eed89ae407a3a3c1430e8d30a60548c289c4716cc7da4e11899e3e6a3b6c0470ed923b61698e1091cf050c78445a78b4e388a420cfd100aa016442088e71dda23b2778c05500b21fdc3dc8ef10fd93f46420819311cd3f3e02b80591e593f361ff8237012d3d561fd83a09e8717f41644f2b832607da786c4870a2d3c163c186249de33cac0c98f430ecd3bb60fb86bd1e553b8e13382969db71d342a44ecf85de418275dc57d031e16dc7ce422d845a06e2759c0230022068270fc2cb05a20b5471145c181521702703c1b904763aea701c31f02c936ee0b981b69a4f180c14d4cf99dda0422675c03f01ad338623b841308dd337626b8452998b33cc7038cf69987108c2614cbf82863e42654c17b1c3d31de782830298cb14d41e085aa98ab31540c681911251315647f8193122131366268b1f08ee2cea626c47308f62c9a61bc1d9041d30ce11681b4985307fc612c03d00e5197e02b80b70252197a60ec60f0a46414431248d591aa22c423d88a891ab120423b88c490b3097c6f347ad8a4615e431287810e961dcc31d85468d5719d435581968f57136c22b47a9899a105421e46a1805a1a823cec66b0c511d1e25f811a8e5f)) (q (ReplayFast.packedGroup 6 0x18541b9859b0ec61d642b6858313951af606d8f7f0fc61af452b8b83170e2acc0c990d921fa1b4a35ec4d5220216e47bf83b50c6a43c48288eb50572130c20890f304be44142da86bd170214a487b51078c36390a882c63514a629542d9852521ef185c88250f3876a288435e8aaea1e30ed42cf8fcb8d7a260a794c11505fa130c3b3c5fb0cad1af62da85250326166c7c486bc8b3f294c52c8a550b6614948718f290b35153655a8a21155e2ac42bc85b50a4a064c3078de281b713547bf90c1077e1f8c031854d1e0e036c4c987f5125a26bc4a189790c32097c23a859f136616348288f5b05b6061c86c86cd0db20a0c0d589148b3f097c2bf8f6d031a245206dc4d5220216e425c8f7f076a18d406d895f123a259c49984130c3216d4294910681b718d426a86090c9244042dc8f7f21820eec1df8063076a1d9c2da859f0b1a414465d82db057211c426184110bfe156c2ac8187068a176411f80db1cda146c7f28d2d1e77133c49e459f8b6a3cec12f859f136214a430b8fca8b3f097c2da86350c263f2c2948977132211d48788f270f021e2c26786cf0ec21bf44d190d90b3e146c0f490f29f9718d48844f3b928a24e44a089350c1e120c2bf852906e61b0e36186268eab1d543bf47678c6a1edc4958919123e248c294861706e6097c20987670cce24bc366858d21b2061c7ad47678c2e43c42bf86c38f0e1d6c2b6454d89aa3dfc3f18767125a26ac4d789430b6e064c29190d90da61d3c36185490a9a15ec2bc834512f243dc4d9476789aa44042dc84b91efe0ed431a910b0b6614942cd87630e9a1d9c48e89671266064c30b825f20b2388c21987688ecf16cc292859b0ece1bf43b1874d0f064164267910d124e3f2c28d9051029a3cea886c1930d793f2e495892f1232185c7e5510b8c6a24a44d4893f0b6a14a430b825f2213166c3b187651c521da43bb843504ed3a3e3078e8ea20f097c882d07f0b35440e12f86170ccd415e82b87f8a203196432985fb0be23d042614f5b8abe156c1b58f5aa1ff0b6c728509fa13e175287ec74f1d7627ea87dce9504f53ab675685d89e0f135478350f9854a3e4a5a7c47709062d3a783c35f0b1e1564300904b00a218241af858f07ba15642af85ff0bf200ec78350f7a1260f7411f806503f143d630e90ec9a8f351c6ec46bd8a4a16cc7118549068a15dc1ee85d10bb201942dc823f0b361af40fc50f3829a0c32878c4831bb143be2c28fc8a1db0a9431850eb8c36194a874c63520b21dc42dc8e290ca6186c55a90db14b1439e0c98274a1cb185c2bc8e9ca0af415c36944b985a612e2871c60f1f9543862dc85d4a1bf120479350dd82c2146286dc19321b3097c13a505d867e417286bc58d0ba143561698eb4a1a311dc2408b928683009c00a83408e27025404187129f0717d43244f659f061902782c2d304ce0ba4165471384b62bc21a0c34106661c4a3f1c3b505aa04fc31f84c91d6a3dfc25c901f1e5a3d3416d85f50be218242618653058a16e486b87e3116a22f446088511176149430985791e0a166a3f1c4c9099e1f243f187fb0f7e3d9428d814d210d433623d897ca193097c86442799d2a09e2805c579209931366268b289fa3402c7e850cb85b60c22864c18704e943062158117098542f60c88f9ca16b11dc4c744b985d6407c32b84b9213b17f44764fcb8af218927bfc2f9088b187c32b43b99efe11120a5d09d176904fe16a814b217a432486a90cb09b20f3c1e58215033604fc1dc8093219a43440a283c9004a0d0406b85590b1a3a2a1dcc14b05aa42f486490d5219613641e583cf042608540cd813f0332095c63b80632182435c0b283b90ba200a42c6826f1c1a3f2c06082f91d1504fe16482cd0c02099c13790b51f96156408d858d027e3a2a86bc06307f208f435a50d5829642f463b82d500c6432c1e782151d660b547a182fd2182046c77f85fd059d3d0e7a18656a1a716cc3a250d1826e04ec16650cf88ee2632866c26705ee0b22865d0cb05aa052c8668141219d433616a90cd0591432e16a814b2196433e16790cd8bee3d32865c2d5217a046c0128cf90791432616a8255041e084c57883cf1d720f242fb80251c1a0b240a0811aa17b135485e86091e9942fe76090bf0332083a863c635218b14942d990c39c0215226a3c25f1a8d430676086b5047a175285fcec1005201c410950bd85aa13541dd814b00c60ed4796901f05f63d342f886530b721ad43fa87eb20b318d429285b320b11ad676086b5012d340602b80550fe23f842b58d00a16701fc85950bb81060f2285cc58b0afe284a85bc1fd0ba9395672a8628a16b04dc0b290b38236020c01283c8a15b0ccc85650b185ae3ad2857c7630e9a4122856c49108a142ae242847d172d42a626d860b1e99229601a88a4910700d444150a7806a2282852c48f0dbd40ee08b81d509b640ec014806f06d20f72851c2d503a631dc77f865707920b0417e833f06820ccc3028fb30c8601bc1ee50a1819609da63bc01b18ed427e11f830c9e4716cc791509d88e62e7263bc08f0791080676085d4829708040a58c76a13718d4294860f0ee63d8a83ec4d920f931de8478659046a079401383c901263cc463b508f87f208dc847509987920d041998558a12f060c0ba855aa12b0a8414b508f83ca009c1e4508d88ee) (ReplayFast.packedGroup 6 0x26bc4d58fb7125940661ee80a9201716542ec44f986ce115c22880cb08e213e44d94fcb88f612145aa4fb78b6e307273fc5b71cfd3d064d585b712590d961b280db1e821c4a7b2c419094d1c4e30584db0e260f2419f90ac9e830d94778c0db0c16108c26984c30c361d8a389d04f1e9a1c4a747c61d0922392a1b2c0db111e0d9245ec5fb084a216677f83c886cb0d9442c80db1472182c26d8f4d09720ed46d689ad20b216e42e88577117939fe0c98f649c33064c0c889c49bab02a40394dad934e132c4cf4d51859e0b2c11a81e090b3036c42c8a398c16136c827485986ca036c30584db111e21642d985251e9a28e46d684cb124a35444cd4dad924e268c6a8c1931d1d31de0c989be9643132c486485981b60d9444784db0c6a182c7bf8f4d09722c9c4cc89a1135224fc26585290c1e21643b88f27082238a43c184710dbe2c82592c48516a128e61da90590b7228e257dc60105912bc670c8626911f136c7a248419bc2188a3dac0cb0ff10d9606d842309a6130c85283bb077e1ed41b290c100c6223c4528840911f223c2698635076a24bc4d885b50a5231dc3c849f78c3e1812447c42309a60d9c22b80cb076a26c4294863f22023dfc2dc90571289210608a82d5207642fa41ecf270ee2178484047b581b6108c26984c306ca0d9c22b80cb08a211c430584f90ec73d0432b44f98bf218347b58627030e1e321b2c0db111e13e41b2863f135a0ed42698423125e064c292883d0b361ed43b1483d89a62bc21b2c0db15f60d923dace290e9a27da1b2c0db111e13e41da8a750b6a134c31a87910ebe44045de85b906c913e64478b250c7e036c778842309a6429415583b510821ed43c0883d1baa11c4280850309f23dec6a880f91b59375687186290b0a25da3dac52509a6108c3a586cf0ec23754791859b0316064c0ca82230f6a247c75285850d6e41241a2834908ae1984065826304ed210621184d3214a25d44c791010c2226a42dc86c38a521b0a41ec8410a2e223c59280db0846134c1da82ab0c7e42944208451068a3dec0658e7f032620f4523847d14b52106238848b107b210441e81931baa1e04314900b0b0a2d6a6eac4d30846375241ec52509a6108c41e8a470b0a18a43c0874b0d9e1d842a485471e46166c0c58195068a0d2411184571d4a032c35b827704c61982796c47d172528360c68a0c9cff43ec7114dd58e961b3c4fbce2313ee09ea63bc75f15e2166a592c88f01b62c9c21184d3214a18d43b88e290f061d345908b2508e211441a28c551c452c864ba8b2108e2121428b89a0964f16cc2da892895f7134c1da8afa964b438c73f8dd496433c9c6ea860f1cfd2bee82c8af18b7244024fbc3450196115a447d0a901b51d6626984230086153601f8456827f11ec5b840db827e261c06d854d0eb2443459287590a9a04fc06d888f21ca0ed451c85b920a20b6c31a90591642294c4fb85b5048a37a251cc71318ed1d66882854d964a153235acafb03c1167e20c8a508a9b04fc06d854d164e3cb409f8f7f15222c8c2948613164216cc2bc86b5203228e22a6c0db1e5a04fc06d86b51efe15342cf84d90a361d641fc8eff15e21964306823f05b63edc6968b85032629622cfcf7f076a167c5bc8b8516fe16cc26590e88b3f3dfc2a683b50c263edc2dc859f21463f2a872c97f09962602851c4c920b2260a7dbc65918ee0b6c1fc8af10ba208fc2bb866b8cd6189274fc26705a12e962d98fb7209129be20c8b72827f036c5928f2d027e2c947bf8a6f20a20b6c35a8969125a250c62a8915048a34b2537c13f164a036c35a8a6f09b2146c0a6875907f23bfc57885d10c1a08fc2bb89691d3e26ca537c0db1efe04fc35a8ba5135629bc5e08ad9176229e429186170c6e10542db885894df036c09f86b514de2e7e3078611173d29be53789aaa05b16dc3a24a6f9efe0ed45374af38bfa0b42537cba515e626745db8a6f159618dc2db90e4827f04fc592c0db0d6a2c9209fc0db027e136435a9110a03f0d3480f90489f930d347e4901fa05a1d4267cc413172104fe06d8cf9027e3cb635a84b8827f182482784c901b604fc5924cf981b61ad459287131efe0ed463b85b9221241648854c7787920ccc0138c7700c6196432982fb05fa17f40f080972166175416780a90c8e0f7235ac0db18ee018c16a90fd1e9a33e480f8f2d0be20bec85186b4964b0b4c17586591e860fe42e58b25079138067009048a223146c389875895f714cc57d510f8dae374a5d2c4cd099e2e92886c34107920fe486b5109899a133c4cb51058c0e3d3487ec4c9027d43de26c8f4c917b24bc45e89ac8eb30f243ac8f16a1e71d3437c50f180860dba7b6c60f1e4d3d4612f87731ea13c1e0c78de2970f072c10a4b25804e07824fdc481158d223e389888e917b064c863488f89b20f2478b87590a351f8e1fc85d08eb3005482f46bd89b2145a25cc3410e260f2206dc0630fc60efc26a90c11efe12e488085b901b61af4783875914ae22f45928b8715662d2c5b8825f13f6223c5c549fb8afe11f47b6818d13f51d667bf90f112421d644c2488f8b1a41447ad85d905b6061c11f8d2c8eb316d44478063076a14a430b859b0ec638a43ac90d9030e06347ad85770ada27ac1b989f28d870dcc2bf847d0d8543c61da8a2115622aac54e85b50a52)))) (q (q (q (ReplayFast.packedGroup 6 0x16cc3a587611f3a3c1e78391089ec73cc441f4f07830e072c107483f91d200d444a88b10b1e2394291860f22d620fc2db8f06916323a4307916b11623d8a8dcc2550bb1432e2e18f60918b432c83048b1806a225445891b711c922c64628035112a23a431091b911620d748a951b9806a225402883ac91631c7c01a8895068a307431f8e1506ba22c28dbc05120953cce16a8f32a2bf06f469840e581ca15728a9c8d5118211cc47743eb89ba0faa8a3c5b322bd44262d99146a1cb136c8a9508fa2124392824c5a9211d30de2d990488cdb0b5461b409d813a19b27cdc09b1f353e2e2698f8aa063187415290308ccb011c3324e4582423912000c047000146d609180e08f47015c3d151a189a246828d9c4d90a35094e175832504a643a28d8c61b0ca608f482851af89de146a7a5c23d1e953d1e7a386249e9317247a451ad877613028d5c4ed1dfd46a619091a784623f128d2c2f305e2025a8d1c1630649437624590dca34313a428d510585a644121edc05d00c60f6a8cfc05f00c6131a780c53106b615626cdc0871e012d5e5ab8d9aa33b14cc0cc855aa12f425c0f2506fa0de19aa8cdc215042e093c0f251998b8e46542ea41f5839a07d28b1c5811631414e2c08b52962b458c23b8483162936460e6918120a616726b4c35b084a115a6afc05f00c20b3a68cd18f0ba91bc603186f09a2b05241654d0f9a1e364468c81ed1ad1343e68781e903de3452687cd0f03d6357a8cbc07b010e096a7a9c529039a3d4a8c7c095231d465611582310b59464e0e682aea323010c2ac4e6b812239aa8c7c08304b544be1a083c8a1f718040bb912e9e3b073427e46f380463c72378c333005116fe2df86f30de1038605880e09b6f095410b43eb87d636da560d0fb1581461e13780ee96af2d5c24291868da31b4413a43438c0618041a1518d852e03dc14f518b847206d28c4c52f1ec216c40ba917a99f30efc1e94a6f94de33e45bc5187953a2a8c2408aa8996332c46435185831a460e12281f2838f06340e35181831a3a428bfc4130b6a3f928bdc5b10b8e077a134c26922f545f60a38106a23303a40814cb1a23232c28bdc26b0051316662c846719d145e611d81b4a23306f464b4d9f81d6040a6cdd119156935366cf8d9b060e35328bbc271066945d63288147052945ce05e80bf0c0945c624c862e8187030c14f5167a2ce32c28b7c2a5052d45b6130825f150945ae40e858111d12ee650881ab177145a621584c29a5b0b7469651678382325a8b2c64d0c093c5e78b8df4a11b42345a5847d16e1458e589847d163945861a68e0086870d0c885515f8a4a166a8aec23f0bb13e067c08726a287450c0fc4f1787ee3c5a72dc4971cb5456e17d91598b9619528abc4ed0cb1167e20a859e94df105453750e785f6439c1644e23877e00a213cc19304f2388a8aace2706510d961b28548a2a70d741e9515186ae115a220c4410a9141ce8398e22a29f16cc6f04f2588f63c928a6c5b70b6629e2857c5791bf63e72220c74f0881403e85791468dff086437f4f518c263d4252bc5b70b66295a6f0c6231bc2403a81ec0652079110e8048442941b283486c507984be41e28a5d051226a13d263bc19118ed452612f86190ed11c363868750a28f14942ce514583224502700c6351c01450e362875288ff11fc1a687a8a283436474a900ea27f064c89ed073201d44ee31b8635175544e62948a729ff71ddc2928ffaa26f06ac2b751359c6e0ffc828513387ee13d2898c3f920ba0f2280fc47f203d44be2ac80430339164624c859119753c963088f24a25b025411b902a911716e4445512b876a0d141e9512985160b22893c023004e10b2874c2eb21d144962e485d0a24705ac33086b71d490d4632d870106a13cfe3088f3ea24317f432a4f578c263d5c3d4511f8b9213d288ed11d0afe16044f55045a08a09d288ecb490b1627e288dc6370c6a2dda88ccacd08fe2aa288bc25f0c260a0a5bfc24506112d5e556848315452d1630f82a896872d145ab8b43222d2d3e88582c8968b2d145a79118968b2dac5bf847d168944665af84751731445e5b98479169944561fb83f921d5444e16582cd00c2442a888c05f00c20b32886c3ff1be5442e136826f005143a616682cb00c217f4874509da13a4202882c2eb0645440631b8635176143f611581e0a1f7106455b50e985d638b416690e7846e195285fc6110c262ada856c09509e9428e16490a18b4e1812840c2eb0cad39f60238e7c9b0310442f68d80a0af184423e8f269f6f063413a4ef1819640a26c0d0a108ad2f060bc819c938706444e14b9f84ce0be416548bd84ce0be4164483d831a43623c6c46b0e5a1cd2389c83d0bb6179c81444f99bc61e042f58cae86cb178483940db81b6223c1b244b98f1a18a21b2c4b906ca036c27c871309b6182c7bf8f4d117a2e7c5d18bb11b5a29e45df8bc115b2106430c86370b6e36025cfc9a513563edc7788f41173e189c79387810c6e179c36790e714cd406616d866a9f6f11c423d84850dbe2d52778c4cb133912e606d84f91472136c3058f4d097113e677884f88ec7064413d44f981b6134c21184c3022a0d943058063077642948538f7f22021d8c7a685cb012e13e421184d3214a40641a28fb7177e29e45b48bc115b2064c2db857b21b240ee74a8f9c9f6f) (ReplayFast.packedGroup 6 0x467c27a4d23862e1752606c46108be303268ac261056707341594d038c2e44da67ec5c30ba1334e344822d0ba5071e74c81c6998704f409b909c97c30bac89a90511c6e0b4c5f04cbf858e239c8514be1a352441219fc33f09760f225e5c0cb1d2611c472a4b459e3232fc2604b3f832613e256fc19109f123be26d836708a123ae1ff91a691cb050c68a48dd89aa130245dc1ab1b41224651e8b3f039a2b7a442cbe11921220e05080a518f5217e023804b189d21560e181bd194921360b98f148ae715cc1779061064e05747a4484b8c16134c32448458c8e084a40cc4811ead200e02084508feb38542098e308e8f076416682c90c0203143a385b08007159c00147ef846e07923e9c617035621ca3d3d1a50cad1aae26d8458813b06440c68a26805f00bc0f786ab01391e8626b8e588eeb3f64710470786221922382c6130c222a7a158c26505611bc60a181188ddf016402b8d02849705ac0f4824a87eb009c012917686f7028c76b4339927a243c0d589a280130fd419c83828007000c1bd800500121dd2203c38d080d1b2e0238049050d1a7e1e18f188d1f134427484c28d1308ec0dc44f989f20d962ee836489f313e4312468789be3df2334c0430345197e26b8f0c8cbb136c1ee45758d3e15b22b9c15705da0c9a287c6d71d211436292874f0eca3c1c2a4450985ae3ada272c0430de111b62b585651b51119672f81b687df018402e821110010936052824d08121c6436541e383c6077c0c185aa80eb01d4347876c86eb14bc2d641358aea04d4143432f8b86174a196c5c30b590b8e2698cc282e312446f641519d264024708413588ca199a070c35d0755011630d80e1008a11c40268def168a041a022c61b008a1fea099cdaf1b4a159c6bf404581c201143e440d185ba118a022c60d01c20114699825f2052032c13e814d0c420134745404581a21acc02284cf026604d430f8850826b00d409a860d01c2187c19741358c3e2132099c0d10d660114267803504fa1f4c3e680e10c1a0cba022c60d0d66189c3c586fd061a1e243a1850f014a0114185821d02660f943d080350cb9034630f86b30c1a189c3c4874302e20cb43bf87290db21e0436780350c420134171884d113a1e9c12f90d92052032c1ba813502a2034421788030936053408141518f161bf43c4874302a21434052830c826b053c06e82e11c8a04d21bac0b1083a11b2068c03300a2013c02280d10d0e0dd42358c9d08363f4a1bac37706ea348a171c6b30c1a0cb407086270f121d0c19783ef0196188402682e30c1a038419787d289c732c440843ef8c4e1e0438f8e112052097c428432f809a123c6f787bf0206097c7784171865a1acc070860d009a212c441825f02e222142478def1cae40a20b8c6210c4e1e0438f804d1c2223940658170865b1acc070861f0c1a189c3c487430c4217ec026885304be40a406584e311520b8e4018171829a3a2a070c8ef0be2023c04582e301c213d40b885fd11da183431387810ec217c42fd8f1909aa0ed41e18e090f861fbc3fa8f530f6d05c625a868881c323bc35982e301c20cbc0b885fb0116005c08c84d5098505c630f87bf0c1a189c3c48743065a142c3bf872902e21f743ec841908da0a041f7432d89961f720b8c60d0c3e189c3bf86d90f121d0c3c084e50996142405181710c9a334a0b8c6370e521b6439986e30d9e011412f8283050a15cc4678879083237342548e931d223b842358171065a0fa4019821f0cbd15ce0288ce70ad633f2272c85511ba097c40c828287df013c65142e38d6611ec171432f8116005c0d9d09d023613541f740e191de06cc07087ef0c3e119c19743ef8be2413a197c7bf0f5e06ac69840e18c3e1acc30685fb10a6097c17186270f021e1c3bf871f0eb61b6427188a9099e00d442988cf0262137440a8d370b020a0c16d86590b7215cc2b783ef0bd20cbc21f83791c0a0382271c035214a2242171c035112217ec171446384c20ac2171c4710dbe23520d9c8ef0c1a187c0d98853119e097c40a8d370b023fd414341b38c3e137435988ef0c1a11ec27284df09c6118c42f88dd04be153c7f787810efe1b3c36c82870366104c47588ba83670c145e582250e5200d4026846f02e2199c197837b0e0a1c1c377866905c606cc7489181037a211412a8c4a979701345e544638d6623bc23d860d009a118c313877f0db21ca42378d3304be0a1c2b48bcb1ea134ce30f87be88c71acc26f861f09ba0144027804d0826118c6998dc711d63d726e3c051009a013c699861f10aa20660d5881891d717c42fd88ea9b4309941414af1868a0eaa477c61b0ff523ae2698689098523a61b18f748d13022c00b868891cb133c2408af0918b061c25c48b18c722256130866691131b3c31c82610cce1d142648d8090af325c2b58cc0903b0e9c22b46b3903a1acc4778035112a164c8b886b30c3623ba41fcfe70c451ace474860f22d600d444a88b10b1e23946d088890c4a1e1c359883f047e173c46288570322371a462c60f0c4a1e2c37e88c4907f20fc2ea487384ca0b74141483f806a2254458858f11ca20fc8b588e90c1e18943c086cf11d60b5436e887291d716e48dd85c311d536864588f630b7220fc16b825511d200d444a858f11ca148c307916b0b8623ac8dd87570ade36841509068a377)) (q (ReplayFast.packedGroup 6 0x2f7c091821f01460f8c001469584121dbc34a8bd08edf17c42fb82550d530a6c20746958ede07fc2e786a9029a190c5e48bd517ca1e4c02c80a307ce03f473d869517cd1e4e5e48bd517ca2f1c091805901460f9c05886648edf173c5f646a9843e089c60246958a3e04a22ccc0592011150e01c80d6881325d4202c587120d0cde02080d6832f182432282571d823b0c02e8ff88273075c094c6090c0e04a45bd8477176a064450841298c12181c305847308f61eb207dc5070d29039e303860b16d627fc6d48b9881bf0ff41c1403180622f9205cc47716a100c612a8011081e03a45e48025004618242f885f70c16093c05c803106de037c3c983a717be06d45f3829b08c203e40eb8bc681bf182c3048031002200941b780e70172095412b840f01d22f2413e80af002e00742e888eb17d20f9409880df0d2e1c6420284fb17ce03ec09c40318172095420780e9179209f43048eb317a202bc00b801d0046093c0f38bdd006e04a45f585d10a8623ac5f4813101be1a4433986a900622f140ff8bd502d6065c0df917917a504a620780e91792005c00e80230be217dc09481b5053e0a6c73680ff01f20eac5f38bc707f6075c22f8be882531824303859481cf182430380e68173182430380b901cf0e142ca833681732f3c12a840f04fa02bc07380b901762f245e6812901be1a5c38c8408881f181c1548bd88813028c207850717ce03f45ec40e7979e028c3048eb317a2095c127876f1c0a173c5f683e701ce1c5420440e797da2f1c0128017003a17cc2fb85f503ce3a043398f9b178a07fc2d68bd5044605ac0e8859917c60fdc3578097097e039c064476f979e028c5f4876f09fe1c5c352812702a9381600b801d0bee17d46fc81470286032209cc017003a17dc2fa8e05027204dc06446798cf21022702c165092a38127efc0eb053d39de7f08fdf042930f65f28337866e0e545f54337870a30f473b8bdd007a0cda73bcbeb071e2f7a61ec5d1070a190c30485f70c8a182c12b824f17ba39dc1ec82150b5230f419983f91d860dbc00981e511ca036a73bc6430c12182c02183d906660dba003ce770002001c1bc4cc9999242de64b81bf190d41e67068141059114660ac8518992b459c6644c81a1f6067a464c1bf18e1227e2678908910b031408c41c3910a070c44f8c85038722140e181bf1929227e0e08c8090530e1c66f4825892e18ba3d9c8c910521ecc2c588c9104a40a444f48c98f661604412857f2052203a459c5250c2641e2456c8ad08ee120446448ad915a11ec459509d80c601741a35089882611dc21f508380c6018402f82cd05a2191c30184c68faf1f5c267902f0fcd4116243851ea06b136c1b383da904b20943d9502980c601741af83d6a03707347fd500984421992641c2d31abd1ece3d987fe87d30fa481a4c1b8b6a07d480d86c08f67186c2bb91710f651fce36790d88fa3320c3e88c1703d2306a3e8c1eb03da32123d9c7b30fe6160c3e84087810e02143dd83029ffb018402f8fe785f23a7a7e9c06300c216c2226c44d06dd329e030805f194d3df6030805f05aa0b32653c2d30599320e60c8c8303de329a7b7c49919753d8e323835f0b1e0f742af8e830bb13d762e190b706593d5e013802504e1388e211845701aa2d140698e229de3136c1b380e49daf16cc8a24e55986e2e943a985e1211139164a884cf129534de01284290de33c6437884c09083210461b4d239312133c4d34caf8c7e2b7e2c38ade96e3133c4c14b3185aa1f640ea8b4e8fb300a408b9112887301840318ee486db0db484141998a6606647b54431877a16aa18fc5f70c8a357c3dd41d788e2032c3ec81051de2075c18f823f029a34dc303860b08622dcc76b8b1d061a1bdc37c86cf0f064112218cef103ae0c7c11f814d1a6e18243038439086212045ce8b31140a064418686f70e9632bc2f5854a886310c44c645018276195a0ebc6431caa0f745f28431131a2f5c2188ef11a6e1824322860b0a0213ec5f48d231c8a0574240895f13e62db476b824517a2431c528804303422dc40eb82129cab2f942188ef1014e348c4c684fb17d105be013838282d305a40b782748fb33bc40798bd88f5b2e140c889fc886334dc72287d9087210c472a87ad13211f667788e4508e21f640af81591a6e18242f9860b16da22b476b84f90b662dc435e9199012e0fdc1ff85aa9ea7184c74390d89dbb010c76e836e9e2b064448b4ef19de2190c7228483090225bc763898c8d2b1a544ff4f0d8bd609d2778c4710196040c0848d370c163c345558ed71de13c36303860b16e634dc30986250f021b3c76b90d89e0f19bc3ae4ef18c1618245b6860716e60a3483084f90b66170c5b84ed78c12182c4f9819116d93ade321851e96f718243058b7b032227d274cc5b7167d1eb6291860f0c4a1eb43c082730e96152a6fdcdfb0a8d396603782169caf148c7fe4e558c12263a700c5b31c01391630389949c63235446843378c12182c19b4e21a1a2260a702c6431b41371e47585d09a6f34dc48586090c0e36a45ce857d174136a62bb84710c8618242408587172623344658da18bb23dbc28f4d378c0e182c5b986090c162db42c389f29a67057c28f4d238be204f40b28d2305e24562691c13d02ca34cc3ec85f1012e0ffc69186549a67190c2fa80891a63) (ReplayFast.packedGroup 6 0x86439d80a10e5e13840aa51c982761a4a8e3d1c70ab140460c89010a38b003400b91c4a38f3d3c0cd855ea38b035c0824885910a38ac08c51c384c247060c8913ca37f25742678962a37b15dc61a51bb84160f723bcc2190ef146a62fe85f70c0619ca8d3c0d301aa00a2716d1111c591a5e051869690530e3c4144d37877e34da3a3c2d50e8d07d62da81f4a25b024489650df89ae437a8b3c5f322cd467e26d91508d93095436446ef80aa1bba89ec5b32279407e267901ea27f16d489f51418b664502795c5b71e5544b6178912c99f3135467c4db785ae36da8bbc4d91d8d403e2d9900ea1d30b4c8744f2989e63ca285cc58521712f1625f8bc49c8f00fc723516b82ae0c9a234c26108d1349e25f86ae871317ec693416ba2d605ac1c6838919b145ae6728cd70726338a8b3c5f90c02346a11cc2390371094e1698252a2c3185c45d515981a63d3a8a2c58d1c5d450e12c858f0bb144de2788efea267123c7c6510587661e7c1d850df8912114a81fc61f173e099c17c903ea1bb0ed41e950d1a36605640af8f490ca619642ea85f10c3e08bc18191b309b23d3406d8f0307b200f482f507989ae4372804c5230af615b27ffc06f1e2d3fee2c181ab1b192dee16b8b7a983b3ea46e782c8911330741a290e30f0222243bf437989e60de27fcc09709e217341bc4f75842e084416a87ee9b8f0d7c7ba4a479b8e17624ddc4db08a11136020844c8ec726ec3b18a1f04be3fe436986cd0eb61b6452385770b1a292452585230356185c681888b0505291e7fc86d50e4a032c65d8a43092e12445238e11148106160ee81849ff31d8c3da8a1e8ec7032c15290311bda291c52184911482384439386d71f2626ec3b18a4886430c8432b4fe98c263a727e3c2eb064242027dac1911e192fb616d8bec9f4f18e413287729f4314fc3b94f0d8eee19043a786d71e193e6e2db81930e961b3c786cf0d0a913e4626790de9bc311ec6f049d795be275a783c47b0a9d3bbe6dc85b09a5f35546b682811a5d20fe2098611107d3b0e29186150bdd3ade21183c3168a115a3b7c5b322c11db6297876f0d2a3ed40ba803b04061db2740c35f0abd0c8e2bc860f1d110c86191832111d619520f5c3f703d539ee11c8ef49cef008c0138f5b06dd386e01e8eea9c0b0f7426a83c907ad36a62ac80431d5d364e2e18ece8f2b163c79b46938f2a195a125c0a1060e0ab412543e980b60fa20e7c16d0d26073a6b5c13b02ca02041814d6580f602140b245e38ee2178c2a34d6191763c1c6814d5b8b3a3ffc1574d5985ae212a68dc33d06fd34462d883cd04292f8e0c88be304f533ee30d859499530f0c77c4c758b860f0c1bc4c7189023cd2637cc6f18ea06f46384ca3a2861522647c1d905aa085263fc19104c23a2261ec4db1d6923262d98ffa837f30b40df8c6f191e13fc64541bf919206fc65184ff193d30b66798c7f09fe33ea2e3c5c71ddd1eae1b487aa980b178c6f14bed83960aba5f1ce950a952f7610882170c8e0b5482483d886670f741ec81eb86660f220f4c1eb1a3634440f48d1697ab0b4c1914bcd8c8e0c8a5e2c14322650a662fd860305312dee12a832096d70b4c08c4b51a35634cc04b4b0583e63a9c13a469d86ba1aaa22ac36308aa17fc7ba410f8d3a043a426c1871ed51eb60ec85b08f2700a429b81dd0edf0f0c2d8476d80e6020470d81e08e3318042fc829683df08f47e341ed8176046a0f5c1eb1b2607b46b541eb83de07ac6b04715855218b408146ad88f6120458e46a99cbe06d234bc3e302460e342308697000a001a34bc38d0246118400046958a5e15721c3c331070d1a460f2906503c119e68328ca905a10de632985f90b55000600083788ce73f640f2433f8b5a0cfa2ccc14501dd103600981b4880f0cd47d343e78bf6194a1efc3f7067d0e1e1d1906285232dfc7d08fb684433e4422941979e9217520b5ccdb070e33ba04fc635013d03ee16a907881f32f5c1838bda813f18dc31c8b0480cf019c6ac821d1ab5019e10c82211ac900c604f83e10cf2019a001c003179e2f6407c80ff01e62f1c5f38bc903ae118422f8bdf17d2014401840e38b2a1742018c13d07f6065a001c255000609f42074003829a09540f38003009e038c2078be51792028c091803102022f1c1458f1301621db45ed8bc50d2207fc1048e8117aa2f440b58599039e0f7c1f28bcd032e050c5f44031800600c43228e770c16150a071c0e701f60534071810681f7000c0a686430c12181c12a82a905222f9c081884d17a2147c5f2812901f505be1fe816f22f1000e5e9800301c6039e07b8bd881c7013412a840f01d6065c1ef814d0c0e182c0f38be71d6e2d0c1c28be50146141c2068bd90e2a03c43398bc71f3604e45e2820917a1000e07380030be217dc12a81e7081e2f245ef8bc50536048c04d8f13178e03f45f3846101c61a5c38c8be507c6101a073c0030092053432185f10bee181c305825704aa079c028876f05520a7c5e48bc50246015404d8f13178e3fa407e8be70a3e2f9428380e70b9e2fb411383e71859039e5f385d117d637dc5f4845f01cd000e2f885f704aa1a5400186a90bee17c4303825505520a7c2e8820917a201440ff83fd032e05045e48bd517d62f340df86ac80071a5461e820903fe2fac00181bf17a1000e5e48bd517ca))) (q (q (ReplayFast.packedGroup 6 0x54407082a5114a00d440684e30a9e15dc3e4804f113a183c1218289031219ac0de8c988313038401a81510486099c14485fd054a2294406889d0d461e1c3ad860f09c6153c2bb818d106e061c046804d0032418479785b90b9e3dd485381e50a52083c2b78189037a405c63181cf1895090e0a8804f009a090c16d861f053d090e0708151054a229401a880d0f922274351878b0dfa1e1c3ad87810dc6183c271854f0aee064444c8609009e0134335830b0492090c8af81bd188e3264091828f08c6181420880350e7a218c13082af2136072c19688a088c709f401a85210ade0fc473e873d08c6218a2a7c035032222640c387c9009e013442a855b0c0217e444e829f0b02183c80c44e381c205441528035101a229444e86a30f021b3c748873d10c51006027804d04ba1784837415182a240e21b8c25f23950a6e2918be2835b035c081415181c2014415484991a6903860a887c9035a03841b886b311523c1c3c086cf0c222354026829b0202032c20087f910d21cf4428429b829a1acc4548f070f161bf446a804f061a011411f829b10a2351c0c384e286e340e4045807d009a123c0b2810681c3013481c8495238a40e402880e0835b06b43fd429b809e013414a829b05b6097418586d120b61be40c390b70f06153c40a4151a0720544430804d01960dc2430c0cb092a1a2a0a8c1ad20720544217804d2389054623881511fa2133c24a86b282a3234424a86b31c220544393887f0dae1cf43fc8860835b37b4045807d009a124424b81ad23bf05940804d75809e32c26aacd6f1aaa15ac6ba51a982161a3a822c0cb08b13f1e26b9044977b0b4c17591111f8d2d9e308861310a52d8e8d28320942f285c5b18bbd0b122d9a5b1c5830afa2d8a50bc9f1142a15ec50b4829905233ca83dc235235120a64148ce883530d9c26d81a89fd716342488f8688ab123c22a477d8efa0a1a0b9c53302e6156a45dc2dd11763fac3514fcd84c21b3c7488773030e14842ad4f89986e001e7c49146800b017c83d4001800e00140004e7d80ae39f208fcfcd023d477616a82c8a3b7163c0d051d99bae115a6f0c6111bc1475e3028c33885610a401445d7986645e42eb51d588ee12044ff51d38a3e04f428b51cd99d60cdc2ae41d182da087c0e851c785aa07641094fcd82360b42766c0611f990ca65518ac906e62ada0f7c6471d9a0ca40ae81ee909b148c0c8884ca37714d429b91a6a29b164c67e5013a026188a3cdc60b0f3540ee1758de585a60b226dacdb5122e15e44894db58afa161c4d8446d9b6a11b46c148eb8caa23ac32b4bdd939e275424089ca95f313642ec83d9015215d21aac58f238e46741aa47ff83b20dd2386c5b7048a063c651457587b230941e94503a29a29d42da8bbe87cf064436e857d20750e7e4d883e7135a26541cf898908260b544ac82610c721c3476143e785ae25ac48b8f6312f60e7c4c482d512b226543238503134e26c42c187ff0c2a18e41308731133e11d4209878509ba0dcc2f785750dd616e41f38de48fff14842948f5d1365140e16b896b132a0e7c4c48f6312f611d420982d512b2098432389b10c2a4564281823f03fa082c1ee83450ffe1484294855b1366173c1ba47ff8c72199c38d86f5099a1ffa281d159122e3d8c4bd89b10b0626541b98615073e262420982d512b2098431c85d50b72140c2ba85210a5247344d945038baa265430a839f1312104c16a895904c218e416b896b1bea2f7410883c30a06072c4d98af9055d456632386451d72081c1ee85570bb138f610385d89b43191c24a8da09c47061c74847ff933e0c24281c2dd128a0b6c30f84e90cad0e7e28189ad073e245c0c882d512b209843ff89b31fc60b544ac86dd0da61d3c0c8820b1be226c41a28523109b15f42a547ff8c8e44f48398577068a46ec2ec45038c8e19141b385031d720f72281c3670ff61ffc3238f6b0bfe140a282c8ef0bfe3daa1cfc39f1ec60e7c4d889a70ff61ffc16a8959132a25ec282899f0832137c426439f873e0b5c4b582d512b209844d6891703221b4416d82dd128a41842e189b1136615f489e4de589ba130c085846301a20b6c22289448e6311e420c84df0f091c3636b86dd122d1c2e1358de48a0b0b54323870a8a07115c2ae80d522b10e7e4d889a705aa25644ca870d1d261b34398839f133e106426f8dcd109a0ed4872897a873f0b544ac8e9304c218e43fd87ff0c8e44cc4bd839f1c7a388c21182d50c8e47542d983451d6e26ca1cfc9a70a0a140c36987fb0ffe265416a864706e60e7c711c9ad0e170d9c0cc8e22873f1c2c2bd839e8e1b269c16a8959132a191c06591d308463dec22b8471091e0d144bd91d70c7e14141b389ad0a4615ec1cd870d0a8d475e0658f7b091e25ec323842308ae0d148ea8367135947563fd87ff0af638044d983c31ebe1a7c0a18347040a01bc2e385aea3a7269c4cf841909be21344bd8e4f891e1a72426c2610c7211e43c28e4f0a42148c39589ad0d9e213474851d18b86194a199c6470665473e0a1811ca39b0814106855d079a16c28e5c613186946d65ee85d48e5f3f6410846a38c1e160431244e19332064448642b192ee160448341eb87ba07ac1ec42198a52340a0aac2dd04ca37648438fef0f021e2c09380b1236a1b8c37e8e791ba20ac418486a300b2) (ReplayFast.packedGroup 6 0xf0c654867d03c617e411a8f2e88c7003427487c708c501f600680950106024c03e43b98b6e01143b88fe507721d340c990408a9f133c4b94543839a356a063c0c7098914f665789ee8a333f942ef8f268a170a9c6c544e389d241f2234c4e908c731d4868444f8c36396a200c5cf0ae50f1e0c8852304be440c66243c592da25244b88975082a011448382610dba25dc36b8ec312dd0ec6006902f09de3b042ea85c31ffe3d221d7c61b20a247248d943158dba1b5c76143138dba0c3e74a8eba861b09547f1430b8b660a3c4bc42e583ca1fbc11a86548587136435e851f1e2e029c82f8575002a1aba15bc5b70b662932157c4cd12e10a3e2e180e285133e9c29e87a8848700348d58200844b120474d4221801a1a7c08b8f5f07860b1477785af1bee01b41a3408f83b22bec3d640458c6a01144bc405189aa3d32022c045011e186c30380510117170c045408f8c6a023c4bc40e18b8619f2047c08f01c22d0c04780e1093601142e18bc300a208842fc808b81163cba110c5c30cfa0142047c0510442134427485ff0bf213042d2808e8443014402284d109d2170c32c832d011e0adc71f41ad8aa21812097c19312e903860288423200e011409781ad01c2077e006869f022e1e4a070c0510846134c0709150835b0144070842309a60da422b41a189a63dca0cec52f065904be31a897881c301442698423008a032c070861b092218bc2288345025e15dc31e86350bce18ec13b86d31c521d3c2f1858d16c104be006861b09a6108c803860b23760f0c302819d098d041e0068db881c3014407084d309d23d12070c12f001a014480380cb01c246ec2698423008a041c26382bf0b61041e006804500a2401c06580e12376041a0cec2c31e5d04be4258050820f0f1c8d381dd0659038631e86350c762da45ae8b5508f61c4a058c4e90a2d023e2748652811713541e185af056e192203ec3c51ff1014631b8970809f2f142d5404d84b21752022c639129100d6274868f0a32088200dc00d00ba150c0148dd700330d5c4dd400d81c20034153800d0512011401a863309321f32006c00d0f5d005e2b58db0801b40e402684d504860034022804d002e014424781ad089e0eaa00bc7fb001a038415082430d661efc00c80170fb9006602886131bb218942408587209622d200bc243009a190c00680e10542011432380190f862d9c00b401981c2023c04584f52101005e3c086cf01c20a84022801700320aac13091811d2209c40c387810dc61dfc31b80e1011e022c00d801709ea10b432b860505b60c4c29082af0cce072c107859e801b013412187fb01c241a402284c90d66013c5b3807d0c4e1e243a18cc7091e0c340a6800d0a16325426e83170cad003607084c9001a00640a6850b09ba195c18b91db1ae901f6070906916ce1acc028847111aa11ec345844f10a6032c1d7825f23790136027804d001a006403e812f033a06846ba8cc9091e02c4083419d80fa0d8c2c7819d0abd04be097807d0c16090c070801b00320114247858f035a077c29c8f2f061e19220d6c0e1011e022c02681ac83bf038402282a1091e182c02880170032413c138860508920eaa0d6c1031ef60c543a0412f80fa182c070804f033a0b92058c0e1062e173c18e85f10ca9028e6a28d7309fe35c203ec19d061606b407083b1054203f4200828f0146013c058807d0c922f445eb808d837a2f4a03ec0e1011a01f4006801905ae0b4c0ef40b181c20144027804d06320c4c5ed8bc717a62f245ef812f044a0a0405883e30f4a19920efc07303be1f443db440181c2013c5e7831918dd0ec6185830d809a005c0068682861706b407f80e1009e2f640ce831d196106b6121830d011601340d6819d238a3234701830a861b454c718428f802e003406b814d009e0134080819d051e327a172c31903850a3e0708305009a30e46298c8b024602c40de8cb70626333c11282811da21bb417241ad809a005c00681ac833b003400c828f03390c2e1d88cb8851f038416b800d00323c443244289892e03840268161020d090e070818982c245da0a8c4d31eed03861478243031203840a882a5091e1cf4185830d11ea23f414488ce861b03840a882a504860624247873d06160c3447d88d1118221fc29184130c2a18e436e82610f2d0c360708151054a090c0c4848f092a1cf418580450b021a8c30787810efe1b8c18688cb116a21d4209863904c2199c84d852111f20cb45f68f2e861b183c0708151054a090c0c4848f0f92125439e830b0b02011456f819118fe16cc191887b0802170c47b430b905e20844138811102a201c871860f0a46104c31c8468851f090c0708151054a0134147882f1042209c87187810d9e0c2c39e88071d26032c6f7810286170a3c0708151054a20bc4138243104215e43e490e30f161bf4307818900a245dc0a683ab061a0d1411f8ba50baa170c415428f851e090c465830b051e233a144c58705110ec602781bd19410c2e0a8818901c21cf4152805106162bc4426430b8ea61d3c36b87870dba1a8c43f428f848606240708151054a01441d883ab0aee0d14144828f11f6213439e875310fe1b5c36e428f831201441d5834504861a8c3c0874b109a1faa144c24301c2054415288f511fa1844312873d0f02404443c42498c6a37a2121d1b70313)) (q (ReplayFast.packedGroup 6 0x22c2488cbb0aee0a3c2a187eb080a25d22a1c0350116124465d8577051e186c26b82b71fe2226c42788a31dae203a202c907126a3b5c4bc428f851e022c01a82d918790cbe16e8542851f022c01a8975051e401c30d913705c6143c26984230c1601f469b8885098e12447c58f7b079a034c3db87c30e5d0b8e279905102820b8a18ac4f50d250c2e2e183b121d50a3e022894912ee25bc4b8890704c2106418a412f8b863cbc35c85fd0bf2013c165403592f60a3c01a82d310f500d64ba830b051e00d44ba808b025e247c2028e98825f35644b84035806a25d4097832f051e15e476785b91b26011448f897312f2132c80d457985de411c75485090b2a1e4a197c879006a25d40228935123e25cc2658e7e825f275c4ba403592ea0a3c43f812f006a411c4268894806b022c19780350af209940c9827506461b343708b6516b2345421191a88af309940c9832316b2108c274868f0d72042c16d876a806b1c145508193006a11c4552857920250cbe30584d71c1229142749078825f0a3c097902f112904be4ba887f0116182c14784d71c121b14444832f008a25bc0978979083222ca197c28f0f76022c26b828f20f2122c8e984ed0b2a100419748898e0a011454f8261032610645528523215d1b1638280451486287c20c8a4b0a4615e4362910308e21dfc31145a1839a168243fc08b0c160a3c26b8e0912ea28bc0c9887f15ce13a4823888890ff022c433860b051e135c7048975093a224c43f88958c3e411c8d584ef0802402a449ca2f0326364c444ca7d04be0c8c574487f808a2b945178ae715d629f420c8193116521e60458861051d218e30f9047054244dc27984010ae5218616b879a851f0a3c4bd42b7a3a621e2147c86310c221ec16a82b710c6218443d82d5149216d41478b6090f71e6c0454879a2b61d02362c61104c2148c2bc86c490c725d44308863129209842d9804512f225cc03e840512e225bc23d86111e0e10648098fa10f01218e4ba886101160adc2458035205e218a43ac2d90c9121a6291860f11112186430897490c70a3c3d283b189da0ec2430cadf120d214e16c879a90a3073488442b7851e0ada426c4e911251d7e23482108e931d243af9108906f34cc04b403589ae108c01a482f81921eac014482ba15a0c0a413c0811bd52086130913e810f0bbc043868a902b13bc32b48118cae443432a480d868a1d8e6c08f508807114c22880cb0ec60d1420146c59d8637ec36b8345208a3a4a058cb5b08f62d4a045c08b01620bac65386c5100f0a9c3d347fb808638123c8c4ef0712468c34146c58162022c17582d30b2a1b140ab8509033e1e4447281430bfa3cbc874479180fe02441758ca705a61ae47a180db03c2004c3c8807307ad1b1616982eb194e1b1412c825508021a0c32a86590bfa17e427883f71bca23b408d80231f811b16192815d07731a0c2e9438984b21004341915684030bac1009080855f239c08d826f2145022e045896c82333a54426408b92b60464045897308e625ba045c2af0c0e02c408c861b12ea0e2426a8f4d0772022c15b43b989aa153c02286410d8a247c1dc834507ba40f448343898fd60e242a780450ee21d34483819112ee15f47ce47eb8c36170c7f883791e5e43ac17e84f50106463c0cb400d801a47623eec00d1d99001600680048fb300345b147cd801a475a3e4c00d18651f1e0068bbc83df00340f747c3801a391a3dfc00d11d51ede00691a686ab00341aa47af801a36823d3c00d17c10c8600683208f4b00348684793801a291a3c8c00d1ced1d060068b508b8f00342e34407801a101a272c00d09c9065e00681968e7b00345984713801a1f62376c00d1e9d15ce00685728da300343d346b3801a2d3a345c00d23491a0e0068f48868700341a14269801a09a2332c00d22a918f6006910a8c67003488945e3801a3d6a2efc00d1f8916960068faa8b3f00347d9453d801a39b2287c00d1d8111a60068f1e881b00346fb4401801a389a1eac00d1bf1025e00680968053003401443c5801a375a157c119016225d415784cf0a7a2d7a157c96f168625ec30882af0b6e16cc4bc891f06f3170c79c81d90c0217e477c8e0d178a194a157c0451e4d080688f86548233003405881190c36456c24b84d9205e474c5a8411992f60034817811908d20aba08cc0b112ea136402281190be2187c7a689351cfe247a08cc00d205e46ac08c91b30ca63d2c32b4119808a13a41d8896f123e16dc79f40b1878a135410080b102322d1c4a483790b6e42c4520437993d60f9c5a442a38a4606442a4850f0ea504661e284d512ea08040588949078a0de485882b70546046454f8b5513da2d4c2be8ed6823304644bb42a3801a38bc1518e491d9e0f5420041198c2a148c2098045120e15f413081911d0902c64b683c509aa25d44a483c504020de4058854f02310ebe0c890c6823304641c4c5b312f1046602287711c521b7448340b1801a186c89b860709d21f1c058865723620464347842923660ebc07a8e6d0276176478f862d07ba0e24206836e8233050408c842b11090de603e83c4840325b41e2807d0b4a25244ba897b0a9e01144bc85250b661e442cf896e80fb00342e18ff1078601f411a83790401169600684e90f8e46cc0af81591e92038a2cfc0450826184444a42358b86) (ReplayFast.packedGroup 6 0x30e62478859a2661b7c87285fb084a1abc42c4c338b663a72602c26d03aa0b3c07d81ec9007200c1ea4bed802203ba50bc35d142e1e6a4e5ccaf13952f860c385048d1b184c31287810d9e1fe47a9877f0db2097c36580330c4a1e043b086350a4a3de45d2818b0ee602d4195868d1ce12f6e1ac8cf897ab064486c4bd393a23a644da4bc7927e240429285b303221102335c61321b219ac0de911697871abc06d4b878a522e1a5dec1871de12e1e0d583730ae12e0e36790d90a821fe239dc58f1d01198e30986230f021d2c65685b30efe18d412f81911f6210cc4f144a18e760a1224fc5b31bb21dfc31a861304be10cc7934421a1b600dc7bc85250c6a184c12f87f903163d44365832b016a002c33186bb0842127c25091471e4603441118ea484ff104c309852921360dcc2b8827f19c12dc6209909a942f3bb478d83df0cbd13ae7f484c909d51d8e29485bb06ee15b22b9cab91d32288a2a0c18701963bc2275cd47068a15043b144d1854215ca202c4d109d50bde17b8404810f0bac04343b189d20ec2204c409142d22ee30788ba963f176c58f433f87ee0cfa585c58f1615023e16a808e96df135469b42978a620a5a5b3c2c120f52d8e212919e96c30b1465f4b5f8c6a3cf25acc6171ac10fa602583e896a716dc65145878b0e31fa5a8c4cf18e1232631a88c8963f18ec6024ae789aa3ada389d0830e25247e31c8dfe8e7b16cc80f46b39a021bba2a3cf7d0e79149e88886b286930d242938546901b18a43c086cf0e9618d4292880d186d1fa648f8481219910ce2928ba50866199a3a6c4cb1331167e49b84cd127514b655784cf158d0bee17e82fb0b3d14ae3b88e9d0e9a177430886130a8e2ae21a8c6390c6a2a2a067c15d0201033630986270f021c7c3f687e91306263c58f84131c2a033c0668f510a5a14ac1a84aad96a22b9c5564b51890211ec5554b4f819605425a4c6370c6a26725a3c93708ee24e2598c985099e268a58fc9832112263a4ebc48f13ad2c2e1b1855e95f7055c2844145828e051432b4af18c26183c567413f890204fa573c477156d0ac615885772249228e08a88a3098a180c47248a3822a131a158c2b10aee2b444514ae581b613121dcc7b30aee143c1dc4ae1a24a2b46740835f1b8e176474185311c092aee26a8f288f2319443c84aa594a63c9a2bfc60f0afd2a861ae90e500120eb254fcac909022ac252bcf3b126d13ae0ad84ea944f295c51385b31455295e2da85b715a1294e5938f40945f295c52985b5170527d6517889f13e9275e1ae90e51f1a275a2d0c2650b41292631c8635161915fe308861315750ac6158857f0b16244a523cfed222d0abe0a182ae87170e2c66b839519c529163048ddc8a3314642f2843c945f133c48748f981de040246ac47d09062db2332c15d0cc9233e04890ac901f27b430f84d7102a122c3a040c39146233c061468f81be3ba4329429786b21562074c61f2129030e451868f06be03a4451829701851a3e45188d501d1030e3d988a3101e061c30f86090c4215dc46a85550086398c1ac82690c0a030c16d83010bb2174411f86830ca202ac8d9849b07221a3c47c40c3916a187c2bb90610cae0f7c517842d0046175c0614a2f8f6615dc27986830bb202a41a348d5916a15dc2ac8531224a28ba14bc8b50c3e1cbc17787b30aee2354021835904d20a8414b48d58aee15642988a2e81d3228c2bb8e810f6615dc4f688b50c3e03a440a91ab012e176405580a923424152074c8a30aee157c731855b11aa03a4310849b0f66228c407911d0aee14cc2eb86010c3e0a7c18085d90ba21a0c05581030722032c2868fd0948718e431a8ae0945f15dc2ec8e831c0927b617f85cb20c127861b3855893af383c1d44893a3aa224a4bcc52f1b8d25d618e851a89d713ac28d480fa23a25d4407847720a525d62c5857f08fa2802475c1e1045641aa14bc8eb02e60a5a1d9c0fd07650bb615082ed01d703ac14a46ad8d5a2ca423b8b1e923f433c4c048fd81be174247dd04b007600241eb48f9a2c62782468c60111a123ae14b88eb036923d61b38f8f11dd23ae8bc82510ba51f8e3f183d691ab1ecc2bb85e38abe0d642f148d1a1f6156a467c7b30aee06a6780836703521564465c5330f6d2306041809302c9205630f8301102916162c29070916b15dc67e48b389022dba454cb3908f62cb2451c8a3122216044d448a59fc23f5410748a38c4236d2450c1611d8d15e631c857885330a643544409a17210220f1c1e30b5d22767e58b5c9137108c2698b44851b040c146810891331ecc2bb88958a1e1762449c9f308f627d2444c2ff012d21fe17a82f7012d21ee26d887908a611441ab87b690f3136c21283c50f6e0da422c484f89aa0d1c260806d0f91213632183d2906f0f4c70d83d8901f27b423b89ea900717640548f168fd7200c229476b9c6a147a397d04707fe3b3a383c49523a620da382c2e917a91b1626689988d1f3ee418445798c6a2c2a2a7cb71134114362a7896c8887061c5c3428f899a10542218e928513105414440b981722d1a045c5b30a1900d604580351cba0a3a2a1cf2f05e6170c30584db009a1c1c0cb428f806a022c747828e880b099c0a381430cf20a7a201d027053d0a3e01a808b080a182c14784d31e9a108c2488cbb0aee100c4ba4405806a))))) (q (q (q (ReplayFast.packedGroup 6 0xde066894301b200dc066810508c6167a082c2b1019a18d401b81050b6a246414280d8806f188406c848b021200dc066893e81cb3a6448c4037819a0ac401b841b0f021d2c20e8cac806f033425c849f01ca033415881e70a4a132431f86350c4a2e946f187810efe0d1401b86cf0ec2272c21d834b08661ef4749826321ba088a24fc0cd093e12e63088938893f0ac406c848b174a0d147ca8f8b084a1af43578f02886f08ec32a40e5856203340728635093e04165a38e9a81cb033415880d9091618d407285b3144e033442e866281cb30ec06584370d55036606c80cd020a039452b4105820a03640668a57056203341b38353030e24f4265893b169e12e21a9d0351de23dac06980d50dd909fe7488a82820b036431f80cd056218845e380e50a5a2b7c5ee40e5927a1214265893b226624d206cc0e506a6033431a82b1155a3a6c08280d9127904162da80cd1231036649c8aad0c521dfc39487810e661c7c3108611126e2bbc20980cb05522504294909b11620974498827f093624d41b9810501b2338213fc2d51c2a0d1439d827f1276128626a901486a7039406686350562188425084210b663ed45ee40e5819a146407284711b92163c47a40e58562033431a85191d3616d448c82b1206a0d9c26d819901ca032c06980d50dda23147b540e586a6039228cc0cd0c6a0ac42508519158e16cc85f8e9c8a3311ec24285190b662ae228cc635006a393c0658c3a8943033431a82b11d36127e2d9893e88cb44cc8054437868a14aa210c9fb155d107604e8bd28837189430885728657261c26789a4819b03341958613056218943c086cf125a20f448a434f9d3224b2144c71f05110cae0f380cd0562107429d8609086e0cac26c834f1e9a255a1a7c6130c4a1e2c37e877f0db21e0437186cf1ea6097c61a803305ba3744184866b0ef10cae30980cd056210dc312877f0db21e0438f86e31ea6061c12f841d0842261c4d284cf0902106c4ab863905ba0344195834f0941106e066841d0842261c4d28481099e0ac430986250f021c7c7a9818708ca18ec20d446585aa033420e8421130e269424084cf0c260ac431287810e3e3d4c0c386211f2214641a2855d0c0214cc4d78c1d055224540d58bfe886f03344b4442184be184c158845508e230d42a08d46883b033415886130c4a1e0436789ab17aa245220dc9930657104c1958e1487673bc41b3819906a7066c006434f8902105440c832b9ea20d14290855c84ff3c946e6810b076a383410183d684473de48a38f230446448a116c5fd0fde2d9c32a410989b211541b382a907661aaa066c109019a184c1a782b10c4a1e2c37e822d08e21a9c817814d02b209fa116cf53030e11c428286210e762d0a0b4c48508fa2e52084c0cd02120a1481782b10c2618943c086cf0ff2032c12f8621148a1e9416c84ef09d20b0c78b85131d1603647d180ef1fde008c008826f05b601cc16880810d21042608480cd069e0ac431a86130c4a1dfc36c87810d9e188412f8f530ff21b2c0c380330e76126c1548169068a398c6d2822d0656143459883730356227c4c6422d8c26291c6bf82db045a06e44138d4c8657184c31287810e3e0cac70a89910356242a195c97d130a0dcc4b641698ff2182429d855d0836368c2ff85210bf23d4423280b5065635fc1a981690e021f5432d441b8aba368c29084371ea10ece1d983dc85c3106488141098562033430986250f021b3c3fc80cb177a3d4a066c34f0562042406684710d1a388485a86130c4a1e2c37e84d91172147c8e9814d04ff057c341909e8173235405c40cd82120d3c066827f14a60a16817866284ff0ac414286130c6a3c9c3eb89830d8a13a43d240cd8212184c1a782b10c4a1dfc39487870eb618d4142854f1306263c066827f13510a16309914f108200dc31287810ec23de429285b30efe1b6437186cf0c6a097c3fc818b1e4e3d4424f86cb0842106c20e8e6681bb0b8406e82848213042415884eb98aa3d4a084c6210552184c15886250f021b3c27587b5021113ae15884eb08e2216440644eb869e13ac30582b109b6184c312877f0db21e0436789110cd63d3416e895289d70ac430986250f021b3c31a85b309d62102406c68d1017202c5928b92901711f401a46ad899a258222ad035033221e447743638eb615c21a7c2b106c60d3c31082a912be184c312880b08aa11dc35684950b1e36ba22ac7870eb61e043678613163a43640c3873b08a9202e30986250f02122c3678be121b1116600483aa869f1164158834e8cc70ec43d2434f92ca0d3c58a8662869f0e1430986250f0230c43098ba50c4a1e043a58cad006e1d847bc85250b661dfc36c863504be062c7f486cb0ee6257c21980b508360d3a084c48b19ba0424082842702b203ba3f9c2d5180911661b182b10c26135c2458371019611641a28ba512c911565898b23170e278a1b1c3630562372c22a86ad8c26188c3bf87290f0e1d6c4ad895f12ba09fc4b3445588aa0ac43098dcb0c462e0c3c044558562184c6e586230f0231c41588dcb09b620344b243b39cca3a3437343638c260ac461c858f06c61ab431187811d02061c3f943638b1e123c1b18455161623a406a83b301a636ec6d786ed1b0622a40d5880a9873184c1588c390d5a188c3c08c71a37e2594631c63521a5) (q (ReplayFast.packedGroup 6 0x18842ca407780ee094645a82b080ef01dc30584db1c1201dc51c8542844b0d1480740e58c22184c1448a2280ef0944112879101ca01dc29285b30c6a24dc3098ec913ea3fa203bc1e7055614942d986350882184c12f86251bc62e943c0877f032a062c1a587610ee61b647bc8415082e1b2c33082230d6e1c441db807707da3a942ce44418a4a16cc49e84810ec611020e9c6c903a636da072c79101ca09423c8c2250bbb0b4c17591111bba17c484087910ca910ee2dc8284844b09441128ed708762422112c5dd04a216cc31a8a57127a089449b45dd8bba150a21dc6130b6618d47f48c4108762e923b1c191120103962d9863501ca184c12f913f124e2d44490454384a2150c12f8ed7227e23fa2a1c919104224c2128c251061a150c4a145dd89b24004219865b1e61150e5e98f52880b062401a4365995e106a1a7c63715dd0946128834f1d3228ac4e18f52869f188429d85430b8617ec85280e2862f29b45128a5b1742298a144c1930b6e0d920b1c2d309b219242f885f705d623b481d90e72102195478785a902c637d41e98c2906490946128828916160d3a144c317128624b430984d91f361e041444317a05e056a144c62308e23a82128c4050a7609445298b3f12590946072807d211e184c74c8625118a246c4908925124e1e041448fe882b709447f1815b062e0e22128d1b309b2170c7f191af09da01341288096880b1eec20285dd0b6e24647a9819111fd17763b1853b18aa1772202c4050cb64682045c2d704aa022a5e9c19112291016202902f09b201342ea857507761002047c3c30f5a023c2ff822096432c844874bc7924a132c493426d804a046a0c2c26d03092ef6133866c9113205430f85c70ca6418427688888487187c40a85c31fe2090a336cf3321fe19b25a6c2f916992e8629182e096c330ec2ed85e718691d8e74c8798830b14dc0c2443389b210ca358c3670d6108b60c0822c8a6b18543b140ed84d603b219fc5ff067d0e6629a83988033109400c482f96c620ba3d2d02f0f49213e15f8b6080f701ec427401b8072006a398c6370e612e6e2d98de081d30bbc07445439fe2150a5cbc15d064d10862108e9a8e8f07643a38f4283a70bac0e98509198611a45c4c5c91e61271e12f8261138d2c7e15082e916f5022e79885b901151c1615087048d23182c34845dd963e177474e4b879eae41725c1c05f00c613125bece0b0fb92a7e2018a9f207d232e30486051196114a44ed0ab11392dce3db815096cf104c4584b55883222c25a7ca9f053d2d362e19060968f278c6444b1d9f3e3c147f08b1c964b45cc8e64b1da04e0a52190c2ef0c3e0c8258ac3a70a3d2c2e16982eb025d1e5e29487968cb7056c32d4af78baa147c8e981630b8d2bbe31c894e95c30b540ec8d1095bb191c10b4ad782b2057c2e34aad831a3d4a3b5d1950ed5100e2019064953f3f848944a838aee3cdc15840ed8c3e03b21d6c38b075a00d21f7c05d0cd60fba523d1271cbd07a603081e887df343c1f741e98f6601740f44a458a1e3f8a4e5c5cf139523262dc88c883d307a40e183ee94670824037819688b3116478d49fb86022222076c30101da0a7a4f1cc9d037a32ca4e5c0ad0d051d263a48cac934b03ec08d42b396122bdc2398afe84cb099415941cd839a3f6c8068b5e8513120414447b58f6a3a6a3eccfd905c91ed63da8e9c88b71f644be841912fd0a1e22d82868297052c5c247d9882a104c4c546658cca2afc30a8ad68ccb185c30c8ba083430c8417991370cca1f620ccc1a1033126168218b7c92b72e8c5dd8473171523d62398ab482ff06dc6e7817f065923ce4498a11140a11cc4fe45a18b6a1682477c3731ff523562c78ae0918b18dc31c8a329187269c4c48473132922e649389231b9a24923a6c74d134122b6279811322d115261b9854891532dcc5c48373169921762e1885d1e5d10de31b863915b906ee0dd8fa9086d227e16e8a368d0318e431a8b10834b1a040d2865490f304740a081430cad217677a86528df70cd437d484180c601ec2ba48298c22183c5cd45dd8bba430a40cc5230add203622c83d28f7b129c7b2841516d91ed63078613153d1e6649084cd124919761ae865c8ef302440f087558592050416747019f8617421becdfd06fa009c3804741899a262a373d17d0dcd1526291856d1f321522210cfe908411c0629a87008a37146c4c4437d86fa418c6fe809503c51c068bd85aa8d8b18dc31c8b068d1b22b446188f308e6234a1ccc3c10b610e5e3cc8390872b1a34650439387260e541cb839919b10e4e1ca8cdf072633ca361c02506dd0e5666d8cef072a33da299c5330ab91ac64dd903507891a4626b8e088acb1a442b285671b551a466bd85631b091a3664f8393193519ae65090751919198e020836e8cb7058c34145739a92327a2a0d08d17462e2c23a8b688a5b15fc79a4007800e32b21c5c38b105114ae7738fc321d5146e266899e8a3314645aa8b4b08e62d7228cc519211611d45cb4519a0da2df20e4c6b1039112e636d9160893f1d54312419983323bc2219c3b10a35066681a836709b635a41ee803b001a066403980830792387220ec4d9102a187c81789ed0e81106e48684cd12110a163a58761186e44ac8a341098d8a260a082c26716de09a206cc60f0c222cb2066c6110d85) (ReplayFast.packedGroup 6 0x32bc4fa42a3854615dc06190f51a450a8e4fa843516621a8414c87d70c2a0b54722863f0546153c7b1850d06e643e46918b43073910d659886a105321f5c30a82d51c8a423c1a28ad10a9e3d8c3b689f50a1a0cac1b98529086a3a4436986d70eb61e2c2b686a30b72435c691443596620d148478ad10a9e1db419585290fae3d8c286837313ea10d430a81bd21f215c4691875b0f0e1a8a568cb310d420a6416a8e450c7e0a8c4fa47d792fa133c4c6443593ea1a8414c82d51c8a09845688b310fae06442a78b411d262c7437e830905b641842dc8f630b8643e4286832b1a46033484d843512f92c763eb81910a9e2c745984b418fae06442a78b310dae2c723ebc6a105320b547228ad11662423c31f8e910da61b5c367874f0f161bdc30f8f9d0d460c242a78d2305b644d432b84f30fae163444a46a195a22cc44fa8245031a1a842a785230afa3aec5a987530dae0a767db827b04c60a72350cb3113ea2d043c086a096832cc44fa8ad1031a091431f86bf0d9e07e47db827b04c60a7458ec78b0d431a8c87c8d22853b1bf45bf8ea3024a0a7426786a095a346fc16b82d31c8a27d4130829916623edc36986d70e9e1e2c75d86a30a9e451469149c388ea41da48ccf190f93419c3e447eb8b4a1f7432a47e3877a0f62095c125025634ea3b1c03716822b6416e8b108e7b07640ce4719882a1cf2382c601025e0b04196428384be0a0a2e2c15d032d08ce11989ed045a1cbc82382e5034a0a7c0a381750a1211a46db45bf8b1e0d7c56887630fc50e5e1cb83928ae7270c668423b84763f521f9c9190cd50e360168c3e85d314842ac40c98bfe180406442e798f231ec1c68c7c822b15cc65040059e0a3e7c0ed81150b520ba42ea8259000a1c12114c22907e616fc17342e9877a04561698f9f03ba099c3f582e9022a0a8438c411585a63e7c13381db19063c1417485ab0b8a29d408a8401064a11a41a34a7585d20a8458e404380860f5a3bcce19142a063453a4025804a009c3bc4ba58c82443c74e4ae18a5e2b8434a477d84be06ac3be883c974306ac0e3c83d048a071a5a8c5b51b212cfe238841c95ef09140fa432f8b6a0cba0fac18d03ea3a9c8c04aef991a322c1c68c88918731ac1c68c668a8f066c2a341c186e607023f4c7e911852b7e31e82d095830b6464082d0950b3efc2e941c1996633a40e08c9c94db18b42ec49858d1226121d0ce0f07423c6a531cbaf158a06ac505411982321b7252dc2d50c12023c29787ff03b242141cc85270c7a3d9c07d8ddb22c9063e0c789d4887713642ec85d50aee10ea522c2b10c4928c6040807f0605278e89381789233246451881bd13c611846234a3199121184622468f827604f4828433d867a1a3a48cc91908c2312a512c2dd1461270e666838d199d261671b8e7b21d524ee1c78ccc8d87004436147798ef2046c6a84937845e38da492c38d196d24664f18d6691f708e43448e3691db012c66048cb9dce3f0c329426b84d638aa462ce8704f5207640e845291730ed400348a187023f0c68c48938c2a1fd2410c469042d1fae7f0918b05911e468ce80290336178a1b6c5ff06da0f123bad1310ca51dae40a872f080213423b1c073002200ec2f1433b9dce00241bf833b09811d1e1af873b1b8e1bcc47d86ec8977182430f85c31e5e06743298f6106020be43ba83f7097613d2334c6110c1e2e521adc52f0cf909a62118f8b0fd60d6c13488ca8a9b459c73185588347068c334854c8e4706d489386a88e230d641b5826886430c8432388a08d9719144738e5e890f135c30584871f8e0c7457b448180de02b214cc481124d0a5630e860705320a5235dc72f09ea411a35bc083077a15d22a4c1930a91107e1a6841e8a9315ec2a4466d88ea150a330c4cd0b8f104c23a8fc88b3b11a4109441f86e6185470a87f50e4613743ad841f0ca5150e20986150e350d3e30f834e8997099c17c8f32894b136c1e94481899e2482220c4cb08f6262a218c3bd03c5107e2dc900882d3125426c880c816305a40584417876a0d147c443ed801e00841b783da81d70c04075434f85f23b8a09fc13f13090d2e27891ac862f0fec1fe865885f72b7c44941d1821e1f0a0c5cc650b5a0774014410f804e3c2a03bc5c70861002e005857700ee039667e803681bb064c5e340d18b6e064c6ef40b585aa0764647807100de0e6402e863d0a4e1d5417d85c7077a16ba005c077006e03947f8800b05aa07643a38ef905fa0ef4522400b80ee00dc03e80e503ce165c18b857f07da18943c086cf082e0d2c12f87f91ea606540c586250efe1b6436587810dc60d3c06884cb1d3a14fc3b980b50832107c4a687db0016374443986bb03a103464a7898b1ba2034443980dd03a202cc087434b80ee00dc03e857f0c4a1dfc49889391276250420c834a882f01dc2bf86250f021b3c4998bd512090fb62bf86250efe0fb41a7899713462e844c643ed950a2b24560834b8a4622c218bc43307621ae47dd8fe28443323c33680710c7903961a58e9904420394312422180ee00dc03e89250c6e1e04399877f00ee00dc03e8317124a246449588b91246148c88184a51e4901f67f885c300fa19f42ff85f904423cba1a5c077006e170c2ea8ff10a760edc24a918f09b20d2a1dbc5c3051217421a5c6a70ed614f42fc86548513))) (q (q (ReplayFast.packedGroup 6 0x35e48b89f5168d027628a85110d790206542837480d30d9c1ae859480cb01b41ee403d8aca11b2015c1d509aa00ac0cf901500fa00f406d8ae509820ae43b3403d89aa00ac0ea819f202a00f478d85571d7e176201ec4d5005607540cf90150c12413c03e8e611a4e0f7c01e85530b1a019413389f680cb00dc6dd8069055226c40e28080807b00f40d88ac0807b05d4475402b80fa13540158609209e00f40328117006e017c2f1858d13620aa403480810356381c64b4081806e2512034c037122d019601584d515ca019438e806921ad019626a802b0c12413c01e80370e760aa403289b080d3194470f4065867627d4660403d89aa00ac30490150e76075413e8267007a3b145ed806906ce0dac04083d90aea019404c80a909d20be430f85d921f22d0c24d85510cd618143e684bd02ce33bc6508c6b19da33441f08dc0810300ac034836b17b61354762860903aa036c69383df04ce0be430f865521422b7a034c02b17b61354762901503aa3c6c2ae85330776036c69385f905ee01a404081e11fcd01a643f80971c3e19ec74f40659706430426284c100520afc833403d80563f847f38f7f0c12239c4f6861f0d5100ae06b8ca9007a0efc06d8d2707be05ec0158e071d3e0bd41494041813a26d40c989d08057075462a802a80730dbc1ee402b81ae32a401e80db077e349c7f380391576135406b8ca9007a036c1df8d2702f6413c1da81d500ca0aac24e83dd02d219441688adf04de00ac1b0804101de0f5404c8c5d184e02cc0888e730cee01a460b40ef806e15dc0c783870b9e15dc32885b9006a03bc577862d196234bc4e9800713a105a626a803907ba035c654803d01b60efc693817b209e2aec32483df0776075403285d50ba205a4055814f0c9e0ad43028ecb03061b9c1d3844d1c4a23e20c7c9b3135a251476b891683070aa4720862d15de00d20b4c0971f5a2bcc8ad40399576035c654803d01b60efc69381d502d200e40c185d501522fb403941838ca2461c1684169807a035c65480db077e349c7f3403983aa035c654803d1576135406d83bf1a4e05ec8278065007202a47d683d50b9e053e89082d08073075406b8ca9007a0f3455d84d501b60efc693817b209e01942ec85d50ca22b7c036803900f60594289816906fe2bbc4b783f3120d01ee38a8100807b075401e806589aa210201ec0d703aa13542ba8081007a381c0da817d117a0be430f84450d960b4201ec1d501ae32a426a83d90aea029c05488870baa46842dc83d30bb20e1c2bb8099007a0d1403282ab1232045c03d88e70c9619440c18645057a0cd430280290a42059c0c78a5318aa053c47f89111216245448786151736152448b90930069053e6378b47029e25944b4895f12c63b5c5cd8933054625aa0a7c14f12520914642414f80961c344968923124e403c1bb814f0dfe32120c7c91312ce26a4386892a80f71354260906700f5060e32485f7059106060c78ad282f719142fb82ce81af10ac15d864502f60f0c0c180db07be06040ea80d7226608ac87e8cfb1fb108ae1e183df226617542d38cfb0c09035e0bd83c301b613cc215864502f60f0c0c180db07be06040ea83bf0776035c1158fd681af01840f0801300463f6432580d7012e13542ea85df01520f741b783a70c3e03bc081442b82f60f0c26a818303aa3ad432490e9173e0aa462a8bf6830712fc06d418183aa05ec1e188eb0306060406d83df0ba2194432582cb0c8a18120bdc34709aa07542ba871309aa192415f8f19084610ac0ea84290bf60aec03080a9014e01b42ec802907a620dc2c9817b074e2c5462a87dd11e632323eec7e90cd51c4e0ea840d98aa2f420eac4d505aa2c740ea88a30c92000c2068217041e01bc3ee85d4881b075426a82d50c92405458e840d04060d1a206c0030bee0b54811821323ba01bc20685d485270a4c35441d5963a0b5426a84bf07761c4c32482d50bee000c4729065059e169403781d48e272c741df83bb097e018c16a8023002209bc38988e5059e1694287806f042e135480a8eb2963b13545c1808f01b6135416a8f830981075616a8213042e0f740ea84e49613061c3a449c99392160c54b493b99aa24ec6674ad183320d9c26d848b01aa006422a8a5787ba01cc85d84a493eb26541b9897a8adf02e40c48e20893f183c24f856e92b704fc4ad485790ae332a3d6c3cb0f5916763678bd482af14240ae81570d063cc2119c25505ae0bbc39790470c3e27b46c98509027a08cc2ce432f8a520cba3ebc58d19f91f4e5088b3b177629c457b8b088edb271450c89df0ef23c72350c1cf1a0d18760428143019200a227bc0b309ee3b4a0a9c0a102a5153e1ff809683a33fdc0e8450d8c3643ac77a8654886b3984379842c853b43cc75d41f9848a063431f87810f161afc367829d03f10e760618e98865718fc27c42a38c3a45ba14cc9f509920e742a7901516623d8c28682a314ae06ac2c1832b05aa0b4c14c81c7237d0cae1ce854f1662132484790151ec614342c182a314ae06ac03e832b0a52185c72287d706e615c43ab875d0d9e19bc41e87d305320b5c8df439d8546002c6918b3109923ad431f839d05320b5472283e713e90e761518a5704be2cc4847807d065644fc2be89f4854710d42a784c905463ad41ce8d22886b13241519014873b) (ReplayFast.packedGroup 6 0x216217ac4410196006c158889d16c216cc238880b0a0a061c17a80b088831104242847b1c9e25ba220c01b08e20ac434e86ab033222741a28e0109d10d960c68a5c84d318447a340dd8c3e0b545cf82f9117a3dfc0a18b7d0ca902fe5c7847716ed006e05f80dd06ca037429d801b088211f4134444181ba32bc48540dd817e006c06e844115a2263a220c74112f9037605f801b08fa03745688269942e00d206ec099021102fe15c801b88e2006c242847b088214044b7401b8532132423882b104d22634308847d12e61b7c1ae869d017e032c3128c350f020984367895104f6061c1ee850500361d343f980dc84d30a6426484710562401c7bd8f8b01960d14280889d06e2372472a84e90a0a09a40c3860d118914067c6829889d33cb401a44e3a0521d1a262ccfd1fc60e9c0548df0897b13bc28091ae89731a0c04b8655045e1752118c231126d0c5630d8314852f0a5c087449d8046007443d86c28907083473a447594720d9c77d803688db1784235c0c30c49118e2918bd5032215f480e429d853a2dfa22ac475083d10e687c8438887b3e1470a44398b22124414c858d120e33f448986151202242448a825f082618d4294866d0bde0d1436b90c90abd054e09281528857136435b430b85720c2a11ac02b04690b4681a82d0835340d40d4434b89aa0d2a1f9c57f0cc90abe15791ce87e3017451943ef8c6a16821cac06107dd0ce623b883e86531be4728419b9d66046a072c59113460ce41ca80e505521c041f8819b08560a644c083290c2a185c55b432992a20fcc380916d01ca10e4194408181023cda21cc63919fa43ac2dc84390bd214a47e684b9141d10e621c89ff0b062d6221cc639082619b445883450d9a388c2af432992a20fcc4e78ab70652160c23a8dbf1b7a03dc62c442b872a0ce407282a9092211521f9c639154627bc4b78b5b0c2e458436d86cf07e63f321f8c95103360e5419c80e5055233f41f88aa313de25bc5ad8b5d0c2e458429486db0d9e3e9c1f9ce910826061c7f5898087e30e5419c80e50552066c86b86511275066e1ca833901ca0aa48ce81b70c120b6c1f9855f0ab2061c0cd86010bf214c431791711a3611c407b849101fa260482884dd0c3a452c2a3895112e63a44366872907e22b2416e8b3887e30fc483b82dd156d0fce1a282db072a0ce407282a9057a164467e8cbb20a20a644c0847109ba0fcc5648bb7172a097c31a86191c2a104c393871b0dae148486c81870e390fce1f9861704be26343fa8373008a2d74201c5290a850fce55b832911250fc64f38a95162e23bc59440e5a33a06dc64b80e51b160f8219cc3950b1a0aa419c43e197722b3219cce070672325a1cad1b90b1a269c8dc85771346183c1ca82db127a0ce47fa9116872b163c1f0825516f6142407f890f067225cc1ca83530cd6120c4c043958b1e25cc2ab839487c336ec6e786c8877f334c65243bb86aa03b444a43b38baa4184180850e87433cbc87f8fe2871318542c18b0e86ff170c0ce90151ec20f2c7f18fbf0d290dde17c826721463c245cf43758aee449444c4361817a18041b391cc86b31824704433b90a240348c9431d852e1e4217ac60f11890b4626d83b2839306441228f9b03910af62488cba857728b444f8a3e8573138c23142b587be1dd20c0c18114590a8e0158bc2852714bc474422b8b921a0c27986d0800b001400542199efe00dc44382eb0b9e196208bd1910ab5036e133840281af13b427784008133036c04c902f236610cc8d08f17022e1dac4f6861f1d56438406b411781b602648d984332342060c781836b1e2e045c2dc8dd50ba9045e08b80db2366163426c91af205e035c327864b0baa0e241548cca81af036c8d9809923423c5c26c91af09da10cc81780d70baa195420080a91f59035e04c80db236610cc8d081170b1a060c781836b0b1e1a9c27684d90c1219241d0902f0b9e172c32880d683070d0435740d78aee11c426e8609068a155c1b383590aa21c8c10c825d0e2218f406b81d50a35035e22d809f01ae15fc31187810efe1b3c38f87730e52060c21e8fdd044e0dcc2948b4a84331c8c23884dd0c0a463420880d70afe188c3c087870efe1b3c38f875b0e52060c23581d5087a089c1b989eb1696086454e4227956227e441e8a5483ab1e6420d8aad0b3d060e0c187410879060e55589f3107a294206bc0d71361045e06d91a109b246bc8d9902f0132200a06dc60901b6045c2ab84d91be21e3c324416995da2da452789f102b314a45a8412b8c22404a08bc1171d5a176428a851301b6182409589751c6904ae1039014822f036c30486bd0a221e4c2ec831d0c92081c8cb41118f261af206dc0db0b1a125c7c340ef80560b6206dc16102b2057c04c80db01de17442c78ee70222418401b8e070552215c4d8411182be056406d80ef0baa05841d88fac81df40bc34140db82c21e9404cc4390132036c56b85d481b7182426c86490a5e3d7404c84d90c120c7429791991c6902667f1852f0c121364324809904163a0c054855d06d601ca04cc52f2332136421c87e3013246bc04b409989b246cc3538df11eaa3f8c11f86090c92026412b8259033a170c67e90d70aee3f842e184710b2e0b645a682bf055223b464b8cc11996089c2b580db1362259c095879c81b71acc1f8856b0b79)) (q (ReplayFast.packedGroup 6 0x136c36782770196115c1cc805500b230621ccc05b00b20f3465542d18c06097413b80cb16c61eac31e4221800a0c143c586fd0d9e03bc02981d90732088407782d500a6023c16881d9030e09d412e8f670eaa066a168cae1030e09ec06582d0860b1b8c0778053060a10447e7886b011e121452d88b6890b0344208800b01860c143c586fd115e1ccc36780d100ae016c242818704ea13e42f6863f09591046182873300ae016c79084110fbd121607780d1000a12145de800a882303bc029808f08f907ce35f800500aa016441c81f3048a204a182c7b90d7e001402a8059060a461440943058e66015c02d82359e42044636780ef046a206c242883d169a1f02077c0d1000a0c1401b80ef0f021e2c37187610dfa1fc424482db05f2044420885b91ca512263f880ef0f021d840688005060a00dc83085b90fee104602d805909110016266841101a213a4005885b0c26001452244cd88220344274800b10b6184c00288b50c49104600280d1004a026420880d100ae206c40f8f25102d104627484cf000a133404c841101a2241c402881f0c263dc2266c0d10016133c002803510b6184c266858b1045133e00287cb01a2014c02b80590056133c274800b10b6208c43b861309fa13340c685772372210a274c0d1018600143e58d93003641343f844cfa286163c6e391b90a5e16fa266c62501a1104600280d1004b1a8c3f840058f961e0401284110ec21b8c2668f79000a034400586e30ec23de46c98110800b034400287f6899b00ac249441188221e02255d0d910b510463b087330dc6034420884931ef204446c9800a89273f3c43b44858e661b8c02b805b09263f3c24244938dc63f3c435441181a2015c02d82d308223de400288df1e421e6c45f441185a6015c02d88d91e421e6c45b4025892613343c080250d9e1f0486480d10c12413c3c3875b0f021d8402d805915c22a0c6db87f107a23cc42ae85b90a42168c20842c786820a8a012c0d10c420264169805b00b20bac58590e900361e6c46a849b004a3d0c5e28d94804b0b4c304904f01322c2c874802b00b60154163912d004a1ad415184aa899b00ac53a44ab87a234721e1c8350e661b3c35f805700b6015402c818703ee09d431f85b50bda21f42569189078621c2249c47d0f01122629485a2890b3c84438447d8dc61402208cd0310590686168886a82233f3c43e40ef81a20ac400d862881a310443fe805500b21ee407781110f8206843d8818d160a179c81882a50532034424941a183421f2c20887b9048a1ec2088c1a10f9610443dc87b104be015402c8245031a2c12077c0ef09ae10443dc87fd00a6015402c809902221fb43e787f10b6e3cac0c9857b0a463b6c36040ef88fa1f7c0d0841101de212a23ec7e50ffa016c30d848d0fe21f3c3ed847989be373420c861506e611e43c6441180b611f420884850fbe1f943ed8dcd0e721bac7e790a90f891216208829908fa015c02d87df0fca1f5431b8f210e6a1ce439b8e290dd61dec7e787c501ba133a208c47d095610443ef84cd0fa910463fe84ab0992122428b84dd08fa181c2088f4d0f8910463fe805700b63f3c24286e901961cdc86f8411095e1f7a255c7fd08fa015c02d84e909ae122428b84dd0a221ce425587de8a2313a43fe860709ae3d3437585019f9e1f12274c47d0fbe1ff402b805b20621f543e087b11e421cd47148bd501321fb224ccb9f096a3dfa23ec7fd08fa1f14303805088fb18e415c87e51f9e1b943758e2908fa1f5414c86410932133e3e090d90fb6061c390841308e6452470a85210a7e0d142ae87ec89333f3c37287210ffa015c02c82a509fa1f6c2398e150a8a124e7c987ec88fb12140658fcf0dca38a416887ed0dba1ec2183cd9d1a960c1c6cc444f80ae016463041118926164c088851e854f063440941a18342113c3fe41a1834211f415387fc890b3da47e742a78fbe014c1538d7d0932124424287390dd63f3c3d384850e6a1cb4435886f10ca137c4e187f0890b015c02d8f211b9a22aa23ec1a100ae016c47888d71afa231c20c847d09220a6425690d50e7225443758fce88fb231c20c805300ae016c26484ad0e721bac7e7880712a106863fe81a10c3611f43e282a70f8d11f67e782610dca38a47db87b08343186c02987b9054e0b5c0d0413f9b2604fa1cec39d001511de26a8e08837b2bbc08a81bd0cd624945a3426d8a4e09b41664365836a3f54299428f941627f414789de82d305a44d8435f84b23f8a0bbc13d0a9d05d60bb8175134a384a190c6070c360cf2170c63705c10bd6267876e82c306441b240bf8722398c1c940b98a7a1efa00dc471027e006c1d480b908fa058434880be82c3141420240b988e2006c1af800b017214144c740b9875202e416b813f017f02640cf40b980361e8409f401b87520bd42b7813f017211dc17d861100360ac4619813f0c4202fa05cc13f0c420ea405c80bf8312150205cc2f50752121409f83a902c202fc17a801b08e20ac405c800b05420bbc5e68ea0817302e446683211fd22ae2242c5b30add0ea601b835f967e04fa190c2a1064102fe09f86370c6a0ae405f42fb8572446a17ac099027f0bd409f8e210c422d0c238835f1b8e163c1d4853111f904fe17a813f0b660bea220c4db003206641b380d51f16295a17ac2f508e2) (ReplayFast.packedGroup 6 0x17242e5826d0b8a0882136c68f05e6142210bc61b0fc2085c13685c31e5e0524875426d83ee266c4ce826d0b6630f416a894f07ce2432139c5890af62822136c0251336265c4ce897f0af60bd20a0c1410286414210bc025070a186c29d8217010644540cb826d1df207f475a879b0992262c4bf8455133509b629d8025070a085c2e485d10106065c76a83fb222a09b413982798c8e0f62139c375004a3ad43cd84c9131625fc2e3899c84db181c342816b045318b416f421783ee085c11081f70c36456c4f683148443143c2408096842f143c41384691fc60ccc3cd8217021e43c470241f78c3646ac21983b106160154817868f2362025a0f2c61b0d1e13bc28e862d1049056e339912703c9036e64b862d1b19014e2c18ba0804b036c136803500a645345d681f7045200945a68220804b45340ad8299174e26c45838b790a462e44537861508e60092114c15b229a26c46c98b0b158a1b14537827282b73fc48a6815b141626c41108243169a29a41898b0683ef09b401a8ff1229a2eb40fb8fc7090e3f8c0558889044107de8a68a0b032207dc59a82210c3e2d345838e910d9e1bdc1d0422182fe08820fbd14d141606444d8830d1b262c2c534830f03ed014e06d826d006a08a42bb859317622eb44d88a0b0b66014c3a986d704fe09e46d683ae84f32ec4247860b141606447488b0711c2135c7a68a6904f20ada13fca0b03222ec42d989b100a61d4c36b8e91160e440415f8a6f078e09fc56242bf941616cc14c8fb484f317ec30f845108a62b141a280cb04be09e2114c0db04da00d48838bad13ae08a2153ccc3110d08a65d891010452174453785b913622e4430a85b311c2282c0c8857d078e1d247cb8ac50396098458387af117908a64d88bb10b66440414c87770e9e08a2139c3c7141508a60298a0a839b16d413081cc844326c450582a9038a2b120f9c5cb03e507e68ce90970fde07ce12785d281b7036c4b841df963e08ca06dc1df046a07cc12889990016187c17789ed1b2607e416b82550466229406d41f9873a2f1c4df83af14cd07ce04c84048103170c04041df83f209b4128822116022c0c30781df03e508861308999121a0644191899a83f309b40fc8229044200da0fcc26d04a208a40fc8c7704e509fe17c90610b9227b47fe827b89b21c1a139c32b1d32431c53341f994ca2ccc5d48bab2276281c30785b50d4607e474e42298c422d340bf800b055208a2136c971046b25e446a422995862ea40e28a0684430b5430f82f9117a3f8406d41f7a1b209fa0f9c6250f021b3c748894e83bf06444ed41a78b520f5a0d0c11b16d604420c2d0d90da61b5c3a786411f3a18d45df411d89e213cc20041118be238ea083c9b114c60f8426f80ef957e071450240d19b66159c6d340c1817645ac0cb40bb84b22e5a02dc15d09710166115865480af047408d801104d90156037905480a715f485e40258c720984458871b1bce1b342a28e90802f005c6d2400581a200143c0802508d6183c3f84025804a201406880050f02184c312857719fa03ba012c0d1000a1e04012400d81322542002c005030e003423e80b501dd00160028055001a1b3c07780d100a6296c00584aa80ab003426580ee800b001406880550dc61b3c7e7805880ab0154235400d8e66015c02d800d018202ec11a81f28183003406082a7107103063dc805b00ae1ccc790800d022102ee00286cf01a2436413a846d1065016686c884880ab1b3c6e9400d88fa001406887b9073a1fb43f8860f08d618942bb8474800b0c1437186bf01de015402c8fcf000a003441a8f2b092614bc1e18f6a801b001418286e301de02ec0c3800d09260d9c34a400d860a001405d86e31f9e003205dc6e31f9e034421787330d9e1d2c077805700b609ec13a90d9019617ac2f685e11092068406184930a96378c1a2863f15ce12b4438400d83222022002c221060a00340028367033d001618286cf000a00340c3827b019609d42f682210d7e015402c8151017620ec8c1881a81771ccc35f805700b6015402c84ad0c7e07dc3dc400d860a03bc110800d06d21a5435f805500b21fb479587b8801b0c14077800d07820d5c252400d80a60c1406884db0dc63f3c399874b01de165c02b805b00aa03042f585ed04be02ec0ee83c5020e3bc400682d1068a030c0ef8185182209cc2a58d0d19fe23642d482c5095e344c1148d0a830b136c02980ef01760774006805700b60afc1e68d2104e634f2083c0bb00a603bc0ee87b68177097c2f580ef00a6069c1cc83070dde02ec08380291ed60614168439981de014c02b805b00b234fc2d880bb020d0c1e0778053079a1a541688185005202ec22742d1860e03420d3c25f0bd6136c06880531de2069c16883cd001a0614183c00b10b50b4602d80591aba09cc69241a780aa016468482731821061606880c301de014c01181850a6e062c0d387f10b72127a060c30501de014c06085ff078a077419680ee81830c14367827701963bc402982d109b608840778edf08ae0e640ee80c1079a0c1c15f8410860f001402b805b1a82417c1628c29060d030602b80550182341415fc2bf0f35030602980ef03ba1b3c13b80cb1dbe0b44060841181ee20ba060c05301de077401486cf05a20afc16280c10822187c5a7441181a2002c3f64399860a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c0688037013238e45658529159a02647b78aa321ae16e41c4416981b6002400f80d1006e05341a2809900ca0a640b981251975043606d804505b6002400f80d1006e02640a68345020e019414c89b119763dbc23881690db61bdc21c810d152e2dfc514410d853218640c1810d0505060e1848b7f10aa10f452a41698d9e1c7c70a822681d3097c14840db81a2007c0838009006e036c7b780e912dd03be12285b50491036e15480ee808b0324015809900ca007c08380d1001200dc07e814d068a234414c804502e632ec71b85b901b604945008a03137a27644f289c7065d036e04c84391399011601b80fd053205a430d8cbb06423dbc8288e37034a13742dc81ad01b601141a881c303d2060c53f8a1b22fe2a020f4cabd154e18ac559418384c22bdc0c141c3951228a457b8ad4808b0a640228a49043a096c0f481c284b70b7449d421d94962d9457b8ae8808b097c10e88ef008a096c0e1840315c5096e16e8c98843b25bc2c18053144a361a06dc0db043a2244649421d84be290c10e8adb14760564597421d91de2c6c2018b1281b72a3c4e48a9715260dcc06d41ad9c6e16e414c81ad021a2a5c50e8a7b02b22a62086c1ab04be2c645968a3d164604347db41ada0a2137414c81ad0386087453f8a8914fa18ac540421d8c6a06ac0f4c73f1469070e5758a8b15fa23bc58641ada0a2137414c81ad038609140c691810d9a1ca46968aa715aa2af44e18ab28387293452f8a7711de28aa0d6c2610c722bdc0c181ab05ba24ec5254183944228a42018a2282d300dc15489b1197a325c3b182bb03562a6c57b8a8c81fb11c465d82a911e605a464b40c981a2041c032809901fa156c2fc91250caa195c2e58e0b09ea096c0a181c3019211c431788f281fb002400f80d1006e05344688065013218243798e610aaa1bec01e831707050326004801f01a200dc0a68345020e026403282990ab607a42fc91250caa195c2e58e0b09ea096c0a381c302e6362c31780fd0192178a068c50b09c603420b9c9b1140a27544fe8a1904be18d4201416993620f840d5815391ea2afa068c06502a6007c00480990a9a25bc4838b430936339467b8045056226c45278aa90ace15842b1818d01a1054e28583850a9a019404c838509360e420a6c55f200a156437986ed00764494730830e826b449404b86830ba608bc32a4125813210e2074c93912be242c491805313210016092821d02a61a9400240d98356034630a825f21b21b4c366875b0db204d200fd0f901b2019430f8609052605a400f85530c0a3984379842d13da3f5407481730305007e04c89ed00ca138c5a18293003e182406880090c3e05cc0d28169058e0a4c04c89ed00ca138c5a1801f035a232c0a6836502d619ac483414d82e618240a682d90cfd0536163809913da01942718b430526007c30f8169001205cc0d281ad0baa15dc30489cb1a1e05341788723102219ac16d892f137a09a44dc42f18c12060a0d6c2f1010627b404c861f001218242e784011d56194c27a8bdb068e381419f81ac803f007c80281b501d2465c1ca429389c6187c04c81690526155c3048603178200ec73082c700ca2d0c0b989ed0d520c141788083061f00247024293813201942718b4302e6180c30086090c3e27b43548293060b40141ca87bb232d0bc64f68097032e1cbc8c742c78c3e01944f68609010a0c0422284f3027a051c391829f0d360b1c01f8d9e858f1804149c7110ab9076e1808fde82d3138c0b985d10b7202640328b4300120e5c0b482b119ed060e16c8e3a82e7026430f80091ffa3dfc17c82f720c21a0c0158e0a820f05cc2eb40d981320194271849a81a327b430f8863208e3b3c150872322ea1aea032c01700120d9c3cd84a5058e0b6201ec61b1362187c1548dbb007a325c325810701a1005e1b38609002e401c2698f8b084605448278b4506822dcc1a980fd02f20f7473a804d0c9a02ea01fc03f1781005e00480170b9244bc70e40178baa005c32c83110f35005e00481830949002604c852f033a002400b8b0b00ca15747578fbd0eb244b2032c3670011005e004836700120674297855d1d5e1d6406c84db03b6019412d8fe28013005c2e1819d0a5e02640048b0b052615747de835b22590a4e04c85c321ae005c8658009161602042c78b430c123f8c1e58319198d005e2e190d7013225e424d4009813212ec2e190d7055206746e78c972196002414989b1007a163c5a180168527170c86b819d0a5e02641498b432122163c6d44293813212ec310813f8552331a04ac091012a0bc42e5902a81b302640ce837f1f7a44b416c40b18162030c314830f1b26006a058c0b1018604fc31440b188d6183c30880c30c5202c445986688163030c314846b0c1e02c4235860d018618a41d48f2f05b6183c3088293140220a406c8fe303220c14194430f8c3e46ac23883a90b863fc479785d50a7a1a9a183c9df13ba0e744db43059c521e0c236827485eb2e942ed85e71d1101e63048b24800b001403c42f3800a1b1a168c0990b290b166cd81b483d3465c0f442bf89da1faa15bc09905aa405424c80dc81df03bc4d8427f831a3c72139c89b02a109b62db8f0c842f14ec10b819f18ee0094139826d190e32443168aee84db00941c2852a844335f45368326842f085c12a8ea90baa) (ReplayFast.packedGroup 6 0x1e04367806112ae16d448d406184c201847db85b512290186496892312422dc4495402d8c7218d44ab40218382002200ec1c10089005e2698359002d003606d800d0a5e00bc2fc8631006200748ce85d70c5e00b407f81bf0249007600685550a5e182430085f9003a435c898802f0bb208241eb401d8c1238ec006802f0bf214bc2ff81570c8e0b5403a8b8309860c7408990f90d250036017855b1c7a00740108157005e156c2ac8345030e00b404c90f90b223ad41e585d91f7e3b9401890511ad632ec238812500c230b42c1800c80c3026414c896f129225b413081a680bb18545b3402d8042026487c80e4804318247a680210a5e0142010c02f0ab21eb4028401d805e2782007c03100a200bc8ce81570132003c00e8021011235941628383205201ac04d87b300c6017400e800f00c2017c81a821d066e00b2035c02f0132157c0c3806b0726026e81a849a80d71ecc433896f114e225c23d812a805b363c6de8d1f1b2e350c6e28d531b8634a404d802d043e05b409680b307d100f6017919d036e077a018c031005e02640fd8075094100c60178051233a175c0fc8075202a01ac0ab8085012613cc09e8143028e05240ed9099006e02f408180310aaa0f5a018c02f233a175c0ab80990c12079c2ac879f007a101c30280af22e60db411a8117006232ea081c02f0412176205ed19d0abe0f448cd4075805e45642ad85f90132191c2ff91250bb2095c105807509e60cca03ad1251a6204d2035c02f0c02156c71e813300d600bc8928147112901ae01786010ab204cc3c985d10ca240541e58051045a02f41b0802f0c021564892879f233a07cc0da9015013218240f381010206112c24d82a504e202bc062867f0063049403a8031077e01ac60986a11a2d01ae1c6806b0cea19c473c86991da234ac7798d3880eb24ec49a897703563262018c0751826313c6288c5318420e3c016803080eb01d46398c93050230ac7898c1880eb01d462f82ad016e25244aa88ef126101d614081cf18b6305403a8c22817b00bc8ce81f3036a44940ab83bb1ede0d5444a82a9017a04f40804133805e449404c8609010a38ec27a41178552126c5a181331361014616a802f00a2045c30085f91abe44940b3865705fa22520b3c2d50132059a08bc05102ae0adc01b802f0132045c17e81e903f7449427a41e9805e02640ab82b7006e014408b912505fa17641ba82570a1e059461687e6822f00bc2ac855b02ae026408b86590cae17243cf803c822f0b54888802f022e156c04c8e0b03860a5c31941c382860f52028c60900a1069e7c08e14824b0494485402f83d2070c0178557041a07ec10181a70ba908360e1802f0aa618242d68ee50b9e19241e7821283d300bc2ab8647041a0f720e1c1c3005e155c2a9860903d2089c30f89ed06ca091426a8b6f226e3ae4702424581621e043678187048a097413a42458c3e18140ed83f1056a0f5a0edc61f03b5089e15b81c283d3070c15b858d12b2163404c89a704c207a210ec4710d622d0a0f4c58d1362163c304839f12f626cc2948e3b133e1cc44ca41c383d2070c0ab800d005d070e01781e90386061c2bb860f0c4a1e047a986cf03d73a4449841c3805e055c6dd858d0552070a0f4c73d005e36ec2c681df82ae0aa401b81c39362245c0e2894482cf239427a402f805e0adc0b3413f8386245a076c2571cb100be2c680ed0a0a163c04c802f027d059e2c680ed0a0a163c04c813f9686055c09f40ed8b1e163404c80ec805f163c2c68099005e03b61a9849a805f077c3238ec50a0a187c2c78099119627b40ab8609005e1c8c0f4890702d61c442a886fb00f23d74076911902b6230405c875e805f3b142c680990b1e14145a1861f1196182429d913703d60ecc48385cf02d62bbc65c87110aa20dac3e68167005e307c0378197060207de279844483d7187c89b8ec50766173c3358cc71fc20a2c108844500de13cc0cb41e98c8e163404c858f0a0a2d0c4f6861f0c121c8c33585cf03fa082c329819d03d5077e2c680990b1e14145a182990c3e232c4f681570aee18248018e3b06fe21e40ad820f042a08fc2e7868500e241842ae816b0dda0b6c2ff896f0e16032c4bd879d067225720e1c9b1035625120e0c2d70941055e304847710c2055a0d6c99f08f226520abc0990c120c3404a82551d5217542e481570d160bac326815b1f4900364a089671322061c86c86cd0dc200346968dd10396067401b89b10b1a4572006c18721b21b5439286cd0c32097c00689b1035a292404c858d057a3dbc14c8af515d2385c209834505d2199a0d6c187001a1f5c4d8400da1b21b5c3c58f070019060e15c81f682e7077c00f416981860bd20a6c6371ded04360c9826c820f16cc7f940ef8a46160c30b859d0db61d5c71c888b1a05036e2c680458012007c0688037020e019404c80fd021a036c02282db00120264068814d068a2344083801f00ca0a640b481730d9e1c7c70a8183152228840778ab2830706ac64b82a906423dbc477883d148105ce0b480db021a185402282db0012007c0688037029a0d14468810700ca1b6c37b87090e5605cc71c81831b1632ec1908f6f01fe06b45478a9113920dcc4e1839b09fe353a0d6c30916fe08fc0e08a1e830728b45bf8a9a82e71d5c36d80db021a185402282db0012)) (q (ReplayFast.packedGroup 6 0xae402a8096807b00cc02c85c30762194a019c61b0066008c2fc85c30b5617441de919905a23fc413d40338c36187c02c80230be200cc1cf8ddc8067186c30f802300660ae402c8a6f007a26c403b91010c1a140c0308035135a0d342bd8dfb04be250c55f86611589018601182b9092a0b0a02cc017006d00f604c80228067008c04c80230572186c30f8033136229bc55a8b8500b227f2019c61f0016260a011c61f0c1a008c01e8017006e002c040898112ba189c3c0877f0f121b3c39986d90e8601ac5578b8116da1fe486c803300c22dd426f868709520b8420c831b09ee15a443940818c3e00f40058017006e008c14c860d0bf2020431b841500d6189c3c0877f0f161c7c39986d90dfa10fc2e185ab076a12b4253812d09ba1ae416d808717662b1c4718b93166e3db471c8d47222e421c2738309035e02840f882f2810f373455c8b2b02aa097c05b8fee80d700f430f801700d600da040c61f002e00dc040806b801201ac03a40818c3e005c01b80611331015e2fc85fd00ad01de2918529177d01862fc85fb0cfa192c7af40579e66193479c403d80ae018401e80738b8600243ff8074807b186c4d8861f156a27f40d5860d007a2e2c52c80450a5220f42bb858f0da622a41b1406180ae186c4d880230c3e18342fd806100ea00f434080450aee163c039825f00ee284450289c51432241c4ef84130a520fbc3988785076a282c26e88dc80ef01dc57f8a6117461df40fa827f02b2090412385bb0f4501de12f8681082601dc51b8b110f2e20f203bc413035601dc5278a7906e614a47d387570ae101de20991810d9a22c429489b280e7275455f8073151901d6004802f010101ce56c803d0a5228b402e86cd2301018630f861b128a018402b406b8c3e186c1bc803c80c3186c4d88023046a00ac53789a7132a097c4cf897b0c6e137c3c281ad0a520ed486589b280af186c4d6805700c2186c48b40618c3626c402c8a6f0bca15f40c885230bf201842098ed701b22e2c2dc867c80c3186c4d8857d0bf23b5c0708ba280b30f1c31d846280af186c30f89448047186c5a1861f0046006c00589791c41008e30d88f30c3e015c0a989b10bf217ec02c895b065a05fc0e581c50552008c585814b0566064431c84fd078e042c34f8a6e80b3186c5a1861f0b2e01642c7803d0089016631a861b11e626c414c814b032215f486240578c362d0c02b8bb50b1e187c669804502ae03f202bc9810c362e64209861f159a26c429d805900ae117c23083c7035606447038bf31802300c0878ee880b314ec30d861f159a26c45a183850d1a0a643068057078e1df40c8857d0c6e18ec31c8a71030a0094047895080af186c508403f948e06ea016c2290715008e0ab8008802f00b40ab8016803b0fe400e4017805a007c016801700b2008c1a980610562075400d809f00d5008e02c802d0046182402b8199007e111c220405780c200b40118609002e01cc02b855301a101ce0b9802c80c3016401680230c12005c16982eb210243a4157865480b3002401640578de6278c21a9032804700b404c8022809b024c03b4023805a002400b80950bfa00b402682d305d643a481d80c903c2008c0d08cc311ca0862026c2b1005a019414c861f002e027c03087b48083195c1ff8654805b00b46c9804c805b010402c87bb002e002c02b874d009a00b41c2802515e209442e1835f012a078c21883b50042021c2fd86b909ba42942b786230f021ccc3de4059861a0136016804d091e00b43cd835d08b1013602b8041002e00b41c280250c6e0a6402680b104661e045298744809b01040058af10f7601640268c5505ae3cc407685c90d061a2c57d40598082002c5788187009b0ac400d86230f021b3c0264057831200b2020c04105d60b4c016801700b243a403980570236008c0f08189225901ce00b804100b2006c87482b1005a0e140128637026e050c82391b300161d34529852c80b3058c585404185d6005c12a8f3103a614242ee82a70b9237cc1008eb3036500b60168289237100b602085dd00820a243dd802d01ae1762016c02d0f76010414480590cb6174c7dd865880b346cc020c02d0016202c578803500b2189c3c086cf0f0642e4275801700162b0c0a68a2716160104026405980162bc42c28a6b158e188c3c086cf141900b601684d10512005c02c8013004e1cbc01a8d9304b20f24039857507ae02fc225836e80b33b3c016872f080245e4176402d805a005c04286ba805b0a24016806315f100b682380d70512176200ecb870791005e3108017003a00b4803811d08c900b600e84d5002e00ac27884f300fa0164420801b005a0ae414c886300162bc4552405985ae408c71f80210d06172c7d28e6f01d900860108654809b3a446a38a8680430134345401d803a474400e85fb1ebd0076015801d09aa38245c185f50be20d2c26186570d1640dc7d2401d89aa007401085b90cb2194c02685fb0696021a00ec02b208e002c00b857905620ae42618a5300390086823802b0016005c15c810b09aa294c158801b15e2188c3c087610dc615e400e84c1127e26ac4a983b504ca44e42cd401d88460a64210401780420074304801705a60bac841904f0222195c25a805902ba094a00bc01b0aee0ae400b8299005a070400f806b8a5a018600d857f0c46) (ReplayFast.packedGroup 6 0x1bea056c001055d02ae00087c2814b0004442409b80020fd204ac001109d023e0008eea811b000418c40898002397a043c0011bb90206000833480cf00040bc40538002181200cc48f0032014c26d835d091e11442ff8e4f01aa034c7e985c30315018e000864880bf000443a405b86ba123c26d880c80a70a8c87240378026005429c4025806e0264031806701022eb45039031092e017c12f8ba90356185c012861b11f646ac1c2858300a60e04532805b06160dcc89d8bab1b1214a42b887570eba1dcc33782868103085c4cf8067807a019c005803709161072033c037013200dc03388db101d01d60008f4c806f00dc0068999042e00da031c06312c100de4cf8075010201cc03a8063006e021c4a78051003d021e03a8081929e018c00140758102061c4cf8e910dae1e2c1558063016200dc03a80668103098403180891d221b5c3c5899f016200dc03387951506021c0404089933e138401e8087950614145e58ef080d7000487b406780162662031c017133e003410b899880bf0034561405b801a2e32001c03d0006187c5a682f9088a0bdc7fe90610b9200ac40784f48007000c005893e800709f401b8cfd007a09f401b8621116a0dc406585950002136c3248cfd0cba20747f185ff232a1702000c0010006175432880630c8617d402f805b098e000400185d507fe019c03585f70c8a0c9476384f503b6103a031c64300b6000400185d507fe04f42e5846907b1016e00080030baa0ffc03180870b961944279809700b601ac047815d081d016e00180670baa0004328806307fe021c27985cb012e01ac02d85f10bee19140568325079a0eac8c6840e810f0ed400080030baa0ffc2dc85d90aee017c03586090bee1914303860b007a3f8c32883c90596043c824808d041e285450c8779000d017e00080030be2017c0a1808707ee12fc7f190b30971021e42680870112190c04d806b011a0d1404381cb0006182c2bb85d50b72029401e8094814b000c7f1409b9d620f6204ac6090c0e28648078a14810f17cc00085b1010e19440a180950c8a17dc16480030c8a083c035808d02161824303860b007a1db204ac6450bee0b2432186090bea3acc378811e810f000c2ea406b800619142ea823b1fc2083c5e886090c0e182c035405b8006182432286070c16175402d823b1fc22f44107806a80b7019c04483a517ce2f9400186430c8a181c305805b179e147c2838087064a03e4626408780061754328800080b7000c2ea808700020fec321813d00b608f423483dc80b7023c000813d07f617c4207831f00b5022600185d8810f019c00183a30bb1019e3048607081216545f5400180ce00045e480e717cd019e00185d50b7217642bb860900ce061c0cf8eb3012a022404385c30c0e18245ce86430bee17d45d191c3000e1d2457f83b5039605ec07d870e8113181c3058088812b000c2ea860900ce043c06f8be908ce2f7a033c0030baa182432286070c16019c04a808d1fc205bc107806b17fa119c5fc4095800617542dc85d90aee190c30486070b2a0e1404a8087136218542918fe314320a143ab88190ada14d42338c0f180e2ff410d81930499025630486070c1600f450a40678c0e182c0338089807a2812033c0030c8a02347f0820f17a218240b040018006175432186070c1611c428b809b16860e144798089012a2fdc5fe8bf5011a04c422f8e071fc20a2c0b7806717f60f94052800117f10256238809b0c16190c28b8607000617645a188f30c1202542bb85d5021e037c1d58c0d068a26440eb829a8137000c055809b014a2f5a055c64308e2145c00185d50c122fc460780ab17de075c22e8c0b07fa0e0c09c810f17f502ae0788c0881372fa404d87170d4a2f245ec80f3179e049c1bd409b89f60f94205408d813602345e8409b97ae000e0018609033e103204ace210295023e2f885f71d79022630486070c1623cc09481911c422e72043c60b007901ae01e877880b302ac0b2403580b2003401a4059810e00d400f897b00d60162043c035005e06a401e897a80d701cc01a405d930e00f44d9853b053200cc72189af0a32264c20f8034807b00f402e808700b20a64044863517a601aa044c03d00ba14ec043805901621e04367829900661d142d98a53122a064436e827512ae097417c802b05aa2a7a02ec08700ba003e02c8621003e00bc018800f224a1114180889480bb021c02c80b10efe1e0401e8299130626ac4d486350a52183c3a28b27011200ac4a9805d131d02264cc8415116203744a9408780e6005c043862101120aa449f89a912ca244445d81ab0b02071c0e28953125208e40db817d1e650226058878b0dfa01cc00b808700660e844b24087801602c43c086cf073a021c489892b0dba132c4aa40878066183c00580b10f161bf400b8f2f169a3f8c16d823f061224142c389468103188413a8f530dae2d5c617406b8c7605a2030c5cd086100f615c8017006600f403080c301621e043c586fd013201ac4ae83a1010228bc17d874480d70264030803d057202c43c080c3006601ac529808116921d12040c7991d320422035c0b10f161bf43c0801707422d34356843712ca40b448e40618066188402c902f007a10ac02ac4d90b8617442ea84bd097202e435384c505a100f6817803d13da00cc8d58243102a))) (q (q (ReplayFast.packedGroup 6 0x48408b901d0015003e0918529000e0a64019800f01b20734064400f8066040c0918529031a16d400780f102b2306c2dc88f6801f048c30b883d08c61b4c36681310eb61b640228e390aee0b6c8128d028017002c74880d880173b5c74880f0800f002c07080990262001c00781230afa0322007c00b01c2001c0668087205e136404c813100aa012c29282b9001e17642e885b90b92048c14283330c2a1d5c054856d0d060dcc27784bd006a197c019400f8572009400580e1000e033402a806b08e2012c04c8131001e01a41a28c370ea21c943d4848b01f901a6034902f09b202646f880a919f646ac25e84b880d30ae402a849500d5003e15c805500d6002c07080990262012c292843b0baa1d5c2dc81230c2a15b41b98035074e3c0c09088b8800f001c07080990262064c043902f09b2015402582b9001e00cc8d584bd066612e405485d9016215dc8a0400f85720154245806a800f038404c81310326021c81782b900aa01ac005804b0c3e27b440a91ab012e0ccc03680a90bb217542bb85b9227a001c12e83b51e06003c034808e815b02b432a400b81c210cc1d8800b111e027e019865680ab027c2e1809900b6174467d8ff101c2015204fcff101c200cc02ad1ab00a901ae35e83b10585010e854809f00d600a616a8051204600ac759810f02ea0a8c0148071008501ae04f804b00a204c42d982d5007600ac012863700d6031c107823f05320b6c6f480e2813f02d416a809f018e01ac38282d512f200ac3aa819b059d027e063809f02620674028409f806a00ac012806b0186012c091857b0a46039c04f80b5030e152c3a8872508fe04ca073c34d013d030e03585970185031e0ec806b00960144098802b0226072c063857711921742063c1d900a20be409240c380560094089804b0c6a014485481310b661dc43908133026211fc04f409d9bd2030a005c13b0016027401d806b00b102760058257027600ec7d7861f013a026412191ab0262012c28783b901de029e8e180fe813b00ec09d80590015022e37186cf1d22110c77040478532011a005c5d9005e04c401d813b011602742ec857700163f8c17f85d50096059446085b90ca2029c063821115ba072c11283dc818f061c7378007042621141da80c70665005600980150ff63dd204ec3030b961752045c00b027600ec16a9021104e059446080a701ce084c8e381870396012c02881310a4a16cc31a808b21862d7c2bb8e96811742a414c400b807604ec04585d51fc6193404e800a8117027403a403b807609540ab900a807700ec186804a808f3c3448f857d01b100ee0ab813105ae09542ec85d50aee16e401d8fa5026e03b201dcb8904aa175402d8ea90d16142401d823702ee00cc368403b82ae04c416b82550bb215dc754868b16f6022c36986c90426061c01d810f0a4e0a84023413783962c22001c0031e2904ce00189a68263000c4d64077800601da096c003027d04ae001828e8253000c0c0412780061f4a092c003031d048e00189b08243000c3bc411f800629ba08ec0030d01045e00185028227000c6d641118006234a085c003111904260018abe820f000c48b4103800624ba07fc003106103f60018a5881f7000c53840f98006211a079c003159903c60018a8c81df000c44040e3800625aa06cc00313bd03360018a608193000c4e240c3800627a2058c0031289027e00189888097000c4d9403d8c3e0be422282f704ce0b54832805100ea239c24c80c90235005e001801f0a05000e0018621007a01cc00b4047a1b207aa007caf9074e3c0a005d1ab0572018c817833305b201bc25c4003801e000c005401b93f607dc04b4003800600f4310898f00b600d44d485951eb20332005c9ab000700f400590a90005002e07180d9006a002c058877f0e521e043b086cf0e96030c00181e7013e1354077863f069213e40ca80f1186e0d1407980f902a209cc6c0801b01960ed413b85e104c6088c023804b08de21b207cc0f301e2002c05887810e96036401a90ef129503ce078800b01621e04061874b186e0d1404f86cf1d26032c0a8803c81df03bc078c0e3001602c43c086cf12ae2f4c74840ef801602c46318780813f038c06c8035001602c43c086cf0efe009404f80f11d2203cc07c80ef0a7e415a07cc0f3001602c43c080f101c6041c4c940f3801602c43c086cf01e23a440c8802501c61dfc31f80f301de106c434899081e7149448a40f181e2064448140f18016030c058878101c61d2c656895681c7036429d83b6802f170c02d80e28007005c00140ef8c222d52001c03d10a614ec00140e7827614f441040e58892198a070c4970d4e03c471986bd030603947268ded03ca00d465d86890b9e03bc073861b02be06f461280e10fa2200434140f19976164c0c180e701ca39340778e3721d613bc276803511f61a9c0af8efd0b4a30940de87d111fd03be0728cbb070e0cc477490ea81cb32ec2c9852b01c9039e0c1800d033d03960b583ab0069038627782be8023004c0088015006e09c4216805281bf230c63440db82460484621401d8c362644077801c81b3016c01e401d9c8600d2000c001003900fe000803e81af000471d40d58002056a069c00106ed0346000833c8193000413540bf80021aa205ec0010e4502de00081d0816700043ec40af8002) (ReplayFast.packedGroup 6 0x4c01781310aee000a00ac02d007a3a3c0098593005e0fb40229137003a006c5b783b300de00547028105011d01160098e8f0b2600bc1f68eb5054a27b405e80eb008a01bc1058196808b0f6488a8332805b00f41528ded1d1e004c2c988cb006a27b4017864701ae0354016803b8c8e0f4476e82148063004c0178007009626ac747805c802f001c27a40138bb233f400b80250026000411f803b001a007c0188157224a048c0258257088a14a416d89fb021603bc08883090832185445886f4807733f400980010c3e001c00b90ed0262012c0898db50007000c86340178026000430f9137002e134c803801b00fe1764200825700bd006e30f913713da006a007c04b026203e400780ee804f1ecc077804b014e04c200bc0130002187c67e89ed0bb2427402284f3026a02a400b80bf07be12c41ec4017802600040138cfd000e007c01d8123023a005c0988121008d00ee00980010c3e33f42ec823f004e007c152803a808b004c000861f226e176484e80b9004e007c67e8007208e1114028828b008901460cf8631024e048405140458bb2004c000861f226e4274013801f017233f411f8007053200ec15280130002007c0cf844505b6001c823811d002e049c0df809c8077067c3188cc9060e012c0908c1b0191009e2ec80130002427400ec2570c3e44dc4fd81f70a1d004e0098075001217442ec85c90a1e0bf400e84d309e6027a00ec01305aa1e6c00980090ba217242ec850f007611c40128637000e037417e82570b7233f402882d500660184013825d09ba070c16681cb00b63dbc01a845b003a011402e89aa808b31b448989a90b12470200ec98f1216007449c40138026001c0118aa1000e004c0118065224a0e041d6802b0026186c00383450246008c0328131006a15ec67e804b0c6a045c0898e56807717240354013800e33f4036915b0026180c03385d900a600ec71a8e6b1d5644942e88045033e09bc12e83ad068a00ac08d83330f3638b4328806918aa41cc02e40538bb233f417590e92102096465381c28077002c7b788a0802703448ad8cfd002623ac81d85d91d5601141d68081054614e402982790075018601388e50d05009e329865705fa1a0a009c0270026456c03681b9008a01dc840807b055218bc2488e4306de018203dc19f0c62332408340778362195403b802700260b2404a863280ef17648ad8cfd004e0a8c32382d31d560f62036ccfd0c3e0be47bf906105ee034c32385d900da3ff44f6861f05f2010467e8f7f05ee025c054802705460f62036c61f05f2010483089ed04ce06d41a7829f01ee01ae8828397006900ee031803b059e12dc01c405b8096009431b8123026201dc1f9811f20fe442201dc2fd012238b40a18f428073046c6ed80c500d5004609090c680133fc402882d52045000602d80090c36003401c800100760044883808700c1016e004861b00720034000803b0022164c01a852b010e0152010c909122a244438c890e8003000401c80090c36001c01088110d1e20ac3494021801205c400484910012186c01c8007007600848a58145028202148288e0b1c6e12342958001001a18bc4c285cf00b601b44dd405b806a026c24e85730e2a045417380e5016602ac57781bd12020a046218c4b0496312201dc0010072002430d800700750086004861b004218bc000898514621234006805b084e10942cc806d01ca1c52036cc3d09b60f6c35583dd05b221ec241820520cd016e01089bb0072002430d8001004221e4059862f130a12342958035004a003424e85990e2a02dc61e82d903ce01b410883cd00b6045417381bd0ca2036c06f885f0e0601ec1f584a3196a220c179407b99ea33c4673869718ad01b60008009049e173c286402189220022000c0091afa1244004861b1afa1eec006807b0b2618b401a80010106024c77f913507f6065c7dd82df0136198c36188f88003002430d87bb00f635f431685930072003401085c30002173c06081ef0d160f641e9806d010f026c1b7407b8a160022035ce2500a5019e04481ba80c314ac1d6403989aa018401c807d0012186c89b800d1d8a01ac2ea85cb11f6067c03d822b00fe019c234806d04421f2432880a50985019e03585d50012186c26a8ec500f608ac03f85d91afa18b40338b6f001a01f41ee844d010e029426186510175021e03f8e69019d01ee03082d901ad01ae26a8ec50012186c89b823100d6173c010850c80d7002426a861b01ae0184318808d05b1019e883800880c3002426a90b10c3600e403e9137001a3b1402d88fb0b9601ac2ec8061012e1a4c03783d907ba08441ef8eb300ce1392030c4d52162186c34782e30282051427988ad0986018410880710f9101ae2dc84d51d8a035c30d9137001a001c05c850f0b9e082c10382e309e60f6414c83b500d2416402e4069922206fc4d0406199d601ea02dc0091e621754127850c80ab00b40b5403980fa002430d80b30846069417280130852003426a80d703fa081484980388077217446791d0801f064c74886d30d9a1d9437082610675002670380090076002e154812d192d00260918007001600242e1819f0242003c2fc80230b56016c6fe84090b2a35dc6ab856b1af1003e7f885c323a23cbc0a48fe3045e3ebc03080208017048c0258529001e016c03284090262)) (q (ReplayFast.packedGroup 5 0x2bba00ac00f00120aa2002c015004a00240008003000e001403985c31e5e05fc097814f1c6e17ec2fc80230c8e077409185ab03460ed41fb84f5028e005c00c8034802f04c4291801d1a5e03cc23c8108800b000c0098577000e0014011861b002301940084005802a002400086551c3e005c0a2813d004e00fc002801f00f20402002c0130b9e000c00685930a56067c64b804918aa35146b68d711ac635bc05083e30009009e001806502e2007e00180130aee001c008c04b0226004200ec1310252064c12f80fb0e62033200bc041002d005600e8015028607b4813800f000e382c8ef401d800e170c79785f9009d005600d81430072192c00a401b801e002400682a8802b00240078e370551003e003800900022c2c00190e905d60b4c015879b006602b484040098006004c00f800f004e173c00482ef0b2a35f411080f500290026009801d00c6003c001801f05b216547bf826705f2004c00780090006007c4f6861f003618b41a7867911ce02fa013c01d0006418476782f900bd003e001801f0026164c0918131001e418476782db0206038c14e8106801f004c001801f0b26048409880090096007430f85770b72018c3a481cb001e0b6417c8f7f1d3e0bdc0158038801f002400985930006007c00e80630b9e187c169800f09a100760048003003e004c2bb84c9003a164c0258011802204c200ec0130006007c2ca801d0c5a067c62a8c86803b000c00f80130037187c7258594802b27b4009862d05290026001801f13da187c00985770b862d346c991d103c60b6403184c9079612cc01280090b2600d41be8054801318dc09181310242148c86185b70205000e00180150036018c00491d11fe2170c7f183b303fa0fdc77c401b800600546c98b4d00124744797814905b63fc42e18013005e15dc0038647099201f47f1879b1c1613d411f8059077a01342d78521039607fc1eb83450036164c1d38131051a032c5f1812a80370d140128637006a116c00d801d129a254c22a894a803b098477086e50ed218544c781191215006e4aa896701163b6200ac003000e0de400040098c3e015c0004003802600bc2bb80030c3e186c092400380060004004807505aa004c017800700561e6c00a86550ca60bf402180390b26175401482fd119613d488a801b1c1a07fc1eb86c3011e00dc057401b85aa0b0401d821500e20d0a00ac013005e000c00082d50f3600ac00480750b72173c014820f236a03b40e583d100e20f3c030834304ba232c2c9805a800700c400a8003226e004c0178131007a009c26a80130aee006c1d9806f0b720f7420b83d88007001c00a80310226) (ReplayFast.packedGroup 3 0x480010056000c0098577000e002c0068011002a000c007801112ce24ac0018009001e001416d800b001a004400b80130aee072200bcacf14e603a459e4015804a18dc59089c1021a284a008c0130016164c30d88cb0016003400480110b86004c2e78593006a000c47d80250aee001c00a862d0922067c6588020802b002c0098593006a000c006819f002d0046005800d00063154005861b0026164c465800b0026164c001800d033e002447d8d550c5a2bbc01a400b800a002400782390015001600180130aee001c00286b90cae41440088022800b001400d8003002600542c9852b0c5a067c01a801798aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28035 : (runProg 6 (evenMask 217) (s28035,get4 s28035 0) p28035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h14 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h115 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28035 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4124 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R (R (R Z5160 u84 84) u107 107) u115 115),Z1107,Z1107⟩,⟨Z2035,Z6423,Z2035,Z2035⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z321 71),Z4416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5422 u107 107),Z1358,Z1358⟩,⟨Z2254,(R (R Z6793 u4 4) u68 68),Z2254,Z2254⟩,Z3386⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u127 Z1598 127),Z5560,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2465,Z6919,Z2465,Z2465⟩,Z3632⟩,⟨⟨(R u65 Z854 65),(R (R Z5014 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5774 u115 115),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z2675,(R Z7594 u28 28),Z2675,Z2675⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4166 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2105,(R (R Z6731 u4 4) u68 68),Z2105,Z2105⟩,Z3071⟩,⟨⟨(R u7 Z342 7),Z4498,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1426 76),Z5446,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2302,(R (R Z6814 u4 4) u68 68),Z2302,Z2302⟩,Z3470⟩,⟨⟨(R u7 Z707 7),(R (R Z4927 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1654 u128 128),Z5611,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z7062,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5036 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,(R (R Z5809 u107 107) u115 115),Z1846,Z1846⟩,⟨Z2744,(R Z7741 u28 28),Z2744,Z2744⟩,(R (R Z3899 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1183,Z5248,Z1183,Z1183⟩,⟨(R Z2160 u58 58),(R (R Z6747 u4 4) u68 68),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,Z5481,Z1484,Z1484⟩,⟨(R Z2342 u125 125),(R (R (R Z6841 u4 4) u28 28) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3530⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4961 u14 14) u78 78) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5648,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,(R Z7356 u28 28),Z2570,Z2570⟩,Z3760⟩,⟨⟨Z977,(R (R Z5068 u84 84) u115 115),Z977,Z977⟩,⟨(R u102 Z1903 102),(R Z5864 u115 115),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7834 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4362,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5283 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2198,(R (R Z6767 u4 4) u68 68),Z2198,Z2198⟩,Z3321⟩,⟨⟨(R Z515 u12 12),Z4644,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1559,Z5517,Z1559,Z1559⟩,⟨Z2403,(R (R Z6863 u4 4) u68 68),Z2403,Z2403⟩,Z3589⟩,⟨⟨(R u76 Z803 76),(R (R Z4983 u14 14) u78 78),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1751 102),Z5694,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2616,Z7510,Z2616,Z2616⟩,Z3803⟩,⟨⟨Z1072,(R Z5115 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1981 7),(R (R Z6003 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57),(R (R Z4092 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4135 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R (R Z5167 u84 84) u115 115),Z1114,Z1114⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6550 u28 28) u104 104),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z326 71),Z4442,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z5426 u115 115),Z1368,Z1368⟩,⟨Z2280,(R (R Z6799 u4 4) u68 68),Z2280,Z2280⟩,Z3413⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5570,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z6947,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3653⟩,⟨⟨(R u26 Z866 26),(R (R Z5019 u14 14) u78 78),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1820,(R Z5781 u115 115),Z1820,Z1820⟩,⟨Z2682,Z7614,Z2682,Z2682⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4172 u84 84) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z5217 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R Z6735 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5452,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2318,(R (R Z6822 u4 4) u68 68),Z2318,Z2318⟩,Z3489⟩,⟨⟨(R u7 Z716 7),(R (R Z4931 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u128 128),(R Z5618 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2518 57),Z7168,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨Z924,(R (R (R Z5042 u14 14) u78 78) u115 115),Z924,Z924⟩,⟨(R Z1865 u104 104),(R Z5823 u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2761,(R Z7752 u28 28),Z2761,Z2761⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4315,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,Z5252,Z1199,Z1199⟩,⟨Z2171,(R (R Z6752 u4 4) u68 68),Z2171,Z2171⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z436,(R Z4596 u107 107),Z436,Z436⟩,⟨(R Z1495 u125 125),(R Z5489 u115 115),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2348,(R (R (R Z6846 u4 4) u28 28) u68 68),Z2348,Z2348⟩,Z3546⟩,⟨⟨(R u71 Z751 71),(R (R Z4967 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1715,(R Z5667 u115 115),Z1715,Z1715⟩,⟨(R Z2582 u58 58),Z7421,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3775⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z5089 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1923,(R (R Z5962 u4 4) u68 68),Z1923,Z1923⟩,(R u127 (R u120 Z2859 120) 127),(R (R Z4070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4382,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,(R (R (R Z6774 u4 4) u68 68) u104 104),Z2209,Z2209⟩,Z3326⟩,⟨⟨(R u76 Z522 76),(R Z4654 u115 115),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1580,(R Z5527 u115 115),Z1580,Z1580⟩,⟨(R u127 Z2430 127),(R (R Z6867 u4 4) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3595⟩,⟨⟨(R u1 Z814 1),(R (R Z4987 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1756 102),Z5703,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2629,Z7518,Z2629,Z2629⟩,Z3823⟩,⟨⟨Z1077,(R Z5125 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R Z6018 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57),(R (R Z4097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),(R Z5176 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,(R (R Z6713 u4 4) u68 68),Z2083,Z2083⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨(R u76 Z2284 76),(R (R Z6804 u4 4) u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3424⟩,⟨⟨(R Z624 u14 14),(R (R (R Z4915 u14 14) u78 78) u84 84),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1634,Z5582,Z1634,Z1634⟩,⟨Z2484,Z6957,Z2484,Z2484⟩,Z3665⟩,⟨⟨(R u26 Z879 26),(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1826,(R Z5794 u107 107),Z1826,Z1826⟩,⟨Z2706,Z7639,Z2706,Z2706⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R Z5226 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,(R (R Z6739 u4 4) u68 68),Z2140,Z2140⟩,(R Z3119 u128 128)⟩,⟨⟨(R u1 Z389 1),Z4562,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R Z5468 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2322,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2322,Z2322⟩,Z3509⟩,⟨⟨(R u7 Z723 7),(R (R Z4952 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5623 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z7217 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨Z938,(R (R (R Z5049 u14 14) u78 78) u115 115),Z938,Z938⟩,⟨(R (R Z1869 u68 68) u104 104),Z5833,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7765 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4330,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5268 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2183,(R (R Z6758 u4 4) u68 68),Z2183,Z2183⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4614 u107 107),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1499 u125 125),Z5495,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z6852 u4 4) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3566⟩,⟨⟨Z778,(R (R Z4972 u14 14) u78 78),Z778,Z778⟩,⟨(R Z1735 u38 38),(R Z5674 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2589,(R Z7480 u104 104),Z2589,Z2589⟩,Z3782⟩,⟨⟨Z1046,(R Z5096 u84 84),Z1046,Z1046⟩,⟨(R u102 Z1968 102),(R (R Z5974 u4 4) u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z4076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4391,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1282 u90 90),Z5296,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,(R (R Z6780 u4 4) u68 68),Z2242,Z2242⟩,Z3372⟩,⟨⟨(R u76 Z575 76),Z4667,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u127 Z1588 127),Z5544,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R (R (R Z6875 u4 4) u68 68) u104 104),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3612⟩,⟨⟨(R u1 Z827 1),(R (R Z4994 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1771,(R Z5757 u107 107),Z1771,Z1771⟩,⟨Z2637,(R (R Z7526 u28 28) u104 104),Z2637,Z2637⟩,Z3833⟩,⟨⟨Z1089,(R Z5136 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1996 7),(R Z6214 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2949 121),(R (R (R Z4103 u14 14) u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4158 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R Z5188 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨(R u76 Z2288 76),(R (R Z6809 u4 4) u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3441⟩,⟨⟨(R Z646 u78 78),(R (R Z4922 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1643,(R Z5593 u115 115),Z1643,Z1643⟩,⟨(R Z2503 u128 128),Z6988,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3696⟩,⟨⟨Z897,(R (R Z5030 u14 14) u78 78),Z897,Z897⟩,⟨Z1835,(R Z5800 u107 107),Z1835,Z1835⟩,⟨Z2735,(R Z7691 u28 28),Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4215,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),Z5237,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R (R Z6743 u4 4) u68 68) u104 104),Z2151,Z2151⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u65 Z415 65),Z4568,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1476,(R Z5475 u107 107),Z1476,Z1476⟩,⟨Z2330,(R (R Z6835 u4 4) u68 68),Z2330,Z2330⟩,Z3522⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4957 u14 14) u78 78) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5633 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u115 115),Z7236,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3741⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z5060 u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u102 Z1898 102),(R Z5845 u115 115),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2825,Z7820,Z2825,Z2825⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4346,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),Z5275,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2188,(R (R Z6762 u4 4) u68 68),Z2188,Z2188⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z493,Z4627,Z493,Z493⟩,⟨(R (R Z1547 u78 78) u90 90),Z5504,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3572⟩,⟨⟨(R u76 Z791 76),(R (R Z4977 u14 14) u78 78),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1744 102),(R Z5682 u115 115),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2607 u118 118),Z7501,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3787⟩,⟨⟨Z1058,(R (R Z5106 u84 84) u107 107),Z1058,Z1058⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R Z5990 u4 4) u28 28) u68 68),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R (R Z4086 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4402 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5308,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2247,(R (R Z6786 u4 4) u68 68),Z2247,Z2247⟩,Z3380⟩,⟨⟨(R u76 Z584 76),Z4678,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1592 127),(R Z5553 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2455,(R (R Z6880 u4 4) u68 68),Z2455,Z2455⟩,Z3616⟩,⟨⟨(R u65 Z847 65),(R (R Z4998 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5766,Z1787,Z1787⟩,⟨Z2668,Z7566,Z2668,Z2668⟩,Z3840⟩,⟨⟨(R Z1102 u30 30),(R (R Z5152 u84 84) u115 115),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),Z6374,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121),(R (R Z4108 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R (R Z5161 u84 84) u107 107),Z1108,Z1108⟩,⟨Z2048,Z6439,Z2048,Z2048⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z322 71),Z4422,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z5423,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R (R Z6794 u4 4) u68 68),Z2256,Z2256⟩,Z3388⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1600,(R Z5561 u115 115),Z1600,Z1600⟩,⟨Z2467,Z6920,Z2467,Z2467⟩,Z3645⟩,⟨⟨(R u65 Z856 65),(R (R Z5015 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5775,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2676,(R Z7595 u28 28),Z2676,Z2676⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4167 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z5213 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4500,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1427,Z5447,Z1427,Z1427⟩,⟨Z2310,(R (R Z6815 u4 4) u68 68),Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4928 u14 14) u78 78) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u128 128),(R Z5612 u115 115),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2509 57),Z7105,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5037 u14 14) u78 78) u115 115),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,(R Z5812 u107 107),Z1847,Z1847⟩,⟨Z2745,(R Z7744 u28 28),Z2745,Z2745⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4231,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R Z5249 u107 107),Z1187,Z1187⟩,⟨(R Z2161 u58 58),(R (R Z6748 u4 4) u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z5482,Z1485,Z1485⟩,⟨(R Z2344 u125 125),(R (R (R Z6842 u4 4) u28 28) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨(R u71 Z746 71),(R (R Z4962 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z5663 u107 107),Z1706,Z1706⟩,⟨Z2576,Z7393,Z2576,Z2576⟩,Z3762⟩,⟨⟨Z983,(R Z5069 u84 84),Z983,Z983⟩,⟨(R u102 Z1905 102),Z5939,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7838,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,(R (R Z4066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4374,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5285,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2200,(R (R Z6768 u4 4) u68 68),Z2200,Z2200⟩,Z3323⟩,⟨⟨(R Z518 u12 12),Z4649,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1577 u63 63),Z5522,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2406,(R (R (R Z6864 u4 4) u68 68) u104 104),Z2406,Z2406⟩,Z3591⟩,⟨⟨Z804,(R (R Z4984 u14 14) u78 78),Z804,Z804⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨Z2619,(R Z7512 u28 28),Z2619,Z2619⟩,Z3805⟩,⟨⟨Z1073,(R Z5117 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1984 7),(R (R Z6006 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2942 57),(R (R Z4094 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,(R Z5170 u84 84),Z1116,Z1116⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6634 u104 104),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z327 71),(R Z4450 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z5427,Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R (R (R Z6801 u4 4) u68 68) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3415⟩,⟨⟨Z599,(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5573,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6950,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3656⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨Z2686,Z7615,Z2686,Z2686⟩,Z3864⟩⟩,⟨⟨⟨Z35,(R Z4174 u84 84),Z35,Z35⟩,⟨(R u71 Z1158 71),Z5218,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R (R Z6736 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3105⟩,⟨⟨(R u71 Z368 71),(R Z4555 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5464 u107 107),Z1447,Z1447⟩,⟨Z2319,(R (R Z6823 u4 4) u68 68),Z2319,Z2319⟩,Z3491⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4932 u14 14) u78 78) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z5619 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2524 57),Z7186,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3718⟩,⟨⟨Z926,(R (R Z5043 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1866 u68 68) u104 104),Z5824,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7753 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,(R Z5253 u115 115),Z1203,Z1203⟩,⟨Z2173,(R (R Z6753 u4 4) u68 68),Z2173,Z2173⟩,(R u127 Z3254 127)⟩,⟨⟨Z440,(R Z4598 u107 107),Z440,Z440⟩,⟨(R Z1496 u125 125),Z5490,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2351 62),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3551⟩,⟨⟨Z754,(R (R Z4969 u14 14) u78 78),Z754,Z754⟩,⟨Z1720,Z5668,Z1720,Z1720⟩,⟨(R Z2584 u58 58),(R Z7447 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3776⟩,⟨⟨Z1023,(R Z5092 u84 84),Z1023,Z1023⟩,⟨(R u102 Z1955 102),(R (R Z5963 u4 4) u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 (R u120 Z2860 120) 127),(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z4383,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,(R (R Z6775 u4 4) u68 68),Z2210,Z2210⟩,Z3333⟩,⟨⟨(R u76 Z525 76),Z4658,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u127 Z1583 127),Z5528,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2431,(R (R Z6868 u4 4) u68 68),Z2431,Z2431⟩,Z3596⟩,⟨⟨(R u1 Z817 1),(R (R Z4989 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1757 102),(R Z5754 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2632,Z7520,Z2632,Z2632⟩,Z3824⟩,⟨⟨Z1079,(R Z5128 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z6022 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57),(R (R Z4098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),(R (R Z5178 u84 84) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z6714 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),Z4484,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1385,(R Z5434 u107 107),Z1385,Z1385⟩,⟨Z2285,(R (R Z6806 u4 4) u68 68),Z2285,Z2285⟩,Z3425⟩,⟨⟨Z638,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),Z638,Z638⟩,⟨Z1637,Z5588,Z1637,Z1637⟩,⟨Z2487,Z6958,Z2487,Z2487⟩,Z3689⟩,⟨⟨(R u26 Z882 26),(R (R (R Z5025 u14 14) u78 78) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1829,(R Z5796 u107 107),Z1829,Z1829⟩,⟨(R u120 Z2709 120),Z7641,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4195,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),Z5227,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,(R (R Z6740 u4 4) u68 68),Z2141,Z2141⟩,(R Z3120 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4564,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),Z5469,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,(R (R Z6832 u4 4) u68 68),Z2323,Z2323⟩,Z3512⟩,⟨⟨(R u7 Z725 7),(R (R Z4953 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5626,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z7220,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z940,(R (R Z5052 u14 14) u78 78),Z940,Z940⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5838 u115 115),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u62 Z2777 62),(R Z7766 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4334 u107 107),Z194,Z194⟩,⟨Z1222,Z5271,Z1222,Z1222⟩,⟨Z2185,(R (R (R Z6759 u4 4) u68 68) u104 104),Z2185,Z2185⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z470 76),(R Z4616 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1530 126),Z5497,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2380 126),(R (R Z6853 u4 4) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3568⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z4973 u14 14) u78 78),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R Z1737 u38 38),(R (R Z5675 u107 107) u115 115),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2590,Z7484,Z2590,Z2590⟩,Z3783⟩,⟨⟨Z1051,(R Z5098 u84 84),Z1051,Z1051⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R Z5978 u4 4) u68 68),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4394,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1296 26),(R Z5298 u115 115),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2243,(R (R Z6781 u4 4) u68 68),Z2243,Z2243⟩,Z3373⟩,⟨⟨(R u76 Z578 76),Z4668,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u127 Z1589 127),Z5545,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R (R (R Z6876 u4 4) u68 68) u104 104),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3613⟩,⟨⟨(R u65 Z840 65),(R (R Z4995 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5759 u107 107),Z1773,Z1773⟩,⟨Z2638,(R Z7528 u28 28),Z2638,Z2638⟩,Z3835⟩,⟨⟨(R Z1097 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),Z6351,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121),(R (R (R Z4104 u14 14) u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4159 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),Z5208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),(R (R Z6720 u4 4) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z336 7),Z4492,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨(R Z2289 u107 107),(R (R Z6810 u4 4) u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3445⟩,⟨⟨(R Z647 u78 78),(R (R Z4923 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1644,Z5594,Z1644,Z1644⟩,⟨(R (R Z2504 u104 104) u128 128),Z6990,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3703⟩,⟨⟨Z909,(R (R (R Z5031 u14 14) u78 78) u115 115),Z909,Z909⟩,⟨Z1839,(R (R Z5802 u107 107) u115 115),Z1839,Z1839⟩,⟨Z2740,(R Z7693 u28 28),Z2740,Z2740⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4223,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R Z5238 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2154,(R (R Z6744 u4 4) u68 68),Z2154,Z2154⟩,(R u62 Z3181 62)⟩,⟨⟨(R u65 Z418 65),(R Z4570 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1478,(R (R Z5476 u107 107) u115 115),Z1478,Z1478⟩,⟨Z2332,(R (R Z6837 u4 4) u68 68),Z2332,Z2332⟩,Z3524⟩,⟨⟨(R u71 Z739 71),(R (R Z4958 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5636,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z7297 u28 28),Z2560,Z2560⟩,Z3756⟩,⟨⟨(R Z969 u115 115),(R Z5061 u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u102 Z1899 102),Z5848,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2837,Z7827,Z2837,Z2837⟩,(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4347,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5278 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2193,(R (R Z6764 u4 4) u68 68),Z2193,Z2193⟩,Z3317⟩,⟨⟨Z509,Z4628,Z509,Z509⟩,⟨Z1553,(R Z5512 u107 107),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6859 u4 4) u68 68),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3574⟩,⟨⟨Z794,(R (R Z4979 u14 14) u78 78),Z794,Z794⟩,⟨Z1746,(R Z5688 u115 115),Z1746,Z1746⟩,⟨(R Z2608 u118 118),Z7503,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3789⟩,⟨⟨Z1064,(R Z5107 u84 84),Z1064,Z1064⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5994 u4 4) u68 68),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u57 Z2938 57),(R (R (R Z4087 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4406,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5418,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,(R (R (R Z6788 u4 4) u68 68) u104 104),Z2248,Z2248⟩,Z3382⟩,⟨⟨(R u76 Z585 76),Z4686,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u127 Z1594 127),(R (R Z5554 u107 107) u115 115),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2459,(R (R Z6881 u4 4) u68 68),Z2459,Z2459⟩,Z3618⟩,⟨⟨(R u65 Z849 65),(R (R Z5000 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z5768,Z1788,Z1788⟩,⟨Z2669,(R Z7590 u28 28),Z2669,Z2669⟩,Z3841⟩,⟨⟨Z1103,(R Z5153 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z6382 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121),(R (R Z4114 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4131 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1110,(R (R Z5163 u84 84) u107 107),Z1110,Z1110⟩,⟨(R (R Z2051 u38 38) u56 56),Z6490,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z324 71),Z4430,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z5424,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R (R Z6795 u4 4) u68 68),Z2259,Z2259⟩,Z3390⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1606,Z5562,Z1606,Z1606⟩,⟨Z2469,(R Z6922 u28 28),Z2469,Z2469⟩,Z3647⟩,⟨⟨Z859,(R (R (R Z5016 u14 14) u78 78) u115 115),Z859,Z859⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨Z2680,(R Z7596 u28 28),Z2680,Z2680⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4168 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5215,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z6733 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4506,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1430 76),(R Z5449 u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2313,(R (R Z6816 u4 4) u68 68),Z2313,Z2313⟩,Z3472⟩,⟨⟨(R u7 Z713 7),(R (R Z4929 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u128 128),Z5613,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2512 57),Z7112,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5038 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1852,Z5819,Z1852,Z1852⟩,⟨Z2757,(R Z7750 u28 28),Z2757,Z2757⟩,Z3915⟩⟩,⟨⟨⟨Z88,(R Z4234 u115 115),Z88,Z88⟩,⟨Z1193,Z5250,Z1193,Z1193⟩,⟨(R Z2162 u58 58),(R (R Z6750 u4 4) u68 68),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z430 65),(R Z4594 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z5486,Z1487,Z1487⟩,⟨(R Z2345 u125 125),(R (R (R (R Z6843 u4 4) u28 28) u68 68) u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3534⟩,⟨⟨(R u71 Z748 71),(R (R Z4964 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨Z2579,(R Z7401 u28 28),Z2579,Z2579⟩,Z3763⟩,⟨⟨(R (R Z991 u4 4) u28 28),(R Z5071 u84 84),(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨Z1911,(R (R Z5954 u4 4) u68 68),Z1911,Z1911⟩,⟨(R u120 Z2854 120),Z7849,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z4375,Z247,Z247⟩,⟨(R u57 Z1248 57),Z5286,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2204,Z2204⟩,Z3324⟩,⟨⟨Z519,Z4650,Z519,Z519⟩,⟨(R Z1578 u63 63),(R Z5523 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2408,(R (R Z6865 u4 4) u68 68),Z2408,Z2408⟩,Z3593⟩,⟨⟨(R Z808 u78 78),(R (R Z4985 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1754,(R Z5698 u115 115),Z1754,Z1754⟩,⟨Z2620,Z7513,Z2620,Z2620⟩,Z3806⟩,⟨⟨Z1075,(R (R Z5118 u84 84) u107 107),Z1075,Z1075⟩,⟨(R u7 Z1986 7),(R (R (R Z6010 u4 4) u68 68) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2943 57),(R (R Z4095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R Z5172 u84 84),Z1119,Z1119⟩,⟨(R Z2055 u56 56),Z6642,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3018⟩,⟨⟨(R u71 Z328 71),Z4464,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,Z5429,Z1373,Z1373⟩,⟨Z2282,(R (R Z6802 u4 4) u68 68),Z2282,Z2282⟩,Z3417⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5577 u115 115),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),Z6953,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3658⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1823,(R Z5790 u107 107),Z1823,Z1823⟩,⟨(R u120 Z2703 120),Z7616,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4175 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),Z5220,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),(R (R Z6737 u4 4) u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3117⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4556 u107 107),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1461,Z5466,Z1461,Z1461⟩,⟨Z2320,(R (R Z6825 u4 4) u68 68),Z2320,Z2320⟩,Z3503⟩,⟨⟨(R u7 Z720 7),(R (R Z4933 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5620 u107 107) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z7189,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3719⟩,⟨⟨Z932,(R (R Z5045 u14 14) u78 78),Z932,Z932⟩,⟨(R (R Z1867 u68 68) u104 104),Z5826,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7760 u28 28) u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u56 56),Z5254,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2177,Z2177⟩,(R u127 Z3255 127)⟩,⟨⟨(R u26 Z450 26),(R Z4600 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1497 u125 125),Z5492,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2354 62),(R (R Z6849 u4 4) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3563⟩,⟨⟨Z758,(R (R (R Z4970 u14 14) u78 78) u107 107),Z758,Z758⟩,⟨Z1726,Z5670,Z1726,Z1726⟩,⟨(R Z2585 u58 58),(R Z7449 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3778⟩,⟨⟨Z1032,(R (R Z5093 u84 84) u107 107),Z1032,Z1032⟩,⟨(R u102 Z1957 102),(R (R Z5966 u4 4) u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2865 127),(R (R Z4074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4385 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u121 Z1279 121),(R Z5293 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R (R Z6777 u4 4) u68 68),Z2212,Z2212⟩,Z3337⟩,⟨⟨Z531,Z4659,Z531,Z531⟩,⟨Z1585,Z5530,Z1585,Z1585⟩,⟨(R u127 Z2435 127),(R (R Z6870 u4 4) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3609⟩,⟨⟨(R u1 Z823 1),(R (R Z4992 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5755 u107 107),Z1758,Z1758⟩,⟨Z2634,(R Z7522 u28 28),Z2634,Z2634⟩,Z3825⟩,⟨⟨Z1082,(R (R Z5129 u84 84) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z6026 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57),(R (R Z4099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4154 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),(R Z5181 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z6715 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z332 71),Z4486,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨(R u76 Z2286 76),(R (R Z6807 u4 4) u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3427⟩,⟨⟨Z641,(R (R (R Z4917 u14 14) u78 78) u84 84),Z641,Z641⟩,⟨Z1638,(R Z5589 u107 107),Z1638,Z1638⟩,⟨Z2493,Z6978,Z2493,Z2493⟩,Z3690⟩,⟨⟨(R u26 Z884 26),(R (R (R Z5027 u14 14) u78 78) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1830,(R (R Z5797 u107 107) u115 115),Z1830,Z1830⟩,⟨(R (R Z2716 u84 84) u115 115),Z7674,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4199,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z5230 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2143,(R (R Z6741 u4 4) u68 68),Z2143,Z2143⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u1 Z396 1),Z4566,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1474,Z5471,Z1474,Z1474⟩,⟨Z2325,(R (R Z6833 u4 4) u68 68),Z2325,Z2325⟩,Z3519⟩,⟨⟨Z728,(R (R Z4954 u14 14) u78 78),Z728,Z728⟩,⟨(R u65 Z1694 65),Z5630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7224,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z5058 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1871,Z5841,Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z7768 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5272 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2186,(R (R Z6760 u4 4) u68 68),Z2186,Z2186⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z481 76),Z4622,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1535 126),(R Z5499 u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6854 u4 4) u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3569⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R Z4974 u14 14) u78 78) u115 115),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1741,(R Z5676 u107 107),Z1741,Z1741⟩,⟨Z2596,(R Z7491 u28 28),Z2596,Z2596⟩,Z3784⟩,⟨⟨Z1054,(R Z5100 u84 84),Z1054,Z1054⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5982 u4 4) u68 68),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4398,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5301,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R (R Z6782 u4 4) u68 68),Z2244,Z2244⟩,Z3375⟩,⟨⟨(R u76 Z579 76),(R Z4674 u115 115),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1590,(R Z5546 u115 115),Z1590,Z1590⟩,⟨(R Z2449 u107 107),(R (R Z6878 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3614⟩,⟨⟨(R u65 Z843 65),(R (R Z4996 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z5762,Z1779,Z1779⟩,⟨Z2639,(R Z7530 u28 28),Z2639,Z2639⟩,Z3837⟩,⟨⟨(R Z1098 u30 30),(R Z5150 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6358,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2952 121),(R (R Z4106 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z5209,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),(R (R Z6724 u4 4) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z337 7),(R Z4494 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨Z2295,(R (R Z6811 u4 4) u68 68),Z2295,Z2295⟩,Z3446⟩,⟨⟨(R Z649 u78 78),(R (R Z4924 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1646,(R Z5608 u107 107),Z1646,Z1646⟩,⟨(R (R Z2505 u104 104) u128 128),Z7023,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3707⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5032 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1842 u4 4),(R Z5805 u107 107),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2741,(R Z7735 u28 28),Z2741,Z2741⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4225,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),(R Z5242 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u58 58),(R (R Z6745 u4 4) u68 68),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z421 65),Z4574,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1479,(R Z5477 u107 107),Z1479,Z1479⟩,⟨Z2334,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2334,Z2334⟩,Z3527⟩,⟨⟨(R u71 Z740 71),(R (R Z4959 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R Z5638 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2566,Z7314,Z2566,Z2566⟩,Z3758⟩,⟨⟨Z971,(R (R Z5064 u84 84) u107 107),Z971,Z971⟩,⟨(R u102 Z1900 102),(R Z5855 u115 115),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2848 u56 56),Z7828,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5279 u107 107),Z1235,Z1235⟩,⟨Z2194,(R (R Z6765 u4 4) u68 68),Z2194,Z2194⟩,Z3318⟩,⟨⟨Z512,(R Z4630 u115 115),Z512,Z512⟩,⟨Z1554,Z5513,Z1554,Z1554⟩,⟨Z2401,(R (R Z6860 u4 4) u68 68),Z2401,Z2401⟩,Z3575⟩,⟨⟨(R u76 Z801 76),(R (R Z4981 u14 14) u78 78),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1749 102),Z5689,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2611 u118 118),Z7506,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3792⟩,⟨⟨Z1067,(R Z5109 u84 84),Z1067,Z1067⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z5998 u4 4) u68 68),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u57 Z2939 57),(R (R Z4090 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4407,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨Z2250,(R (R Z6789 u4 4) u68 68),Z2250,Z2250⟩,Z3384⟩,⟨⟨(R u76 Z588 76),(R Z4702 u115 115),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u127 Z1595 127),(R Z5555 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2461,(R (R Z6882 u4 4) u68 68),Z2461,Z2461⟩,Z3619⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z5770,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2670,(R (R Z7592 u28 28) u104 104),Z2670,Z2670⟩,Z3854⟩,⟨⟨Z1104,(R Z5155 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2022 71),Z6390,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2957 121),(R (R Z4115 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4134 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R Z5166 u84 84),Z1113,Z1113⟩,⟨(R Z2052 u38 38),Z6522,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z325 71),(R Z4434 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),Z5425,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2279,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2279,Z2279⟩,Z3412⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨Z2472,Z6930,Z2472,Z2472⟩,Z3649⟩,⟨⟨Z864,(R (R Z5017 u14 14) u78 78),Z864,Z864⟩,⟨Z1819,(R Z5779 u115 115),Z1819,Z1819⟩,⟨Z2681,Z7603,Z2681,Z2681⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4170 u84 84) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5216,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z6734 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4508,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1439 76),Z5450,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2316,(R (R Z6818 u4 4) u68 68),Z2316,Z2316⟩,Z3475⟩,⟨⟨(R u7 Z714 7),(R (R Z4930 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1657 u128 128),Z5615,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2515 57),(R Z7130 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3715⟩,⟨⟨Z917,(R (R Z5040 u14 14) u78 78),Z917,Z917⟩,⟨Z1858,Z5821,Z1858,Z1858⟩,⟨Z2758,(R Z7751 u28 28),Z2758,Z2758⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,Z5251,Z1194,Z1194⟩,⟨Z2166,(R (R Z6751 u4 4) u68 68),Z2166,Z2166⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z431 65),(R Z4595 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,Z5488,Z1490,Z1490⟩,⟨(R Z2346 u125 125),(R (R (R Z6844 u4 4) u28 28) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R u71 Z749 71),(R (R Z4966 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,Z5666,Z1714,Z1714⟩,⟨(R Z2581 u58 58),Z7416,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3764⟩,⟨⟨(R Z992 u28 28),(R Z5088 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1914,(R (R Z5958 u4 4) u68 68),Z1914,Z1914⟩,(R u120 Z2855 120),(R (R Z4068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4376,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1274 121),Z5288,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R (R Z6772 u4 4) u68 68),Z2207,Z2207⟩,Z3325⟩,⟨⟨(R u76 Z520 76),Z4651,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1579 u63 63),Z5524,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2412,(R (R Z6866 u4 4) u68 68),Z2412,Z2412⟩,Z3594⟩,⟨⟨Z811,(R (R (R Z4986 u14 14) u78 78) u115 115),Z811,Z811⟩,⟨(R u102 Z1755 102),(R Z5700 u115 115),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2623,Z7515,Z2623,Z2623⟩,Z3809⟩,⟨⟨Z1076,(R Z5120 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z6014 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2944 57),(R (R Z4096 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4144 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),(R Z5174 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6678 u104 104),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),Z4474,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨(R u76 Z2283 76),(R (R Z6803 u4 4) u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3422⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4914 u14 14) u78 78) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1633,(R Z5579 u115 115),Z1633,Z1633⟩,⟨(R Z2480 u64 64),Z6955,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3663⟩,⟨⟨Z877,(R (R (R Z5023 u14 14) u78 78) u107 107),Z877,Z877⟩,⟨Z1824,(R Z5792 u107 107),Z1824,Z1824⟩,⟨(R u120 Z2704 120),Z7628,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),Z5223,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2136,Z2136⟩,(R Z3118 u128 128)⟩,⟨⟨Z387,Z4559,Z387,Z387⟩,⟨(R Z1469 u30 30),Z5467,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,(R (R Z6827 u4 4) u68 68),Z2321,Z2321⟩,Z3505⟩,⟨⟨(R u7 Z722 7),(R (R Z4935 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5621 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),(R Z7205 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3722⟩,⟨⟨Z935,(R (R (R Z5047 u14 14) u78 78) u115 115),Z935,Z935⟩,⟨(R Z1868 u68 68),(R Z5830 u115 115),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7764 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4324,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1212 120),Z5256,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2180,(R (R Z6757 u4 4) u68 68),Z2180,Z2180⟩,(R u127 Z3256 127)⟩,⟨⟨(R u26 Z460 26),(R (R Z4602 u107 107) u115 115),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1498 u125 125),(R Z5494 u115 115),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2360 62),(R (R (R Z6851 u4 4) u68 68) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3564⟩,⟨⟨Z768,(R (R Z4971 u14 14) u78 78),Z768,Z768⟩,⟨(R Z1734 u38 38),(R Z5673 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2586 u58 58),Z7472,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3780⟩,⟨⟨Z1044,(R Z5095 u84 84),Z1044,Z1044⟩,⟨(R u102 Z1959 102),(R (R Z5970 u4 4) u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u120 Z2911 120),(R (R Z4075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4387 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 Z1280 121),Z5294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,(R (R Z6779 u4 4) u68 68),Z2213,Z2213⟩,Z3339⟩,⟨⟨(R Z545 u107 107),Z4666,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u127 Z1586 127),(R Z5542 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2437 127),(R (R (R Z6874 u4 4) u68 68) u104 104),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3610⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4993 u14 14) u78 78) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1762,(R (R Z5756 u107 107) u115 115),Z1762,Z1762⟩,⟨Z2635,(R Z7524 u28 28),Z2635,Z2635⟩,Z3830⟩,⟨⟨Z1088,(R Z5131 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z6150 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4102 u14 14) u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4155 u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u118 118),(R (R Z5185 u84 84) u115 115),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2093 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z333 71),Z4488,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,(R Z5438 u115 115),Z1389,Z1389⟩,⟨(R u76 Z2287 76),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3430⟩,⟨⟨Z644,(R (R (R Z4919 u14 14) u78 78) u84 84),Z644,Z644⟩,⟨Z1640,Z5591,Z1640,Z1640⟩,⟨(R (R Z2501 u104 104) u128 128),Z6980,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3692⟩,⟨⟨Z887,(R (R Z5029 u14 14) u78 78),Z887,Z887⟩,⟨Z1832,(R Z5798 u107 107),Z1832,Z1832⟩,⟨Z2719,Z7683,Z2719,Z2719⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,(R (R Z6742 u4 4) u68 68),Z2145,Z2145⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4567,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1475,(R Z5474 u107 107),Z1475,Z1475⟩,⟨Z2328,(R (R (R Z6834 u4 4) u68 68) u104 104),Z2328,Z2328⟩,Z3521⟩,⟨⟨(R u71 Z733 71),(R (R Z4956 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5632,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z7225,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z5059 u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z1893 u38 38),(R Z5843 u115 115),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z2790 62),(R Z7818 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4054 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z5273,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2187,(R (R Z6761 u4 4) u68 68),Z2187,Z2187⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4623,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5501 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R (R Z6856 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩,⟨⟨(R u76 Z790 76),(R (R Z4975 u14 14) u78 78),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1743 102),(R Z5678 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2602,Z7499,Z2602,Z2602⟩,Z3786⟩,⟨⟨Z1056,(R Z5103 u84 84),Z1056,Z1056⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5986 u4 4) u68 68),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4399,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5303 u115 115),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2245,Z2245⟩,Z3376⟩,⟨⟨(R u76 Z582 76),(R Z4676 u115 115),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1591,Z5549,Z1591,Z1591⟩,⟨Z2454,(R (R Z6879 u4 4) u68 68),Z2454,Z2454⟩,Z3615⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5764,Z1782,Z1782⟩,⟨Z2666,Z7550,Z2666,Z2666⟩,Z3839⟩,⟨⟨(R Z1101 u30 30),(R Z5151 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6362 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2953 121),(R (R Z4107 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4163 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z5210,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R (R Z6727 u4 4) u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z338 7),(R Z4496 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R Z5445 u107 107),Z1393,Z1393⟩,⟨Z2300,(R (R (R Z6813 u4 4) u68 68) u104 104),Z2300,Z2300⟩,Z3465⟩,⟨⟨Z651,(R (R Z4925 u14 14) u78 78),Z651,Z651⟩,⟨Z1649,Z5610,Z1649,Z1649⟩,⟨(R (R Z2506 u104 104) u128 128),Z7032,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5034 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1843 u4 4),(R (R Z5807 u107 107) u115 115),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2743,(R Z7737 u28 28),Z2743,Z2743⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4226,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R Z2159 u58 58),(R (R Z6746 u4 4) u68 68),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z422 65),Z4575,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,(R Z5479 u107 107),Z1481,Z1481⟩,⟨Z2336,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2336,Z2336⟩,Z3528⟩,⟨⟨(R u71 Z742 71),(R (R Z4960 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5643 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2567,Z7337,Z2567,Z2567⟩,Z3759⟩,⟨⟨Z974,(R Z5065 u84 84),Z974,Z974⟩,⟨(R u102 Z1902 102),Z5858,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7830,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R (R Z4062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4350 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5281 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2196,(R (R Z6766 u4 4) u68 68),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R Z514 u12 12),Z4635,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,(R Z5516 u115 115),Z1558,Z1558⟩,⟨Z2402,(R (R Z6861 u4 4) u68 68),Z2402,Z2402⟩,Z3579⟩,⟨⟨(R u76 Z802 76),(R (R (R Z4982 u14 14) u78 78) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1750 102),Z5691,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2612 u118 118),Z7508,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3801⟩,⟨⟨Z1070,(R Z5113 u84 84),Z1070,Z1070⟩,⟨Z1977,(R (R Z6002 u4 4) u68 68),Z1977,Z1977⟩,(R u57 Z2940 57),(R (R Z4091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4414,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,Z5421,Z1355,Z1355⟩,⟨Z2253,(R (R Z6791 u4 4) u68 68),Z2253,Z2253⟩,Z3385⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u127 Z1597 127),(R Z5557 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2463,Z6918,Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R (R Z5013 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5772,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2674,(R Z7593 u28 28),Z2674,Z2674⟩,Z3858⟩,⟨⟨Z1105,(R (R Z5158 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6411 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121),(R (R Z4116 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28035 ok28035)
