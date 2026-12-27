import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067101294636) (lf 57349) (lf 57349)) (node (lf 1958059) (lf 9371981933915436531796) (lf 1958059) (lf 1958059)) (node (lf 8120901719) (lf 93468555034646) (lf 8120901719) (lf 8120901719)) (lf 3178833)) (node (node (lf 112161730035853) (lf 1080973869248479284) (lf 112161730035853) (lf 112161730035853)) (node (lf 17114325175) (lf 134699570298892) (lf 17114325175) (lf 17114325175)) (node (lf 61029808136231) (lf 111063023091786) (lf 61029808136231) (lf 61029808136231)) (lf 864776894657298439)) (node (node (lf 14564139157) (lf 12885770304) (lf 14564139157) (lf 14564139157)) (node (lf 98530627489893313900199942) (lf 138001058660388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007253) (lf 963856087936040988)) (node (node (lf 12013854883) (lf 9371846814931498893376) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 1130522267282505802) (lf 7449747535) (lf 7449747535)) (lf 3244301) (lf 1116987273641295912))) (node (node (node (lf 1597603) (lf 918828889097732140) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 126450951569498) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 6493992592248802672672) (lf 52232909840411) (lf 52232909840411)) (lf 3440993)) (node (node (lf 1204243) (lf 1026938369496236084) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 16845537300) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929895) (lf 12751339582) (lf 62129856929895) (lf 62129856929895)) (lf 12885426187)) (node (node (lf 10470252690) (lf 13690945612) (lf 10470252690) (lf 10470252690)) (node (lf 44535120453641) (lf 1130500274902138922) (lf 44535120453641) (lf 44535120453641)) (lf 17114783975) (lf 105563585773596)) (node (node (lf 94569074278532) (lf 9371972915721065496640) (lf 94569074278532) (lf 94569074278532)) (node (lf 5839167571) (lf 138004682096734) (lf 5839167571) (lf 5839167571)) (lf 3195163) (lf 13690830888))) (node (node (node (lf 10000375941) (lf 100061598367796) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 1117024657037197418) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 828759099465662500) (lf 69825364451415) (lf 69825364451415)) (lf 3285391)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (node (lf 55530505150531) (lf 1130491477735243802) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856716849) (lf 1071967769371328586) (lf 62129856716849) (lf 62129856716849)) (lf 918839882200645639)) (node (node (lf 88521223348365) (lf 126458199326806) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746287240) (lf 138000521101360) (lf 118760746287240) (lf 118760746287240)) (lf 2089211) (lf 8486367050803601473564)) (node (node (lf 26940786663433) (lf 9371909869724328706120) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522515988) (lf 855785093397463048) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244331) (lf 918844280247222312))) (node (node (node (lf 13422895236) (lf 900825483422728244) (lf 13422895236) (lf 13422895236)) (node (lf 532533) (lf 1130514566271811592) (lf 532533) (lf 532533)) (node (lf 15369789635) (lf 130853024677926) (lf 15369789635) (lf 15369789635)) (lf 3473785)) (node (node (lf 12282159251) (lf 9371864823832450269238) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 1130494776672829472) (lf 125908377215173) (lf 125908377215173)) (lf 2056437) (lf 94568469331996)) (node (node (lf 6375858207) (lf 136354877866086) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 138001460625470) (lf 42336231399437) (lf 42336231399437)) (lf 3219847) (lf 1144000075715526684)) (node (node (lf 24741897609229) (lf 9371909871923351961676) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 118756651761676) (lf 52232641470535) (lf 52232641470535)) (lf 3227973) (lf 1144039658134208552)))) (node (node (node (node (lf 286727) (lf 109962706092076) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 9372026969911710318676) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 7969849206241004863510) (lf 8120901705) (lf 8120901705)) (lf 3473749)) (node (node (lf 647199) (lf 963882476215304244) (lf 647199) (lf 647199)) (node (lf 35738356162593) (lf 1130485979774369812) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805189808295) (lf 1507408) (lf 135805189808295) (lf 135805189808295)) (lf 3489988615)) (node (node (lf 14564139145) (lf 112163608428616) (lf 14564139145) (lf 14564139145)) (node (lf 118210990497987) (lf 138001058676774) (lf 118210990497987) (lf 118210990497987)) (lf 8121147479) (lf 85769020932124)) (node (node (lf 8338730055520019054755) (lf 7896161332227578953792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 1130534361910591562) (lf 6375989319) (lf 6375989319)) (lf 3260687) (lf 105557411659816))) (node (node (node (lf 1409359877) (lf 9371972904725949218860) (lf 1409359877) (lf 1409359877)) (node (lf 12282388643) (lf 139646433312858) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 7969849211738563002400) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375461)) (node (node (lf 10134659219) (lf 1144031961552699444) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 1130493676490096662) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574799) (lf 130854635290686) (lf 69826572574799) (lf 69826572574799)) (lf 14362001415)) (node (node (lf 1286173) (lf 131955086458956) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 1130514568553513002) (lf 48933166948361) (lf 48933166948361)) (lf 16577781943) (lf 117658213859356)) (node (node (lf 1368103) (lf 9150666030031676768320) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 6051252706886319079432) (lf 6107619411) (lf 6107619411)) (lf 3244321) (lf 15301640232))) (node (node (node (lf 13221666949) (lf 12885426228) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 1130484879457419272) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376005665) (lf 101166076379172) (lf 6376005665) (lf 6376005665)) (lf 3441009)) (node (node (lf 14295408787) (lf 126456051843126) (lf 14295408787) (lf 14295408787)) (node (lf 55531042054213) (lf 1130500273828397082) (lf 55531042054213) (lf 55531042054213)) (node (lf 1974510) (lf 15972810832) (lf 1974510) (lf 1974510)) (lf 1144040757645852683)) (node (node (lf 990879889489084556) (lf 139652339056726) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979607107) (lf 1130534360165761072) (lf 58829979607107) (lf 58829979607107)) (lf 2089087) (lf 7527172387765978988572)) (node (node (lf 1333091880732491784) (lf 1035937872572366920) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530389) (lf 9127460872) (lf 119311307530389) (lf 119311307530389)) (lf 3244337) (lf 1026932871938015272))) (node (node (node (lf 614411) (lf 105559156588596) (lf 614411) (lf 614411)) (node (lf 434205) (lf 16845438984) (lf 434205) (lf 434205)) (node (lf 1876069) (lf 118758665027626) (lf 1876069) (lf 1876069)) (lf 3416479)) (node (node (lf 117659959222418) (lf 1144014369366687798) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747289221) (lf 1130514567882424352) (lf 117111747289221) (lf 117111747289221)) (lf 2023651) (lf 7822194192156302082076)) (node (node (lf 4362346525) (lf 17046683754) (lf 4362346525) (lf 4362346525)) (node (lf 1495237412451287052) (lf 16845881406) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3285391) (lf 8855473069064303984668)) (node (node (lf 97318390243469) (lf 1035940071595622476) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441649815) (lf 6125012668180596998164) (lf 119311441649815) (lf 119311441649815)) (lf 3260743) (lf 1117024657037197352)))) (node (node (node (node (lf 548883) (lf 11543461932) (lf 548883) (lf 548883)) (node (lf 11215908654132547092496) (lf 9150611998930776129622) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 136903762043081) (lf 108861718052886) (lf 136903762043081) (lf 136903762043081)) (lf 3490135)) (node (node (lf 3288473613) (lf 1144026463994478644) (lf 3288473613) (lf 3288473613)) (node (lf 106115691323553) (lf 1130494775867523092) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 15973417070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112155286634507)) (node (node (lf 972878685320429704) (lf 125357748158536) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1035945575462789314) (lf 1130512369261789222) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8523800631) (lf 100066027552796)) (node (node (lf 29140078370853) (lf 9150539929242110165056) (lf 29140078370853) (lf 29140078370853)) (node (lf 7583965263) (lf 2056272) (lf 7583965263) (lf 7583965263)) (lf 3227925) (lf 117653515960360))) (node (node (node (lf 2483134469) (lf 1144008871808679980) (lf 2483134469) (lf 2483134469)) (node (lf 3557187605) (lf 9371981942711529554020) (lf 3557187605) (lf 3557187605)) (node (lf 121510263619740) (lf 108862389141536) (lf 121510263619740) (lf 121510263619740)) (lf 3506533)) (node (node (lf 10403111059) (lf 1117018059967332404) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 138001058545686) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291535) (lf 13154107460) (lf 69826438291535) (lf 69826438291535)) (lf 15435874311)) (node (node (lf 15944730714125) (lf 14227816532) (lf 15944730714125) (lf 15944730714125)) (node (lf 119310502125765) (lf 16845717546) (lf 119310502125765) (lf 119310502125765)) (lf 25233924214) (lf 10469851164)) (node (node (lf 10847144904496058220550) (lf 9150503904843137646664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14295916739) (lf 7969732104954111623176) (lf 14295916739) (lf 14295916739)) (lf 3162407) (lf 16643981352))) (node (node (node (lf 319495) (lf 14362001460) (lf 319495) (lf 319495)) (node (lf 9076626847213796245654) (lf 1130493675550572552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193519952724000) (lf 93469628776486) (lf 193519952724000) (lf 193519952724000)) (lf 3359091)) (node (node (lf 14295408773) (lf 139650191573046) (lf 14295408773) (lf 14295408773)) (node (lf 97926681079912863791333380) (lf 1130512368456482842) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974448) (lf 10469310492)) (node (node (lf 2214846487) (lf 16643981402) (lf 2214846487) (lf 2214846487)) (node (lf 13691871426) (lf 16845832272) (lf 13691871426) (lf 13691871426)) (lf 1720444884563509310) (lf 918820093004709916)) (node (node (lf 1342130966025822218) (lf 1144024264971468872) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 9003002018649834406036) (lf 81373255860236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3506485) (lf 963886874261880872))) (node (node (node (lf 81000833945388945089052676) (lf 1080969471201902644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 69823216672799) (lf 1130493675819008012) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848296484) (lf 111062486171696) (lf 195719848296484) (lf 195719848296484)) (lf 3441023)) (node (node (lf 12416458903) (lf 9372026953419035902006) (lf 12416458903) (lf 12416458903)) (node (lf 7822338331541218279556) (lf 1130522264463933472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056403) (lf 774704904928591900)) (node (node (lf 1335331) (lf 7527172407557188288576) (lf 1335331) (lf 1335331)) (node (lf 120960038027460) (lf 16443277380) (lf 120960038027460) (lf 120960038027460)) (lf 3514795) (lf 94561490010152)) (node (node (lf 95119165653132) (lf 9150666036628746534988) (lf 95119165653132) (lf 95119165653132)) (node (lf 9076770979996205891734) (lf 12349243412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457353) (lf 900814488306352172)))) (node (node (node (node (lf 1335429) (lf 131952938975276) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 9150666042126304673878) (lf 12953460909) (lf 12953460909)) (node (lf 14564368585) (lf 130851950936086) (lf 14564368585) (lf 14564368585)) (lf 3490139)) (node (node (lf 5435957257) (lf 1080980466318344244) (lf 5435957257) (lf 5435957257)) (node (lf 106115624272032) (lf 1130514567077117972) (lf 106115624272032) (lf 106115624272032)) (node (lf 1630363545429098570) (lf 108864402407486) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 112155286732811)) (node (node (lf 10404098780955983101962) (lf 136352864600136) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 44535120453701) (lf 137999850127398) (lf 44535120453701) (lf 44535120453701)) (lf 17114800375) (lf 8412535038512355262492)) (node (node (lf 88253503491431971867082756) (lf 1035933474257322048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7583965257) (lf 16846094424) (lf 7583965257) (lf 7583965257)) (lf 3227927) (lf 136347495333928))) (node (node (node (lf 9463472261) (lf 900819985864507444) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 1117019159479009382) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604055) (lf 828753601907441700) (lf 8523604055) (lf 8523604055)) (lf 3359083)) (node (node (lf 7748434236364146507923) (lf 1144046255204073524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 137998776385558) (lf 15235375299) (lf 15235375299)) (node (lf 16175194343) (lf 13288325190) (lf 16175194343) (lf 16175194343)) (lf 16643981323)) (node (node (lf 88521223397525) (lf 136353669906516) (lf 88521223397525) (lf 88521223397525)) (node (lf 118760746303684) (lf 1130511270421233712) (lf 118760746303684) (lf 118760746303684)) (lf 136905708437688) (lf 7379562406379015110684)) (node (node (lf 15503646887) (lf 9150539933640156676168) (lf 15503646887) (lf 15503646887)) (node (lf 963886882651390098) (lf 91268592222216) (lf 963886882651390098) (lf 963886882651390098)) (lf 3309863) (lf 954868679756480552))) (node (node (node (lf 9740061023700435124228) (lf 868404) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 136902151184567) (lf 1130500272620437512) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 12349390886) (lf 7181492323) (lf 7181492323)) (lf 3375481)) (node (node (lf 10256632915856606773254) (lf 900819987072614454) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311491) (lf 137999044821018) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 85769020833820)) (node (node (lf 4228112411) (lf 136354743648356) (lf 4228112411) (lf 4228112411)) (node (lf 1663170) (lf 138004682702958) (lf 1663170) (lf 1663170)) (lf 140204511772862) (lf 8855392004271011168284)) (node (node (lf 26941055131685) (lf 7896161338824648720460) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 882806691430170636) (lf 1761367) (lf 1761367)) (lf 3277119) (lf 131948912263208))) (node (node (node (lf 112711552966797) (lf 954873077803057204) (lf 112711552966797) (lf 112711552966797)) (node (lf 1432213954964668446) (lf 1103478675124649996) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1099004218327990436) (lf 909834889216999492) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85765396856839)) (node (node (lf 14564139159) (lf 117660629778496) (lf 14564139159) (lf 14564139159)) (node (lf 8412670172896167501956) (lf 1130534359092019232) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1728691) (lf 864776894657495068)) (node (node (lf 11208532131) (lf 8486403099391829803072) (lf 11208532131) (lf 11208532131)) (node (lf 120960037978252) (lf 138001997611078) (lf 120960037978252) (lf 120960037978252)) (lf 3227913) (lf 1026915279751708712)) (node (node (lf 1564849) (lf 116555346821204) (lf 1564849) (lf 1564849)) (node (lf 5973401685) (lf 118757188632596) (lf 5973401685) (lf 5973401685)) (lf 3375437) (lf 1035922479140732972))))) (node (node (node (node (node (lf 155653) (lf 8412535047308448284716) (lf 155653) (lf 155653)) (node (lf 1564839) (lf 1080980466318524500) (lf 1564839) (lf 1564839)) (node (lf 5973385289) (lf 96767089967126) (lf 5973385289) (lf 5973385289)) (lf 3375445)) (node (node (lf 918828892453707908) (lf 1117002666804314164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 139650863194294) (lf 137998105296908) (lf 139650863194294) (lf 139650863194294)) (node (lf 13208400242012121219142) (lf 13557497930) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 85769020735499)) (node (node (lf 12416458889) (lf 131954281152576) (lf 12416458889) (lf 12416458889)) (node (lf 98531217785703672605851654) (lf 16443015204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023543) (lf 85767947190300)) (node (node (lf 15235080355) (lf 7896125303430559924288) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 138002266046538) (lf 5302214727) (lf 5302214727)) (lf 3162383) (lf 1144008871808172072))) (node (node (node (lf 106663500726404) (lf 9371864818334892130348) (lf 106663500726404) (lf 106663500726404)) (node (lf 3691421747) (lf 1080990361923141722) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 6494001599448057430048) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473761)) (node (node (lf 1543675923) (lf 1035945568885194804) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 1130534358286712852) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574827) (lf 972881979425620030) (lf 69826572574827) (lf 69826572574827)) (lf 13422362631)) (node (node (lf 1278107) (lf 125358016593996) (lf 1278107) (lf 1278107)) (node (lf 48933166964745) (lf 138001058709546) (lf 48933166964745) (lf 48933166964745)) (lf 17114783959) (lf 109961632350236)) (node (node (lf 125355869642914) (lf 8855473088855513284672) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107603027) (lf 16443621486) (lf 6107603027) (lf 6107603027)) (lf 3293467) (lf 14227767336))) (node (node (node (lf 11074117765) (lf 1035927976698888244) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091751) (lf 1144050653250650218) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658223678075989245982) (lf 7969786163542802956324) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309935)) (node (node (lf 10182836931262867980292) (lf 117659958689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042021443) (lf 1130493676758532122) (lf 55531042021443) (lf 55531042021443)) (node (lf 202317723713616) (lf 130855440597066) (lf 202317723713616) (lf 202317723713616)) (lf 918839882200645643)) (node (node (lf 121506572181645) (lf 14362165334) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 138000521216048) (lf 1663051) (lf 1663051)) (lf 2056413) (lf 864776897476165660)) (node (node (lf 26940786647049) (lf 109958277054536) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 12349145096) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309867) (lf 954873077803057192))) (node (node (node (lf 106507) (lf 918839882200645684) (lf 106507) (lf 106507)) (node (lf 532525) (lf 137997836746760) (lf 532525) (lf 532525)) (node (lf 15369789603) (lf 12349423658) (lf 15369789603) (lf 15369789603)) (lf 3506553)) (node (node (lf 14429642899) (lf 9371900852629469298742) (lf 14429642899) (lf 14429642899)) (node (lf 117111478853765) (lf 1130496975696117792) (lf 117111478853765) (lf 117111478853765)) (lf 2007267) (lf 7084324429206577840156)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 1130522266477199422) (lf 44535388872717) (lf 44535388872717)) (lf 3227907) (lf 8855464061865049227292)) (node (node (lf 26941055082509) (lf 1035940071327088716) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 130851279847436) (lf 52232641372183) (lf 52232641372183)) (lf 3162439) (lf 1144040757645852712)))) (node (node (node (node (lf 155659) (lf 112161729380396) (lf 155659) (lf 155659)) (node (lf 62125695672361) (lf 9372062998708729348180) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441764553) (lf 855766398881218582) (lf 119311441764553) (lf 119311441764553)) (lf 3490133)) (node (node (lf 9961593097067841011718) (lf 112156226453556) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 4362477601) (lf 1130488178797658132) (lf 4362477601) (lf 4362477601)) (node (lf 1108016365720846534) (lf 14497022040) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3489988619)) (node (node (lf 828750302433935496) (lf 116561655005256) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127008023060679) (lf 1130507971215212582) (lf 127008023060679) (lf 127008023060679)) (lf 8121147447) (lf 1080949679992504348)) (node (node (lf 1351717) (lf 8412670166292385923136) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 16442441808) (lf 7449731143) (lf 7449731143)) (lf 3293455) (lf 109955995041832))) (node (node (node (lf 2483101701) (lf 1035922479409578028) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 1144046255204073562) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 855771896439357472) (lf 14832804045) (lf 14832804045)) (lf 3391845)) (node (node (lf 10403094675) (lf 126450683035700) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 1130494776001740822) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324327) (lf 108864805060676) (lf 69826438324327) (lf 69826438324327)) (lf 14362001419)) (node (node (lf 18143888236565) (lf 136353133035596) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852041) (lf 138000118448170) (lf 48933703852041) (lf 48933703852041)) (lf 16577650871) (lf 10469720092)) (node (node (lf 30239321546787) (lf 7822338331533634011208) (lf 30239321546787) (lf 30239321546787)) (node (lf 5839151123) (lf 6125039683181291503624) (lf 5839151123) (lf 5839151123)) (lf 3293473) (lf 15435874344))) (node (node (node (lf 13221798021) (lf 13422362676) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 1130485978969063432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973352481) (lf 12349374500) (lf 5973352481) (lf 5973352481)) (lf 3457393)) (node (node (lf 117108525670547) (lf 12214681654) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 138001058578458) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175186096) (lf 14496284760) (lf 16175186096) (lf 16175186096)) (lf 139646433312775)) (node (node (lf 990878240020267148) (lf 15301640282) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 134702926594110) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438225983) (lf 8486403079600620503068)) (node (node (lf 1400875) (lf 8855473093253559795784) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 118756383326216) (lf 121510599237829) (lf 121510599237829)) (lf 3309873) (lf 112157300195368))) (node (node (node (lf 1155085) (lf 1026926274868150324) (lf 1155085) (lf 1155085)) (node (lf 368669) (lf 1130534357481406472) (lf 368669) (lf 368669)) (node (lf 195719848542276) (lf 855785096081817648) (lf 195719848542276) (lf 195719848542276)) (lf 3359103)) (node (node (lf 10134659209) (lf 9371972910223507357750) (lf 10134659209) (lf 10134659209)) (node (lf 125907840311429) (lf 134700912476192) (lf 125907840311429) (lf 125907840311429)) (lf 2023635) (lf 7895981168451274506268)) (node (node (lf 4362346513) (lf 136355548954736) (lf 4362346513) (lf 4362346513)) (node (lf 1495239061920055308) (lf 1130512371275055172) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3318163) (lf 9371981903129110954012)) (node (node (lf 792728653582860428) (lf 8855473095452583051340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118211661586583) (lf 6493947549655459119124) (lf 118211661586583) (lf 118211661586583)) (lf 3293511) (lf 819749693805723692)))) (node (node (node (node (lf 548899) (lf 125355869110316) (lf 548899) (lf 548899)) (node (lf 11216124826914660876304) (lf 9371972927815693402198) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 111060741341206) (lf 14564384969) (lf 14564384969)) (lf 3391835)) (node (node (lf 5435957261) (lf 963886874261880884) (lf 5435957261) (lf 5435957261)) (node (lf 106115288670369) (lf 1130496974890811412) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076801099) (lf 107764890763326) (lf 61030076801099) (lf 61030076801099)) (lf 425995)) (node (node (lf 972878685320413320) (lf 126457259802696) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 126458200129735) (lf 1130514568285077542) (lf 126458200129735) (lf 126458200129735)) (lf 7986798679) (lf 7379517370382741323804)) (node (node (lf 55528357437477) (lf 8412679173491640680512) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436448841) (lf 138004682096720) (lf 5436448841) (lf 5436448841)) (lf 3277077) (lf 6040223784))) (node (node (node (lf 4630618117) (lf 9372062976718496792620) (lf 4630618117) (lf 4630618117)) (node (lf 3557072917) (lf 1080989262411546724) (lf 3557072917) (lf 3557072917)) (node (lf 6376087639) (lf 10738073632) (lf 6376087639) (lf 6376087639)) (lf 3359079)) (node (node (lf 12013723795) (lf 1144039658134208564) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 1130507970141470742) (lf 14161600707) (lf 14161600707)) (node (lf 13503584177088541573198) (lf 130855037943876) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 15435874315)) (node (node (lf 18143888187405) (lf 126458065109076) (lf 18143888187405) (lf 18143888187405)) (node (lf 110514274869385) (lf 1130534359763107882) (lf 110514274869385) (lf 110514274869385)) (lf 206716307161176) (lf 131951865233436)) (node (node (lf 10847144912192706764806) (lf 7896161336625625464904) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14295916691) (lf 90169080578056) (lf 14295916691) (lf 14295916691)) (lf 3211559) (lf 17046683688))) (node (node (node (lf 581639) (lf 737332) (lf 581639) (lf 581639)) (node (lf 9076653869361651826838) (lf 1130494775062216712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 828759099599880230) (lf 1859683) (lf 1859683)) (lf 3391859)) (node (node (lf 117108525670533) (lf 7896071254737473241142) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111478853827) (lf 1130514567479771162) (lf 117111478853827) (lf 117111478853827)) (lf 974947) (lf 864776894657396764)) (node (node (lf 4228128799) (lf 17046683738) (lf 4228128799) (lf 4228128799)) (node (lf 13691871426) (lf 16845832286) (lf 13691871426) (lf 13691871426)) (lf 140204310388927) (lf 8855355975473992138780)) (node (node (lf 1342130965958639626) (lf 9150666034429723279432) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 9002984002601856041108) (lf 7969741114352389636108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359031) (lf 1026937269984591912))) (node (node (node (lf 81000834017446539126980612) (lf 1116998268757737524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1432179870104207390) (lf 1103473177566429196) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 125909316706469) (lf 11811815472) (lf 125909316706469) (lf 125909316706469)) (lf 3473791)) (node (node (lf 14563942551) (lf 109964048269376) (lf 14563942551) (lf 14563942551)) (node (lf 8412634141899923931268) (lf 134700912590880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056371) (lf 9371720694350722990108)) (node (node (lf 2617548835) (lf 7822320312737077985344) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 1130534361507938372) (lf 112713499443340) (lf 112713499443340)) (lf 3383707) (lf 11543085096)) (node (node (lf 96768634421388) (lf 8412679184486756958292) (lf 96768634421388) (lf 96768634421388)) (node (lf 1108004270018969750) (lf 104463537258516) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3490121) (lf 918828887084269612)))) (node (node (node (node (lf 1597573) (lf 136350985551916) (lf 1597573) (lf 1597573)) (node (lf 16174817457) (lf 9372026971011221946454) (lf 16174817457) (lf 16174817457)) (node (lf 16711885013) (lf 93468823470106) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 3288604689) (lf 1117009263874179124) (lf 3288604689) (lf 3288604689)) (node (lf 106115624206496) (lf 1130522263658627092) (lf 106115624206496) (lf 106115624206496)) (node (lf 1630363545429098538) (lf 111063425695806) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 139646432870407)) (node (node (lf 85232590831888008332066826) (lf 139651399532616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166964805) (lf 16443031590) (lf 48933166964805) (lf 48933166964805)) (lf 16712130791) (lf 8486322014807327686684)) (node (node (lf 88255274414894044026257412) (lf 1080969471202115648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7583965201) (lf 1130534362850115672) (lf 7583965201) (lf 7583965201)) (lf 3277079) (lf 139646432870440))) (node (node (node (lf 10000343173) (lf 918834384642424884) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578662) (lf 1144040757645885542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054815) (lf 747687703466000420) (lf 6376054815) (lf 6376054815)) (lf 3391851)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 8338874188302428700867) (lf 16442900502) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114734831) (lf 130855172161606) (lf 17114734831) (lf 17114734831)) (lf 17046683659)) (node (node (lf 88521223397517) (lf 139652204838996) (lf 88521223397517) (lf 88521223397517)) (node (lf 972888033719779464) (lf 1130512369932877872) (lf 972888033719779464) (lf 972888033719779464)) (lf 1121531563521802424) (lf 7527136358968959959068)) (node (node (lf 126456052375714) (lf 9371900862525073948744) (lf 126456052375714) (lf 126456052375714)) (node (lf 1744981) (lf 828759097586614280) (lf 1744981) (lf 1744981)) (lf 3457321) (lf 963875879145439272))) (node (node (node (lf 9740205138888510980100) (lf 16107044916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622839) (lf 138001058430984) (lf 16711622839) (lf 16711622839)) (node (lf 6913024067) (lf 104464745218086) (lf 6913024067) (lf 6913024067)) (lf 3408249)) (node (node (lf 10256777031044682629126) (lf 900819988146356278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182403) (lf 16845586458) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 1144000075715117084)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 1130511271360757822) (lf 1679437) (lf 1679437)) (lf 140204511707326) (lf 9371900838335818137628)) (node (node (lf 3288703019) (lf 954875278302806092) (lf 3288703019) (lf 3288703019)) (node (lf 52232775721031) (lf 909828289194442764) (lf 52232775721031) (lf 52232775721031)) (lf 3309887) (lf 136347495645224))) (node (node (node (lf 94568470126724) (lf 963880277192015924) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953575607) (lf 1130500272888872972) (lf 12953575607) (lf 12953575607)) (node (lf 134155788124324) (lf 107764488208452) (lf 134155788124324) (lf 134155788124324)) (lf 85765396856843)) (node (node (lf 10805747849) (lf 12885639232) (lf 10805747849) (lf 10805747849)) (node (lf 1630279) (lf 1130494776941264932) (lf 1630279) (lf 1630279)) (lf 9224480056518695862450) (lf 900805692213329948)) (node (node (lf 11476967587) (lf 900825485704495168) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 16443293766) (lf 5436465227) (lf 5436465227)) (lf 3293449) (lf 1035922479140667432)) (node (node (lf 1958065) (lf 9150611997831264501844) (lf 1958065) (lf 1958065)) (node (lf 48934106603593) (lf 130851816718356) (lf 48934106603593) (lf 48934106603593)) (lf 3391821) (lf 94565113954348))))) (node (node (node (node (node (lf 286725) (lf 9371765739143089799212) (lf 286725) (lf 286725)) (node (lf 1958055) (lf 1144030862041235540) (lf 1958055) (lf 1958055)) (node (lf 8120901717) (lf 12349259798) (lf 8120901717) (lf 8120901717)) (lf 3391829)) (node (node (lf 253969) (lf 1144024264971190324) (lf 253969) (lf 253969)) (node (lf 1581121) (lf 16442818572) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 118759604551760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 94560953106439)) (node (node (lf 14563942537) (lf 136352327729216) (lf 14563942537) (lf 14563942537)) (node (lf 98531217821735768226848774) (lf 1130496976098770982) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523817079) (lf 1026906483658752028)) (node (node (lf 12013887651) (lf 8412634137495366893632) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 16443326538) (lf 6375989323) (lf 6375989323)) (lf 3211535) (lf 100059182432296))) (node (node (node (lf 1089541) (lf 9371900847131911159852) (lf 1089541) (lf 1089541)) (node (lf 3691405347) (lf 1144040757645852762) (lf 3691405347) (lf 3691405347)) (node (lf 1558297154224275482) (lf 12349341728) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490145)) (node (node (lf 1812111379) (lf 1080981565829988404) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 1130488178931875862) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929871) (lf 118760007204926) (lf 62129856929871) (lf 62129856929871)) (lf 13422362635)) (node (node (lf 10470252690) (lf 126457528238156) (lf 10470252690) (lf 10470252690)) (node (lf 48933703852101) (lf 1130507971483648042) (lf 48933703852101) (lf 48933703852101)) (lf 17114783927) (lf 112160655638556)) (node (node (lf 125355399856260) (lf 1080969471202246720) (lf 125355399856260) (lf 125355399856260)) (node (lf 5704933443) (lf 16846274670) (lf 5704933443) (lf 5704933443)) (lf 3178785) (lf 14362001448))) (node (node (node (lf 13221601413) (lf 1080963973643681844) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091735) (lf 9372063014101892137072) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376071249) (lf 96768029491236) (lf 6376071249) (lf 6376071249)) (lf 3375473)) (node (node (lf 10182981046450943836164) (lf 12214550582) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 46734412161093) (lf 1130494776270176282) (lf 46734412161093) (lf 46734412161093)) (node (lf 202317723713584) (lf 14496235600) (lf 202317723713584) (lf 202317723713584)) (lf 963886874261880843)) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979623499) (lf 16443113520) (lf 58829979623499) (lf 58829979623499)) (lf 2007261) (lf 9150449837458353291292)) (node (node (lf 1333091880732508196) (lf 1080973869248626760) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522401300) (lf 107761266884616) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178801) (lf 1026930672914726952))) (node (node (node (lf 221195) (lf 954868679756480564) (lf 221195) (lf 221195)) (node (lf 532509) (lf 137997836861448) (lf 532509) (lf 532509)) (node (lf 15504007363) (lf 108863060230186) (lf 15504007363) (lf 15504007363)) (lf 3187075)) (node (node (lf 14429905047) (lf 8486466144289054965814) (lf 14429905047) (lf 14429905047)) (node (lf 125907571875973) (lf 1130500274231050272) (lf 125907571875973) (lf 125907571875973)) (lf 2007219) (lf 7379472334386467536924)) (node (node (lf 2214846493) (lf 16107044970) (lf 2214846493) (lf 2214846493)) (node (lf 1495239061920104516) (lf 138001460740158) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3252619) (lf 9371972895929856196636)) (node (node (lf 3020201997) (lf 112157300310092) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151174) (lf 82473304375316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211591) (lf 136347495776296)))) (node (node (node (node (lf 548875) (lf 116559775957036) (lf 548875) (lf 548875)) (node (lf 62126769446953) (lf 1026938369496268886) (lf 62126769446953) (lf 62126769446953)) (node (lf 136903762043093) (lf 104463671476246) (lf 136903762043093) (lf 136903762043093)) (lf 3359063)) (node (node (lf 1140957193) (lf 1035940071326974004) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 1130491477332590612) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 1507422) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 327687)) (node (node (lf 972865490509791368) (lf 117661166649416) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117661167575234) (lf 1103489671985922086) (lf 117661167575234) (lf 117661167575234)) (lf 8523800679) (lf 1116978477548339228)) (node (node (lf 29139809902627) (lf 8486457142587358347328) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 16845094992) (lf 7449862223) (lf 7449862223)) (lf 3326223) (lf 112155286732840))) (node (node (node (lf 4630585349) (lf 8855473077860397006892) (lf 4630585349) (lf 4630585349)) (node (lf 100067571941522) (lf 1035953265735155812) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832803997) (lf 104464342564896) (lf 14832803997) (lf 14832803997)) (lf 3424613)) (node (node (lf 12013707411) (lf 131948912263220) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 1130496975025029142) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833871) (lf 13153992772) (lf 61030076833871) (lf 61030076833871)) (lf 737287)) (node (node (lf 18143888236557) (lf 139651667968076) (lf 18143888236557) (lf 18143888236557)) (node (lf 12101460473106039095364) (lf 138000118562858) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2039929) (lf 125354795368476)) (node (node (lf 56628540153895) (lf 918844281186779208) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107586579) (lf 6493974564656153624584) (lf 6107586579) (lf 6107586579)) (lf 3195173) (lf 868392))) (node (node (node (lf 73735) (lf 13690830900) (lf 73735) (lf 73735)) (node (lf 9076653869361651925158) (lf 1130488177992351752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520355442768) (lf 111061680865316) (lf 193520355442768) (lf 193520355442768)) (lf 3482023)) (node (node (lf 10537312389) (lf 131953610063926) (lf 10537312389) (lf 10537312389)) (node (lf 55530505150469) (lf 1130507970409906202) (lf 55530505150469) (lf 55530505150469)) (node (lf 16175186096) (lf 130856380121176) (lf 16175186096) (lf 16175186096)) (lf 774704900767809564)) (node (node (lf 990879889489035404) (lf 868442) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291179273090748661770) (lf 138001461477438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1720444884563640414) (lf 8855337961075482624028)) (node (node (lf 1342096881098178570) (lf 9371981927318366765128) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 119311307415701) (lf 9127575560) (lf 119311307415701) (lf 119311307415701)) (lf 3391797) (lf 1080976068271767592))) (node (node (node (lf 42334217805837) (lf 1035933474257109044) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 1130485979237498892) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 12349472816) (lf 195719848542244) (lf 195719848542244)) (lf 3383707)) (node (node (lf 12416376981) (lf 9371981917422762115126) (lf 12416376981) (lf 12416376981)) (node (lf 125908377182341) (lf 137999447359520) (lf 125908377182341) (lf 125908377182341)) (lf 2023603) (lf 774704903854850076)) (node (node (lf 10625612834976808796176) (lf 139654083887216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112713566560397) (lf 134703328395332) (lf 112713566560397) (lf 112713566560397)) (lf 3350935) (lf 1080949679992946716)) (node (node (lf 96768634470564) (lf 9371981929517390020684) (lf 96768634470564) (lf 96768634470564)) (node (lf 972895731106496662) (lf 93468420816916) (lf 972895731106496662) (lf 972895731106496662)) (lf 3342663) (lf 11543150636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126455380754476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124835161333661712) (lf 9371981935014948159574) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16711885015) (lf 10066984982) (lf 16711885015) (lf 16711885015)) (lf 3440987)) (node (node (lf 2214731785) (lf 116554273030196) (lf 2214731785) (lf 2214731785)) (node (lf 869299194036617376) (lf 1130500273425743892) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030076801067) (lf 7969885257028256448574) (lf 61030076801067) (lf 61030076801067)) (lf 105557411659783)) (node (node (lf 1269787) (lf 13422641224) (lf 1269787) (lf 1269787)) (node (lf 126458200121538) (lf 134701315129382) (lf 126458200121538) (lf 126458200121538)) (lf 7986798647) (lf 7527091322972686172188)) (node (node (lf 55528894308389) (lf 9150548936441364922432) (lf 55528894308389) (lf 55528894308389)) (node (lf 62127843418185) (lf 134704670687320) (lf 62127843418185) (lf 62127843418185)) (lf 3162391) (lf 125351036878888))) (node (node (node (lf 4630683653) (lf 12214255668) (lf 4630683653) (lf 4630683653)) (node (lf 1387137825643986964) (lf 1144039658134257764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087631) (lf 118757993938976) (lf 6376087631) (lf 6376087631)) (lf 3424615)) (node (node (lf 14161207443) (lf 1080990361923141684) (lf 14161207443) (lf 14161207443)) (node (lf 15235342531) (lf 1130514567211335702) (lf 15235342531) (lf 15235342531)) (node (lf 13503584177088541540430) (lf 13288210502) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 868359)) (node (node (lf 2214830101) (lf 14227947604) (lf 2214830101) (lf 2214830101)) (node (lf 119310502125705) (lf 1130507971886301232) (lf 119310502125705) (lf 119310502125705)) (lf 25233924184) (lf 136349911810076)) (node (node (lf 10847144912192639614982) (lf 954873079279550536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430134467) (lf 828753600028393480) (lf 14430134467) (lf 14430134467)) (lf 3227943) (lf 900825483422728232))) (node (node (node (lf 1122313) (lf 15301640244) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 1130496974085505032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 7969786164642314584102) (lf 6913040483) (lf 6913040483)) (lf 3424627)) (node (node (lf 954848892909928580) (lf 8412580088802280210486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571876035) (lf 137999044706330) (lf 125907571876035) (lf 125907571876035)) (lf 974931) (lf 918820090991149084)) (node (node (lf 6375612447) (lf 15301689444) (lf 6375612447) (lf 6375612447)) (node (lf 1671371) (lf 2007224) (lf 1671371) (lf 1671371)) (lf 140204511772910) (lf 8486457122796149047324)) (node (node (lf 11544125602) (lf 9372026963314640552008) (lf 11544125602) (lf 11544125602)) (node (lf 9003002017000365523092) (lf 91268860657676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3424567) (lf 1117009263874179112))) (node (node (node (lf 95118293049477) (lf 1144019866924613684) (lf 95118293049477) (lf 95118293049477)) (node (lf 1432213955031851038) (lf 1130494775330652172) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 134155788370116) (lf 118759067680816) (lf 134155788370116) (lf 134155788370116)) (lf 3506559)) (node (node (lf 12416376969) (lf 112163071557696) (lf 12416376969) (lf 12416376969)) (node (lf 8412670170696942895236) (lf 137999447474208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1859795) (lf 819740897712701468)) (node (node (lf 2885984291) (lf 7896107289032050409536) (lf 2885984291) (lf 2885984291)) (node (lf 120960038027404) (lf 1130514570432561222) (lf 120960038027404) (lf 120960038027404)) (lf 3178761) (lf 900814488306286632)) (node (node (lf 1450155) (lf 8855401042256591503444) (lf 1450155) (lf 1450155)) (node (lf 1108003719927611542) (lf 108861583835156) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195211) (lf 954857684640104492)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 132504104607917) (lf 9372062999808240975958) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885001) (lf 12349292570) (lf 16711885001) (lf 16711885001)) (lf 3342687)) (node (node (lf 5436088337) (lf 1144030862041055284) (lf 5436088337) (lf 5436088337)) (node (lf 106115221553312) (lf 137998642167828) (lf 106115221553312) (lf 106115221553312)) (node (lf 1630361895557480490) (lf 972881979022901310) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12214255627)) (node (node (lf 10404368998033204142090) (lf 116561923440716) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 40136939708425) (lf 16845684774) (lf 40136939708425) (lf 40136939708425)) (lf 16712130775) (lf 819740901202378780)) (node (node (lf 125905692565667) (lf 1144019866924826688) (lf 125905692565667) (lf 125905692565667)) (node (lf 101553901283135817486237712) (lf 2007134) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293463) (lf 12885426216))) (node (node (node (lf 11074084997) (lf 954863182198259764) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578646) (lf 9150666050922397696102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523604047) (lf 7969741127546529169444) (lf 8523604047) (lf 8523604047)) (lf 3441003)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (node (lf 1613893) (lf 16845553686) (lf 1613893) (lf 1613893)) (node (lf 139654084813030) (lf 13556645962) (lf 139654084813030) (lf 139654084813030)) (lf 900825483422728199)) (node (node (lf 86322065875085) (lf 14362034262) (lf 86322065875085) (lf 86322065875085)) (node (lf 110514207752328) (lf 1130514568956166192) (lf 110514207752328) (lf 110514207752328)) (lf 1121531563521802424) (lf 864776896402423836)) (node (node (lf 26940786663461) (lf 963880277460566088) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933972254741) (lf 7969786148149640167432) (lf 48933972254741) (lf 48933972254741)) (lf 3162411) (lf 105560230330408))) (node (node (node (lf 79791760605864921497911300) (lf 16643981364) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16711688377) (lf 1130507969201946632) (lf 16711688377) (lf 16711688377)) (node (lf 6913024035) (lf 11140726822) (lf 6913024035) (lf 6913024035)) (lf 3424633)) (node (node (lf 10256777044238822162438) (lf 8855355989767643299894) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111747322053) (lf 1130534358689366042) (lf 117111747322053) (lf 117111747322053)) (lf 1666396739890462770) (lf 774704901304713244)) (node (node (lf 4228112407) (lf 15435907174) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 1130512370872401982) (lf 44535388921925) (lf 44535388921925)) (lf 3187075) (lf 963856088204754972)) (node (node (lf 26941055131661) (lf 8855392030659290234956) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 101164465651724) (lf 52232775720983) (lf 52232775720983)) (lf 3350935) (lf 139646433181736))) (node (node (node (lf 112160656171140) (lf 109957203165236) (lf 112160656171140) (lf 112160656171140)) (node (lf 140200686117047) (lf 1130507969470382092) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 13154844740) (lf 1892455) (lf 1892455)) (lf 10469212167)) (node (node (lf 12416458901) (lf 125357211287616) (lf 12416458901) (lf 12416458901)) (node (lf 56630687899719) (lf 1130496975964553252) (lf 56630687899719) (lf 56630687899719)) (lf 2040053) (lf 918820090991247388)) (node (node (lf 12013838499) (lf 8855337980866691924032) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 1130534361642156102) (lf 5436465223) (lf 5436465223)) (lf 3178765) (lf 94565113888808)) (node (node (lf 1400999) (lf 1035944469642133588) (lf 1400999) (lf 1400999)) (node (lf 66526426882133) (lf 87970996813846) (lf 66526426882133) (lf 66526426882133)) (lf 3457357) (lf 1116987273641361452))))) (node (node (node (node (node (lf 548869) (lf 105564659515436) (lf 548869) (lf 548869)) (node (lf 1958079) (lf 9150666041026793046100) (lf 1958079) (lf 1958079)) (node (lf 66526426865737) (lf 7305766419586253045782) (lf 66526426865737) (lf 66526426865737)) (lf 3424597)) (node (node (lf 253963) (lf 954875276826345524) (lf 253963) (lf 253963)) (node (lf 4362592289) (lf 1130534357749841932) (lf 4362592289) (lf 4362592289)) (node (lf 131407143297191) (lf 12348801104) (lf 131407143297191) (lf 131407143297191)) (lf 94560953106443)) (node (node (lf 14564139169) (lf 139650862661696) (lf 14564139169) (lf 14564139169)) (node (lf 98531217821735768159698950) (lf 1130500274633703462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 1035913683047710748)) (node (node (lf 15235113123) (lf 8855355995265201438784) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 16845979722) (lf 7449731147) (lf 7449731147)) (lf 3244303) (lf 426024))) (node (node (node (lf 872488965) (lf 9150611975841031946284) (lf 872488965) (lf 872488965)) (node (lf 3691405331) (lf 131948912394330) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224209946) (lf 855771895499833376) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3514795)) (node (node (lf 1812127763) (lf 1117010363385823284) (lf 1812127763) (lf 1812127763)) (node (lf 5570617411) (lf 1130491477466808342) (lf 5570617411) (lf 5570617411)) (node (lf 69826572574823) (lf 12751454270) (lf 69826572574823) (lf 69826572574823)) (lf 14227767307)) (node (node (lf 1269906) (lf 13691076684) (lf 1269906) (lf 1269906)) (node (lf 44535120437257) (lf 1130512369530224682) (lf 44535120437257) (lf 44535120437257)) (lf 16577781975) (lf 116558702215196)) (node (node (lf 125355869642884) (lf 1116998268758081600) (lf 125355869642884) (lf 125355869642884)) (node (lf 5704933395) (lf 630578719991365640) (lf 5704933395) (lf 5704933395)) (lf 3211553) (lf 737320))) (node (node (node (lf 11074183301) (lf 1144014369366392884) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 1130480481410842632) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376071201) (lf 855785095276511268) (lf 6376071201) (lf 6376071201)) (lf 3408241)) (node (node (lf 10537312403) (lf 125356540198966) (lf 10537312403) (lf 10537312403)) (node (lf 55530505183301) (lf 1130496975293464602) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317723467824) (lf 770128) (lf 202317723467824) (lf 202317723467824)) (lf 1035945568885194763)) (node (node (lf 990879889489084564) (lf 136353804124246) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979639883) (lf 16845766704) (lf 58829979639883) (lf 58829979639883)) (lf 16779215068) (lf 9371810766343270563868)) (node (node (lf 1333088032240467976) (lf 1144024264971337800) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307530437) (lf 108860778528776) (lf 119311307530437) (lf 119311307530437)) (lf 3211569) (lf 954875276826345512))) (node (node (node (lf 352267) (lf 963875879145439284) (lf 352267) (lf 352267)) (node (lf 434221) (lf 16442785800) (lf 434221) (lf 434221)) (node (lf 15504007331) (lf 111062083518506) (lf 15504007331) (lf 15504007331)) (lf 3219847)) (node (node (lf 118209782145171) (lf 9371909859828724056118) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377247941) (lf 1130507970812559392) (lf 125908377247941) (lf 125908377247941)) (lf 2056439) (lf 7527046286976412385308)) (node (node (lf 2214830097) (lf 16643981418) (lf 2214830097) (lf 2214830097)) (node (lf 1495239061920104460) (lf 16443228222) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260675) (lf 1035913683316555804)) (node (node (lf 95119232770189) (lf 1080976068271882316) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 6051225691885624573972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227975) (lf 139646433312808)))) (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (node (lf 62125695639569) (lf 1080981565830021206) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564384981) (lf 107762206408726) (lf 14564384981) (lf 14564384981)) (lf 3424599)) (node (node (lf 2214731789) (lf 1080976068271767604) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389089) (lf 1130493676355878932) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 130854232637534) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 112155286634503)) (node (node (lf 972878685320429716) (lf 13422510152) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 126457260597442) (lf 1130511269750145062) (lf 126457260597442) (lf 126457260597442)) (lf 8523800663) (lf 1144000075715215388)) (node (node (lf 55528088969251) (lf 8855392024062220468288) (lf 55528088969251) (lf 55528088969251)) (node (lf 62127843434569) (lf 2007120) (lf 62127843434569) (lf 62127843434569)) (lf 3195157) (lf 116553870114856))) (node (node (node (lf 1409392645) (lf 9371981911925203976236) (lf 1409392645) (lf 1409392645)) (node (lf 3557187621) (lf 8855473108646722584676) (lf 3557187621) (lf 3557187621)) (node (lf 14832738461) (lf 107762877497376) (lf 14832738461) (lf 14832738461)) (lf 3457381)) (node (node (lf 14161191059) (lf 139646433181748) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 1130500273559961622) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324303) (lf 118760409858116) (lf 69826438324303) (lf 69826438324303)) (lf 737291)) (node (node (lf 2214830107) (lf 117661971955796) (lf 2214830107) (lf 2214830107)) (node (lf 12101460473106039078920) (lf 16443064362) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 206716307161176) (lf 126454307012636)) (node (node (lf 10846928731713944436742) (lf 918844282260521032) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14430150867) (lf 828752500516749320) (lf 14430150867) (lf 14430150867)) (lf 3227941) (lf 16107044904))) (node (node (node (lf 188423) (lf 14227767348) (lf 188423) (lf 188423)) (node (lf 9076653869361651925142) (lf 1130491476527284232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520355442720) (lf 130852890460196) (lf 193520355442720) (lf 193520355442720)) (lf 3506545)) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (node (lf 97926090784102505085681668) (lf 1130511268944838682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175186096) (lf 15972810846) (lf 16175186096) (lf 16175186096)) (lf 85765396955164)) (node (node (lf 2214846491) (lf 16107044954) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 138002266783818) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884563640382) (lf 8486421093999130017820)) (node (node (lf 10994736873683535806474) (lf 1080973869248757832) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9003002018649834406084) (lf 130851011411976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3473717) (lf 1117004865827602472))) (node (node (node (lf 80999653353768227677749252) (lf 105560230330420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 69823350956087) (lf 1130491476795719692) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 108863462883376) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408255)) (node (node (lf 10805764233) (lf 1144014369366818870) (lf 10805764233) (lf 10805764233)) (node (lf 8412670172896167502018) (lf 1103500666699710496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056419) (lf 8486276978811053899804)) (node (node (lf 12953329821) (lf 139654620758136) (lf 12953329821) (lf 12953329821)) (node (lf 121509793800333) (lf 138001863278660) (lf 121509793800333) (lf 121509793800333)) (lf 3482023) (lf 1144000075715657756)) (node (node (lf 96768634470540) (lf 1144026463994724428) (lf 96768634470540) (lf 96768634470540)) (node (lf 1108004270019068054) (lf 96766955749396) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3408201) (lf 864785690750517292)))) (node (node (node (node (lf 1204357) (lf 11543593004) (lf 1204357) (lf 1204357)) (node (lf 11216124835161333628944) (lf 1080981565830152278) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 136903762026697) (lf 118757322850326) (lf 136903762026697) (lf 136903762026697)) (lf 3473755)) (node (node (lf 3288473609) (lf 1035944469373550644) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272048) (lf 1130507970007253012) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076604459) (lf 891817186132803646) (lf 61030076604459) (lf 61030076604459)) (lf 112155286732807)) (node (node (lf 50029725442067) (lf 131954818023496) (lf 50029725442067) (lf 50029725442067)) (node (lf 1646665) (lf 137999850012710) (lf 1646665) (lf 1646665)) (lf 7986667575) (lf 7822239228152575868956)) (node (node (lf 55528894341157) (lf 1026926274868363328) (lf 55528894341157) (lf 55528894341157)) (node (lf 7583965261) (lf 16443441240) (lf 7583965261) (lf 7583965261)) (lf 3211543) (lf 131948911951912))) (node (node (node (lf 4630814725) (lf 864791188308672564) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 9372026978707803340900) (lf 1499191) (lf 1499191)) (node (lf 8523604059) (lf 10738188320) (lf 8523604059) (lf 8523604059)) (lf 3457383)) (node (node (lf 14161240211) (lf 1144040757645852724) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1130522263792844822) (lf 14161633475) (lf 14161633475)) (node (lf 140203907735783) (lf 118760544075846) (lf 140203907735783) (lf 140203907735783)) (lf 16107044871)) (node (node (lf 2214830093) (lf 131955623329876) (lf 2214830093) (lf 2214830093)) (node (lf 119310502109321) (lf 1103489672657010736) (lf 119310502109321) (lf 119310502109321)) (lf 136905708437720) (lf 139648446742556)) (node (node (lf 127005875298467) (lf 8855392028460266979400) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134419) (lf 7969741112153366380552) (lf 14430134419) (lf 14430134419)) (lf 3260711) (lf 918839882200645672))) (node (node (node (lf 40134925950981) (lf 15435874356) (lf 40134925950981) (lf 40134925950981)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (node (lf 7181475939) (lf 96768163708966) (lf 7181475939) (lf 7181475939)) (lf 3252619)) (node (node (lf 1237015) (lf 7527172402059630149686) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 1130522264061280282) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 954848888546983964)) (node (node (lf 2080595991) (lf 131956697071716) (lf 2080595991) (lf 2080595991)) (node (lf 13691871426) (lf 2056376) (lf 13691871426) (lf 13691871426)) (lf 1148555360443678910) (lf 954848890023739420)) (node (node (lf 1417261) (lf 9372062992111659581512) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 792710505600253964) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244351) (lf 1117010363385823272))) (node (node (node (lf 112710479093893) (lf 918844280247222324) (lf 112710479093893) (lf 112710479093893)) (node (lf 11732696719620923899934) (lf 1130496974353940492) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 134155788370084) (lf 12752191550) (lf 134155788370084) (lf 134155788370084)) (lf 85764591550475)) (node (node (lf 14563860617) (lf 116561118134336) (lf 14563860617) (lf 14563860617)) (node (lf 8412670172895966150788) (lf 16442982432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859763) (lf 10469408796)) (node (node (lf 2886000675) (lf 900825484630753344) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 138001997496390) (lf 990904631520952460) (lf 990904631520952460)) (lf 3211529) (lf 954857684640038952)) (node (node (lf 1450151) (lf 9150548947436481200212) (lf 1450151) (lf 1450151)) (node (lf 1777753) (lf 9932767252) (lf 1777753) (lf 1777753)) (lf 3244363) (lf 1026915279751774252)))) (node (node (node (node (lf 1597587) (lf 8412580083304722071596) (lf 1597587) (lf 1597587)) (node (lf 131954281685164) (lf 1144039658134208602) (lf 131954281685164) (lf 131954281685164)) (node (lf 1117012018962530504) (lf 6125057710773940551712) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3408225)) (node (node (lf 5436219409) (lf 117653784674356) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 16442884116) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 104459913527358) (lf 1957999) (lf 1957999)) (lf 1144014369366392839)) (node (node (lf 10404368998033136959498) (lf 117661435084876) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 48933703852103) (lf 1130534359494672422) (lf 48933703852103) (lf 48933703852103)) (lf 16712130743) (lf 9371765730346996776988)) (node (node (lf 125905692565637) (lf 1026926275271098432) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 2056286) (lf 1728595) (lf 1728595)) (lf 3326231) (lf 13422362664))) (node (node (node (lf 13221568645) (lf 963870381587218484) (lf 13221568645) (lf 13221568645)) (node (lf 11437512780695877238806) (lf 9372063008604333998182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523603999) (lf 91270471270436) (lf 8523603999) (lf 8523603999)) (lf 3457387)) (node (node (lf 46732801187861) (lf 112162400469046) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128323) (lf 1130534358420930582) (lf 46734412128323) (lf 46734412128323)) (node (lf 1974385) (lf 118760812511306) (lf 1974385) (lf 1974385)) (lf 900825483422728203)) (node (node (lf 121506572230797) (lf 125358687682646) (lf 121506572230797) (lf 121506572230797)) (node (lf 118760746303624) (lf 134701986218032) (lf 118760746303624) (lf 118760746303624)) (lf 136905573990584) (lf 8412580074508629049372)) (node (node (lf 22542605918217) (lf 9150548940839411433544) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522516036) (lf 96766150443016) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3195179) (lf 1080969471201902632))) (node (node (node (lf 9740205152083120300038) (lf 17046683700) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 136352328261814) (lf 1130512367248523272) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 11140841510) (lf 15504023779) (lf 15504023779)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 9150503894947532996662) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125907840344261) (lf 1130493677161185312) (lf 125907840344261) (lf 125907840344261)) (lf 2023669) (lf 6715389547731715719196)) (node (node (lf 6375596055) (lf 131956831289446) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 1130514569895690302) (lf 44535388921869) (lf 44535388921869)) (lf 3195139) (lf 9371909845535072895004)) (node (node (lf 3020251173) (lf 9371900864724097204300) (lf 3020251173) (lf 3020251173)) (node (lf 48934106488855) (lf 12349177868) (lf 48934106488855) (lf 48934106488855)) (lf 3195205) (lf 1117018059967332392))) (node (node (node (lf 112161729912964) (lf 1035937872303685684) (lf 112161729912964) (lf 112161729912964)) (node (lf 17114341567) (lf 1130514566540247052) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 13289062470) (lf 61029808365639) (lf 61029808365639)) (lf 10469212171)) (node (node (lf 12416360585) (lf 126456722931776) (lf 12416360585) (lf 12416360585)) (node (lf 56630687883331) (lf 1130500274499485732) (lf 56630687883331) (lf 56630687883331)) (lf 2007269) (lf 954848888547082268)) (node (node (lf 15235063971) (lf 9150485886046581620800) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 138002265931850) (lf 6376005711) (lf 6376005711)) (lf 3195149) (lf 1080958476085461032)) (node (node (lf 1564843) (lf 8855473099850629562452) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 91269531746326) (lf 5973401673) (lf 5973401673)) (lf 3490125) (lf 1144008871808237612))))))
set_option maxRecDepth 524288 in
private def p21375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33fc67e4157949629840ab8359149a03f600f812681db2e9402881ff01da15940d581cf0382085408180fd14962954524806702ee028c06c859b0c8235ac0da4215839e07045d281a903fe359c10a8a551b02158210ac1cf037a359c0d58565174a03b402881ff01fe085457e8aa9151e019c0bb80a3095b15a40da421583fe085403380631a9a29da10acd6703562e94076805103fe08545568d8701b2166c320858901160e1c1c5855c842b00f42a180ff1ace06ac2b28ba501da01440bb8d4d0342053400e8125036a19042cd8abd01b2029c0518a8a836b01442c485b7011612c40da41cf8aca2e940d4805109de139c6b1877d0d0e124425184af19fe34ec25688310136040c0e741ab8aca2e940d484ef09ce150411b8283050a0a3c0d58d630efa1a1c34284911062026c67f81cf892e2ba20d5c541046e0a0c147828503fe06f40d587e7166201440338215094612a40e7808b1aa616fa10ac06700a235cc10a84af0b8a073c33285bc8fcf02446d9809b14de353456f45658a822072095c12b14e229da2b0c051174a019c04585870aca16d42c285610b7e05dc2a084ef09ce073c24b8a6114be33fc2408491105e06d425182371ae60a14141455d965233fc593421780a2022c2c385650b6a160c2ae85c50a82363c6a0847d046e359414187e7050a129c10b4a8d8cae16d22d8c0970122291a256c0971062125c5304245837a0704528412b83c6077457e40ed8a8209146a18283050a07fc07680f51b6503b669f8d6d095a2b8c69f8ac701ea03b407c8a55152604ac6d785a90af3195c2bc44ad9a7e16c407a80ed149a12b45458d491b5d16c607a80ed01f212b42ae85750b4a04ac5278daf151904ae0b6812b1536111c54e44ad80a215042c185b101160e1c1c58a5f0382363c25684b10fcd297e5308cff14bd36be02881c11b5d370e1018b1c9b8304a40b64dbf962633fc5884dbd87022c5a06fc04f011635e406f4dbb8206294a6dcc3e3163136de04f808a9b6b33fc5bb4db38136025c527483183fe026c04b8ae3020629522e3c1ff024e02ac5498123025201442a0828f02760a0c53b8237005e01bc2be857f0aba15842d885c70366084c25084a7106136c60a88157158129c60ec8a709b5f00a402c4dad962612045ba4dab8cce15fa69dcd3b042536a65628ad3090233fc5684d4789ba351c3144da7808601ea6cecd9d1b4535de6bb85b49b4b128c5124cfd962629846c7809719f9368e01c807a8ed7128c3b54da18a82258c6cfc4a312b936762a180ef01d6051a6cdc543007200ec0a54d99905e35c6251882c8bd70e1c1c58b748adb17b4045856d0b1915ae2d885b90aba15ac2ba85eb1ae1365e2b28d958b0e022a6c9c08b0b06161c2ae85650aea179c6b8cd7100b9364632b85e69b1f05dc0d84d8d82762b926c5cb3d19fe2cea6c4ccff16f1361e05080a7024e2b1a6c2cad119fe2b4a6c1c059000603626b9cd7301151a162a0877d0f061a142578d3c9b030e045314d7f8cce171a6becd79011535d66ba808a9af7195c2cc4d798b3235de32b85869aeb15a42c44d738b1608542e5c56b0b9535c600383029adf125c55a4d6d80ca019c5634d6b813e025c5314d69958e055c5564d35828234d22cac6650b2934e602c808b1a7215d26b3c09b013e2bb26b2c5410f6612ac3d54d638a821df43c184ab0ef535862a0828d04860a0a69bcd3715f115a62b4859b01b1357e6a485b09abb055c06c4d5b8406094209dc13b0245356633285b09aaf07fc0f745e38cca178a6aac37d00a6056c04585870aca179c21983009aa7199c2c24d518136353e0b6808b1a7216926a6c0430a86068403d801d01fe049c0a34d4b81b201642ca8d498cca15d22c7c6670b1d351e33686509a8b040c535463b8cde069e334863a834716e4045856b0b1500660d18019034d350e2a08245051e0a0a6a0c177035d34fe05881269a7b084469dc08b0b8a34e633285829a6f02745c94d35808201ea699c389070a34c65be8cff1711192e33984c50adf15bc3254d2f8a0a15cc2a74d2d803600840d04d2b8a8613c427082e1079d33962828ce49a5310241cc8d049a4f140416e842b079d060e0c0818309f5105e27e84170a6d15c61e0860b0a6615c433145738ae619aa692c0e504a1348e283852e9a4314142a845cd8cd217322b9c5730cb214ca289c51305fa0f9268fc5050a6534760bf80229a3714442a845d38cda174a68cc44d0c0a19a430f4d17819e051a68ac501075e103c21680cf07a11fde13087f69a270e8c1e04d118a3a343e20a8d0a8cab195426e46078cbe181a686c5410a32155a685c4fd0a6d1836336860c9a13086c14d4d078a9a130c335866d0c893416297844d0c43197432f862088eb13fc23a4d0387f634061d083be86a30ac41a84cff85620d6267ec2130b6219942e24cfb8a82151a67cc31f178d33de2f48cf58c82166a0bfc17d02fe13ea679c5370a36147418a4cf189d213d41f7453d8a3614f229fc4fd0a7d0fce2a0896887db0fcc27583ec99df29842108a6499db10bc2a34ceb8a6211b4674c65b0c5719a43154ce7868a10a2672c5310a9e1964671c66d0cd5338627a84eb091e08142454cdf880210144fa4cdd881214d266dc50b0a6533661d883b30045335e2198cd58752108a669c401081225d2668c1ad0389) (ReplayFast.packedGroup 6 0x33fc277849106b20aac699815b00ca013404585830cca15d46fc854b0a8213344b48963094225b26fcc04d163e2df45a48b73038200b418e805c9be715e46f98b329beb009c0394df38a9615e42738b7719fe13bc24885411bb22c1424089629bd703c41264dd1971213bc27385411be52dde2bc8421171234cc0ad8065009a2dfc04c808b0b1219042ec8dd116522ddc5af820303f22c4c59e82178382085a5bbc42116fe2e242a0854b16ee07dc6f54b7788422ddc5c44df3892236b44b14dd196fe2e242a081ff03ea2d7c2668b3d0a9637426f5c4cd167a3746260896c9b2f37cc5bf4b7782b6152c13c84211626374411c8ae91bc203c45a74b6f897a12fc0ed8d3a8af315e45cf4b3986f601341528b3896d7013459cc32106052c3e02683891b2e2c3a53dc097011a29ea587c04d0bce16d4181831d161e2ce40bb81c1036115e610281fb0842056c032804d0a8237ac6fa8cff06aa0d641ad829f055637e423e84bd097e2dac58b8b4116ee2dbc0e08097071200b418e857901152dae0ad8065009a02641bf8d5501162dac2c183270cca18041ce4df982b601946fc8b1716822ddc5b781c1012e0e246c9c31d1b2537e60ad8065009a02641bf8d5516222cec0bb8df78382068a6fac04d0a822dfc59e8b1301320dfc0bb81c10116068c2c1847d0cca12f42e284bf03b6084a6f5c201084237aa6f9c44915d137c60268def864210cc1824ded8006016a6f5c55d084237ac1ac829f1aaa08045954d5580ca02641908d549bd7080459445798b0e15e402e4de997420f8c55f4de781322e426f2cabf014e047a6f1c00700b516362c6808a9bc32ae42108ab49bbf2e842108d309bbb0dec5c94ddb96ba2d9467f842116bd37662ae842116591f9e6b6854112a6047c05387e69baf2cac571844916591586121856115b90d2624b834e83a7112456a41d1892e074c0e8800f04d60462009c0110026047c1a481d29b2701346c945eb8bd62df41c18b889bab160c0454d85870a0e246c24d899b122e0a6c1c4811b05374e2408b169ba3152c14382748347068c0d84dcf892e2532329c6690ca613726e6c541118a09bc4a94dcb83822d1a6e4c04d037e00ac02c4dc788422c626e2cae708922d82548c027005229d409e8a909b070c741814d4b809a167430d85b9035e003c0028d4a8b3b01342bd859d1b0534ce1c68d329aef35dc0d94db18c8217626d3c38501151a161c2837f07121a126c3cb3504722aba2e1c61b0b85168e0ac80650b45178632b85e09b0305ec0f745ed8bba17b22d1c2730232176c30d85a29ad7010c0f3817b034135a60fd84c89acf15e42c04d65875210cc2124cef87460efa57ec0670399090e1f98adb04862bf402a8cef04ae3536480826110b116ee2dd8ade95ff18143304afd9a7e13cc273813b14be09540fe81f703dd16ee330864d0b76071257dc1ff03f207b2121cd4d15b60fcc3d680551aca2bec67782430cd62bf469f84f309ce095440b81f703b62bfa580c1270156053257dcadb1a7e35346b2866b0f5a0fcc27984e702762c041218255102e04ac0fb8afe848707e41218aff03822bea6b2cadb1aca171c0d04d65802e049a6a6cd651a9a21626b2c7ad1aca064442c4d6595b6062c09d88171ac707cc6a9c1f503e135361f98adb00aa33bc12b8cfd84c22402677cd3f039e042a56bc1e91b4d2af60fc8ac88fcf2ae42a58abe8c0b19342dd45b7802e00e40a6812487e716dc69f8605129a0fcc21b8ab88c27099c40b460591960fcc288894d19fa1f9c480826d0c0a2af412e896715ae048c677893507461014299865b0cd2184c6a4c437084933be1f9894d0a86138427883d11a2a0fdc4a185330752110432d8ab308492b5e67e87e7120209b430288cb157a2b5c14d823903ee2b1256bc25d12ce150c27084f102de041c09183d119de2b5a55ecacb157a0a62302ccfd0fce2404302896704ba073c565460591960fcc2888605080a352449a460581762534299865b0cd218146a48d13126935260678d4390b209a43984d218c42113a67eccfd129a0fcc21b8b6499fb232c3d68207040613bc2738dc3035a12344ae45b7929a16dc1f94cef880a24d256fc5050a612af60b78122956719a43094a9b889e1884299465d8cbe1972547c58b011529c65668d3f1565297e0fc8d56906319a430247e78fce0fca417c4c112c91f9e13788ca8d0f143c21c85508d0b36d45af466b83aa171e00e81268b7b05c40ea45b7886e2b622b4c027005229f454b813d815604f409245658cda19ac6904561958e125c5694087810e2d5a258ccef149908560e18afa839f02ac09340879b86021c0d5849f04da206c2a08ce5103906ae2a0825d01db096c1414087810e040c10480ed010e06ac69f8817174a06a40ff84ef09ce055c24b8565094612ac0da8cff0922133441641b595d2054455a41ab820603d40e74087810e1df40e08a68810f03b45d281a900a207fc27784e70a82021c0ab8497036a073c093801d002e068412281aa839f36c4552814f154d06d65d281ff01da021c0ab84971a7e06d40ad814f15e906d60d484ef09ce293456981c119fe12446b1415795c6053c0a88ac71a7e2ab2043c0ed010e02145d281ff1a86055c6b48a550382171a0abc1a900a213bc2738541092e055c0e081ab9ac61e0c23e84910946)) (q (ReplayFast.packedGroup 6 0x5dc11c84ad11d912ce599848116090fa62a08b33160a2ab42a5823911d9074e56c81d315810bfe0018ada84f3178c2ba411f82ba058455c8d3f15b1020e02680690ada2ce2001c003012e02645a081f90105046e0788254810709e4001809901062d845c98b771719020e0018099012e07ec5a04013967a0e145a140079b9a23ea001c00700060bfc13c854112a625342668d771725001e1028006801f07540eb8d3a800f001c00182791a962c5a001c55d05fe09e400784cd00062e9400384c10fb207046e1400785fe2d1a001c2ff001e13345b48279023e004c0ad800f023e0bfc2668b6904f201940268003174a2c2c32184c11b96070423e8d3b0346075c2de4003801e047c17f84cd04f2000c260894e8007003c032804d0116160c332857504f22da417f84cd023e12d46988b1f0382000c02e831706560c9c5cd8b7305520c341ec83e909662afa001c065009a022c2c286670bea168413c8025000e000c00280270696046c2c58a8706b604a40eb8082802707f432181590025190e5d28b5d164a130467f8d9280270194026808b0b0a199c2fa85bf0b42160c332857503fa004a2c5c065009a022c2c386570b6a09e40e08d3d035e08dc6e6401385fe003c2668b6904f22de42c58d311666004c6bc894f072a0d2a2c5c5410982152c51544b589de139c5be84911b95047e17f800f099a2da413c8541166a2cec5a48cff167a2d0c2a5811f02b20194026808b0b16186c32185850cce17d42c186650aea09e42a584b507320e5c587834a823f28a42508a2a801f081c102815b05fe1344032804d16d2369404585850cce17d42df85a10b0619942ba82ff04f2150425e8db51b06047c4a78011001e0e54588834b1b7d36d61008b309b4b0bfc0328541166a0564100820516422c1c0bb8b111aab134425e4b6985fe09e427784e70a820bec6da84cd16d2080c5d284911b96355458384811b4a28826e5c4c11aa936d61038b6982b62da26c9cb5f092e289a6c1c27900ca013408f894f0006003c02e820b039935de251894e9ac32d0c1f18aae9aab15045158a270956288a6a5c1c10f4d0bfe0fb82fe96f32de45968ba119fe373c5c147e78a821f9c6b04b9187c6036a5bbc5410fcd2da6032804d0116161433385a10b0619942ba832104f2352a0adc15902b62d922aec37d0ab90bfe0fc82fe944b35dc04542ff85fe2e422f2c5e50cce17d21a4c04d0642355217fc2ff0aba0d245b4455d86fe0dec6c4434985fe09e40fd8a2519fe01940ac804d0116161433385f504f215046c1832b16ee15744a9834902b2019413c85850cce16846b08de501e62e6a2aec5850cce17d413c80650ab92dde0328159009a022c2c286670b4209e45bb4d838b0a199c2d085830cca15d40ac8d7984f201940268d4b9bda047a1a4c34916d7152c5c1455d87260d2c0fa855c944b15045bc8b7d0fcf152c4a942ff84f2019402684ef09ce150417d837d064207ec24882ff16ca2c2c5d2815b0902022c51285870cae179c21c8d5485ff07ec190837d04f2019408a804d09e6139c0ac808b0b0a161c33386570b42179c6aa83d91a960bfc1ac801f03ea1f9c6f580e885ff161c32b85e70b0a199c2fa84e705f613bc248837d04f2019417f8b6b174a36b4240834903ea2c1217fc541054a0bfc5c18b890a9628926a5c1fb0b0e195c2f385830cca15d46b0832106fa2c3c5b584811a9535865d0844915f1355617d8301060a0a7c15283591b5a2e226a5cb1908922b825bbc011023d2d6e0458d7901b507462d085bf03a12d461c082051a612c46026847d1b96068a259c15900ca12ca587c04d1bc507460ac806503a106660cc8261042118060e085798472352a259c0a70472037a1cecb19174213bc2738b79092212044ae4279973e15e45bb8279161e0e7404c820316c10e762bc8b7704f22c3c5d28d3302b60194026808b0b06161c2c586650cae186c30085e70c862c441018b351bb62d8421b84c1073a12ca588c5791a6601940ad8b7704f22c3c5d2804d0116161c32b85e70b0619943008b1119fe150421b89691be60e7602683211be212841ce4b1196c235845a8439d873a10cc1ad8301053e0d5a587c15b00ca07dc6fd81f71a6601340458b110b0e16242a586570c82179c2ec827516b615042668b0f16812d6e2a0896919fe34cc02684cd12da12842608def16752c46699804d0116162432085d90a822d2421b84cd04ea2c3e4b6820d0f6509e65bb857904f22c3c04b809916c207e45a04b0f8af22ddc6aa8279174a0d64155829f19fe34cc0ad8065009a022c2c386570bce2d6c0fc8b11161e12046e14b5b8af22e940268ddb1616360c5ad427986b20aac14f84e719fe13bc2488d3302b60194026854104f2022c04c8db51726152c6e9896284f3139c277849102b615042c486410bb2364c2a5827912c61ecc0d68b1c9b27162432085d90b0e195c2f384e709de1244699804d163e2df45b98d93063a11041804b11974a2d745888217167537ce0fc8b5c9b2715044b18279035a1eca6aacdf31aaa07f41018b249aab15e46f98ba516ee34cc0ad80651aaa07fc0fa83591bb62c2c59a82ab0902025c0e08d9316b535566ec8b7706b20a7c6aa4df396ee0d6414f8df303fa37646aacd55165537ce6f981f51bf237ee04b8099168137e62bc84e716ee) (q (ReplayFast.packedGroup 6 0x2dac6e840878a82021c24b89690a960e72043cba10842021a044c7e71725021e5bb8ba4810b000c5308a6b092e12c44a64083813a2e32007c00314aa03bc6eb4005969e10845a94003800a080c04380df000a000c00781ff158d003e041800315922b140e0808719fe2b441a1800f011202140268213174a36a46c7856b06422b52043c00503fe06cc0938017003a34fc04180050006090c1098ba505fe03f409d8d57010e068409541578c82164a07ec00f0006090c0ab84970369003e0078005040603f210ac16f053903f600280fd042a07e42f34215812e00140018abc81fb00140ff80fd0106000c121854104262e9417f8dbd095e07043d94213840e001207ec00503fe03f40338069165103f60018243010600140d981ff040e0bfc5d2804d0116160c332857501fa125c10b8b12836700140ff82070ac1020e0fc8005800600145668127003e0a7c00180050486020c58581fd164a125c1028ba4810701a4001800514e22b3409380ab152e048c09480830bce15a459a8daf0aee199c2bf81b302a22b9c5b0813b14fa0d7c03841b38106001459a8003159a049c0558a970bce36bc2ba86650b0601a4026808b070a2d920d1c43314350016007800481bf049c009c01f06b1003e0018359003e049c56d40058006090c009800503fa158469f85bd002600140fe8561024e02ac050801f0106179c69f80df009a068c5ba8ab515322ca40148067001e022c5a88b7e801f01342c185870cca195c2ba8599001d068e009800503fa158409380ab0142007c04185e71a7e037c02680690346016404541a38006090c0fe83e9009a160c2c386650cae15d42cc8ba5092e2c9c5498029001f016c06d831707b20c32002c003023e020c00980df001e179c69f80050c02362a002c0130106037c0078d3f09e6139c12a8349000a01661c38ddc800b19ac0eb8069024e028409181290bce34fc026808b0b06161c33286570afa15d42cc85e307ea0014548806f14ea01640f38214800b01a4026808b0b0e195c2da85830cca17142be81d70006090c0e082131a7a12846e681a303660d140028173047201cc55481e714d90fd60268aaf0aba2c1a1a4c4b51749003e0018add0ac22b245698ad1158a01a41c3811f0382025c0018243009a022c2c185870cca195c2ba85b506922a9411c8a25035e12840b8800e8693070404b8003069202a46d78a8a8693000c0268dc900b22b0c012802d02f6008c1548ace81bf004c04180030486037c0fe85611a7e179c2de8561024e028469f82fb0bd6000c121804d069201a404585870cae16641f483f5092e37a406d43f5809a2e4459643e98b162afa1a4c04d16522ad45c1806707c62d6a17fcb3d1642125c5a440df8006047c009808305fe34fc2f3812701420bec2f5804d07ea022c2c386570b3217d4009808305fe34fc1fa8127014213cc27382550bce0bec2f5834901be19ac0eb83e887eb13c427382fb07ea13bc248806917122ad45c18dad07c61b1a1f4c1c105f6139c2778491009a12b469d84811b41037e59e8d87155e358403480de86930bfc69f85e705f617ac026855f07d20d2459e806702ee36b46fb42ff85f6139c277849100062b74562848100062b240e0854115b2152c3f14013840a000c08f8b1d01060bfc3218d3f0bce049c10080a1003e004c0e087d90b7216742bc8ab48b7315046aa459d82ee019c026847d1622363c1c285b91572186c11c859c8027020c59e8b3b1b0e2abc009806901be1b241ec83148fb315e455646c99642004c0bb8b108c87000c5698ac500060804563817700d22b240e08097009a150408f8ad91b0a2c445b742ff840a0bfc69f86430106179c100855f167a180658986011569190e001811e8bcf025404b8d8d14f5157e152838300d2049c0508d3f009a022c2c185850b0e199433386570aea157c2cc85b501fa179c2facaab1b72036a2f3c1270156028469f804d02ee00540148a951512070411c8d4081fb049c0558b21152636bc58240838006090c0fd8083159a2e94093801f01fa125c14fc35916bd03f604181f51649020e0fb800301060a7c67f835901fa2b4214fc08303f613cc273829f1a7e09540fa8d3f0006150408f8349096a36245898ab50a9608e446844b5824e028469f8003048601340348387092e2c14556823901b2166c3208589011602540468ae3027629da1a4c003023e049c0508d3f009a2ccc5d085e300ce34cc2cd86410b120d24045429f83ea1582041c4e703f613bc17d8491000601342a0811f01060d0c1ac801f053e0aac0938acf15ba2b646d4831d0716152c18186c90bce195c2c38de70115020e27381fb09de0bec2488003048613cc2a084f10bd6020c3218d3f04aa0fd40fa83e900ce12b424b8dad17062ad42a585f4895b049c0508d3f0006047c55f8de9163e08e406f8349812a023425a408383f60bec2f58003023e090c02684f309ce02640418d3f024e095405081f507d212b4033808b0b0e195c2f385990692178c1f18d6e8107026417d85eb00062b745628ad30902020a2b0c0030ac1190e0018ad48beb0f8c50a43e989ce13bc17d8491165a12cc1f445e3809a2afc2ae8b1e8b7b057455f8ab50b17125c556455d8472036225acaf902762a1a256c003023e0bec27384ef092201342a08ba1165a2c6455c80670902) (ReplayFast.packedGroup 6 0x49c0e98d3f09de139c00e80ab0376043c102806d00c1003e00281d3000e34fc2a181270156043c030833706e1001e07e80050006001c0818a6114ba01a40918139025204ec69f800314b2292c2d88a471492013c0ae802f001e01bc2bf86670b0a029c531400f8006075c0ee866b14a9001e00181b30006021c07e800f03fa0a6c002800701fe042400280fd01160574027812701420164092812b0236036a095caf107ba2bd202cc20500b1049600281230252022c0ae804f00d2049404d82891a9d0496002804f01fa07f408a8a95040a0bfc1f98237036a046e2cd86410b1204aa045c15b0009001e0348d3f000629646d98a4b149e013c0ae8289023629240518a65070a022c2c386570b32036406d82370866001a08dc00314aa296409e8a4703de0774403400f81fa001469f81150006003c08d8a7114ba2d7c5738b3502a203fc034809b152e028c0848b6316ca1a141ee8b5a8237000c08d808794c22ba408480868237001407e8d3f09e6139c12a829b024a0424270811a825701a4095808b1682026c576415b9a7e056a092c007022a0fcc1a380691a7e003c0018a5314b236cc5258a4f04720574144808b0b06161c33286570b4a16640da8a490156370409241b5814603620d9ca5d02122d8c573844b16c103f60fb80fc82b72a9c55b8447157103f60fa800501fa34fc27984e704aa000c0ad8127014204ec08a83f31a7e06d409681fb001e150c1ba81b316522e2455a8b7f14fe019c0ae80d90702024c6be412d825a2ac20e8c00314b506d608180030a86294c5308a4b0472047e1ba811e81fb06d407e41cd9646125c5ac41b583ea001469f84f309ce09540fd811507e6074414c81cd099206d20e9c03b03a506d669f821f03e204f40da41cd8992073c0e641d38a8616da0d9c3e90366047a0e8c11d022a0fcc07f8d3f036b2e1c1f4815d1662125c5518d37014606d20e6c543043e07a40a68122836b003c03483e900b2022c2c386570b3203640d9c239160a125c58f41699562047c096c2391611046e29b825e810f2dfc2258b80810b0654675400f809e0144555400595b600145a680050236021a002c087001e021408180ef09e6139c1278005000d0216043800f010a04b2036c3350915003e042800f03fa08140018a5914c229ac266806c810f03f4042829b010e06d459e408982f20692043c00f010a0a6c0fe81691bae02245a18af50512021a0b4c205001d056618583f0823b000c534408583ee003e042800f1596000c0818a4c810b074c007c00f0366021208dc00302062972042c00f01f901ee01e806080db000c52a8a63092e20ba007c07b001e000c0e8400f80da01ec0078003010a05a4532408589e6139c210811d0236001a036c07b001e000c14b806d02062982036c00f052e01ec0e6800300da36ec0ec8213050a01440428103000612c4532854b0a821f746b58244810b0e1c109815900ca040c0018a650b62152c04585890c82176413b823701e20212109c003020629620ecc0031a89021e47d8087120101ee007829b039a01ec59e8ae905122e0c5c485410a96241a041c5a502d901ee0078083001e0a6c0e6807b000615045358a4f09622994144854b133901ee14d807b173d020e14d80030106296203dc4f309ce01ea0e8c1d114c10736100800f000601b453081cd03a3040c5a741cd967a0a6c0dacae9051223ec2a08907086e2e0a0b4c10316a504b6081829682331624045408389e6139c5a1807b8842047400380f504a901b6007807b00da020c0818b08810701b40078b0705362b841448dc711f501b6007807b010601b2053c37b1b6d020e02881590106029c0bb812d171a0dec0328b43013e022c2c286670b4216fc0e681d71b4634d40948a9d014a0462053c12d1659020e2a181ef06ea020c0b480a716822e340ee8421102105a6541812d8842040c08ec4f309ce093414b8006814f0d7c405892103ba10845a1408394ee2cb45958421010501b6007807b00da01440ac80651bae05dc09685850cce16842df81cd03ae368c6ce8129023a04640538de0825b04ac5a08aed171a026c6d3412b86f6022c04f809d15c901b6007829b0a860dd40a481ef025a1084395892111f62044036816914dd01ee0ac80650006294c5318a5514b2014404f837b02ee022c2c286670b4216fc0e681d703ba07645238a51008604ac69a8a4900f6029409481188367000c0adca5d02062d32042c0030a82294c5258a6b0962299411c8084811310845bb8088825b2a0c57a8b8d025a0d7c392412b800629945318449149d047e46588c5068a22fa007c1f5001d020e1af8920801f003c0ad811f1599003e001800f03f62b6c041812b14ba2d3408180fc825713cc27382550a8204ac5898ab5171208e45b588d0825713cc2738255025606cc4a683e9092e08e458f41b3825610846f08239163104ae46288cb010f108424b8ba0810707ec56d84f309ce003c12a8b25160a2ab4599823901060bec2a08b2d1bb202162a588e8810713bc2738b27092212cc464400f801e07ec04280ef001e07ec56d8087010603f66e28b6481070bec56d8d6d01fa020c6cb8d8881070e1c24b86b5129a10840e88af50cce1614041808a81fb0bec6ef808981122e82043c4e709de12440438b5f16162d745d28481092e2572043c0871712)))) (q (q (ReplayFast.packedGroup 6 0x359c29e429982de0a6220ac51d082a056a336c04500fd19ae3e987c7058e1f0a0c3c185030e13ea2f2c067151d0d3e1c182a5060e17941a7466980d20e14257466782c23652332c50d0a9d15962b286588cbf115c675465788e2191667485308c8716a424d463f898a18ce2b786608b130df41908589060918be6b3806e8c4f013c5ad461d8a5213ea02cc21100b22bf2058c0b101d111ee23d86750c2e0fd4251849909a61532303c42f00f2053223fc5190c7e181c134847f0c5a1cda303c51910be11fe31f825d08fe09a413386070c4e1b82303c47f04d218fc12e851d0c5a1ca410c829d052e058c13686330c8511fe31f825d0a3611fc317851d0a0613ac42884390c02187437b826b0fda197c14b821d0cae216c32284a70c0d197e37b826b0fda10e413686870ce619d42b784ad0cae0a740b1844f0c660fdc1ff884f03fe212c0e68d2703de0b8c03e46578412087442d84a70989187621c816f053209b4343866f0cea20c455984ad0c39180626f86008c7f147c28e851909be139c32a863f04ca098437b8851106a09bc21c86870cde19d44188ab3095a151c30ec42d085e213c426861d10a518fe28c8655109209a4390851d11f2146c317850309be139c21c86570a9a19bc33a8831156612b431f85468caf12ac480463f885a10bc47b88f511f618761d083f9077e335c1ae844c8c0718d421c86030c0f338c2a6447f8a3218fc32a80bb0a3e147423f8851106a212413782650dee033c303884e88ff146431f86550c3a02ec28f851d0a0609a41308721117623e4067822311ee0e8447d84330c6a0fe43018ce30c1a0d1c2a6847f07c91956483826110bd18fe12e863f0c4f05bc313465190be099c40e464d909e099c406463f84ba02ec28e85190c9a09a439487370c7e190e32187268c9b097405d851d0a32217c428864d0c7e213a326c25d0c87106c29f46418e4e099447b463f8c0e0fe421c863504da20c414c861f0c73058c227463788aa11b231ac3a107f20f02314c485079e18a2319c3f908721a1c2278625895a19d2303c3a107f21a1c1e086070ce1187628d885704d2098439788ff04ba187428d851d128214644b180bb0a0605bc0678299126609b41d083c10c06338c31285508c3b146c30e462f90ae09a4130872f11fe18b60b7825d0c4f0a640fc829c8c4b14744a085190872258a30ec61d12c2101420089331282345430d461d87ee14744a083f912661874067861a8c3b13ac10b842d0c37215c30cc2690e5d184628f81688c1f02ac090460b8946153a300c4e70a8d17fe27a847487a311ac264863c85f30f441b442ef85de006c17c45fd886e113a2fdc8310c5611ac26b83be8bf314ac12745f585c217ce1d781cc855b13d413b847500960ab417845f1875e085a2f5c2e703b1179e29580e5049d0f461e885f88bc7187c22645df8a56039420783ee8bbb0b8423a45db88c6008a213c437084d176633185328bab196c29945c589fe151a2dfc0d3036516f62318461004516e620283bf057a0de22dbc0cf042d16d610e829a8b63087426845af87ae185a2d0c21d0999018e03480630b4116b603480670b3116a632e863c8b430e5c1b3459d9aca166e30a865d0a65166622b849c88530e8c2144593802e06822bec16d0afa01ba2c8c04500f9162e04c808d012e2f5a2c4c27900b9161e27f81a4812700e403e4033812600cc1b180728b0b10ac2808546856b10b42a342b3856a0acc27d45838746108a2c0c523043d15fe20583af1a4d15f66d585a68af3030c25885808ad705fc0d2456981b6005667a80148acf0aa4178456389fa151a0abc1570029158615483148abf0aa4187455d840e08e22adc2a905e90abe15782ad09f5156629182388aaf12b422644ed8746094e16283be8497092c27682528aab13f4679453d80c637d229dc32b19f10176026805c80b7013402d405f809a017a0d7c051035d01ce03180728607014c181406f80c601ba1a6c06906990c060298300860f014c183430580a60c120d8c0510361036e02780da81bb013c06e40d9809e03621a5c069069501c60318070869f01a41a7406d89fa01b229cc65f0ca914de32f863489c3197c30744dd8cbe1752264c65f0c5912d633485fa85ff195c17f44b38cae16ba258c6570b2112be3328dd4895b189c312447b8c4e186223cc6270c2111de313860a8843189c2ff44118c4e17ca1fac64d0c7d0fa6326863687af19342fe43d58c9a17c21e9c64d0c5d0d1e336834687a319b431c43cf8cda18ca1cec5dd0c390e1e33385de8693199c2d643478ca2137200ac56700290bfe2b180148563013c6ae429f89fa14f213bc4ff08ed09162a0855a848715042ab42398a82155210fc5410ab1085e28083d0842713fc23d41d989fe11e20e9c50107ad073628083d2836b14041e741b38a020f520b4c4fd0a71056e27e853a827b146c685413985620c32096c00314d504ae0018a64824b000c530411f8006296208dc00314a503f60018a4e814f000c525408b80062932043c5a902d901b6208851d0a6d01666bf85be801f186c2ed400789463392002c007169e00140038b4c800b001469f8007022a13cc273824f07e6003c0fe82050399003e00284f309ce34fc003824f001e04ec2a1812d023d003e0038b4d000a001c0e8800f09e6139c69f824f02d2) (q (ReplayFast.packedGroup 6 0x273e1cb8393139d32e654e8d1e98bf10b4067841903a5310631f8ade97d7129c2614be7861a123a5ebc2e708e92efe0bf81a091df058c0a347fb883a0a7a384c5050a1623ba378c6f10ff61c22506c43714192ef61378686977314a423384fa9743065c0ca8780959b10b45664b9b89ea13ac5cd4077885601dc1748378973f0e4c2264b9b836e12425cac1930f352de6674852e96eb012c02381b28c8b191452e46e38dc62dd45bc46e384c209a43714b5b96b614ba378c26704d21bc25c9c4ab0a1a1532547c223151d2e4616585fa971b064c675448b89be138c24546ff8fea09ac37f4783832a1e0a37ac26b0de92cb628d8b2c971310e42a643cf879e19625c3c4550a0e33aa5c1c2230a2a0d1a5c0c5071085176e109827705d6176a23ccd6909a10f96256847908ee143c1d0843907c92dfe1308704903f099c40f4b7d8a3208e2371c2670dc52de636e82630df129b62838530856f0adc5364b7788b212ac24c4b7584ca2dd2374c2670dd11fee13587fa96eb09ac3f74b73808601f23a0c2610e812dbe37e826510c52c6658c835296d7065431b4b69893e132a369c1950da528461fc8a1096cb0b2c6804b638a4e122a5b0c3a31515133610384cc96bf1a4c33fc2690cfd2d762a0852309f52d6e32d8ab319ad1d1642582690e451c363a2870c941b10e450648f391e6212a2dfc42b05d216fa479c26111e52d661cc84508bc72acc2f14b51874601e42dcc4050b7214d25a7c26111f52d360b7829a9693088c11a4b4785be2b4a59ac0e51581158e21785628b7310bc32d88310b712a2e22c8507151518c623b863096330ae459a45a98a0e16a4528459b8a0a10142cd8b1896871c1c132886c96832ca432ec65d0ce12cf616f8a5896770af452c4b35855611d2439c4db07811d1613482610e891c36386826510e51d6613487589667196c29848758cb614d23a3c74710e921be22f886e9663191c2614b2d84ba05a2595c39909852ca628684a70a992c9e1348764964b115c5634b238c6e1314590c1bd090927f64fe8a0290df146c24547438e8621ba4fec4a713f91d1e13482610e8d272e25184ab13952c7e25184ab13fd1d6e134875a963b128c25588b49367100420489b296330e8c52943e5877e0f9418c844c962f0edc27d4b138bf6196a2b2c4370ac92c46134873e961f10746854b0b88ae0212584c01b03492c1e20283c4960b213c13088f695f31144310853495ef12845004af58872113a29dc53b139d2bce2518d2e95e31c2c132887090eb1c3c132887495df0bac576c19f03b1197632e8ade8ccb129c3324ae984d21d5a573c50519d52b6e3908ada95cb21ac132870490df1c24132886e937f100c20283f9137d2b8e57b8b9d08922e3a570c84f0e4f09a43934ad595aa11142258af28e43098413487208e870984134874295bb1414285884695b72b6442448a7880a0fe44534ad984ca1bda56acaef08922e5255ec403080a220a54ac50d15290b3e15182ce8ccf014433346038a1e180a2c4c0990b1104c6052813080e700c4039447b894611ea0c0c181157901c6017807095a710bc2b64ad18072018220ac25d08292b3e22c849c959b033c0d94acb872e1132564c2610d412b1e0ca846c958b102c0da4ac384fa29ba560c41307d92afe00e801703492af612081ba957305e40dd45a98b5214ca55bc4c70c6614d2548c04701a927366418c91092e318a4e4c53b139a12844e8453b894e128c4e4432386462f2429d8bca86470c8c54847c185960b243e04ab588ce008a2b9c5050ae5153e253854f0ce2137429b823b09b21212314c4550c6e129c3144a8b951614c2558c42b036515ce2b9854c8bcb054404d86268b872bf42e185e4955f00bc099857d811e15f2556c3b909f52aae1e58546842309941084aa98a1217661f284790bb101c6099808f00e12a9e2958254826300bc09880c4954b13d40d94aa388560b9c2ff81b2953b18cc261407383c601ca54cc6610a692a5e0b981ae952b129c241441188220cb2549c63315bd0c8e1918a928acb159456f4a9386423312548ccb5065632da547c52f15170d1c32c400b8bd2364467a8d950016036a544c45f04ed0fc627a84e907e10dee1bd8bb88823104433145f1885617c2543c5050a9915b603c8378860f15b41834a839a4214d253fc51902d10e1e016805b05a20e1c2bb45138742144a53ec21d053929d61118a7494f706f40df8bbc94ef09b412a4a7588aa18dc28a8d468ceb146468545f798be32e42408cce8aaf155c33a437b837a2efa1a5c1c1037e310218dc45f091d0a86150831b06010b3e1bd835d06960b3c2f0c5e10bed29c6155835294df14941214a6d857213ea535c26110b5185e1fa861694d312dc532c5210471298e26c823494c30b2452ec45708d5296e292827d043d18ee163846a88f710dc23d84d709aa126431d854c88f710dc23d8a5294b3117c23a4421884218c252ac4a307a3115c1e8849894a710dc2114a518942116424c4a4f80f207ba526c2d505ca008a525c209098913262648648949306b462c4a47817608d2512c41b02b5267628d8168920f08b427d48e9868a335a417c42f06e91f9e20983ee8fc72fac0de8be68fbb142c29847d983261f4e22b846c8f8f0d1424c47c3868a108a364c40d0d8f1474685468581ae08f229ec02700b6) (ReplayFast.packedGroup 6 0x5746ed455b89fe14042ad4a518a52095228ac5151add132e10281f70995190e22c84a10c851976250865d14a130fe10483f4856b140415a4bb38bf61752543c42b05ce06d2264c4c908e10dee543837b17652a1e54381c1037e3112543cc3f0386315a2f0c437150d120e28484331a090d36216848285a30a8c1a685e105a1208601c807e83c30d840f0882094c31fb40ca87728f87374415580048bbf0ebc2ef45c994c2101c5bc434987521f0a0ccc5b3151a0d242e481989b7f10b40d94ac5875e2b1260dc06700ca306a6cbc3df1bf530a6046805c82a7054c04e858c984f087c25e4799989631b40de8c588f031f7c3cc81970f0122c60c88193116119ce152838306051996010801f1b7d192e01e8475034915366138c28871b129c332820d0c9508fe1c683810899036e0278051047d005611f80db009e0052254c4a9087a153211dc1b70341036e11d823f02ba036a32ec35d0985120e66c81b486ff0dfc0b08d968823104429743858946141422c8adf19ca197464f865b0cc205840d383e90ade120c029838487eb115c1e983f50ce611b218ac04b1bbd0926315883108e208cc1e1418183020c546b08021049206ea703c15f07ba376a150c389054138161c182a50601380e148821e8bdf20c42f74b23812e01721c5c38b060a028c0ae85e919ea036a1d5c0a307560f9a2dbc42d0b6d2a6e2028a9a949715bc52546739afe062c0e581ec8cdf115433786710ce618ac29b856f1645126e55281d8870b129c2838a5108b2126c5f58c41070a12140bb8e01813e170a6ffc2e114b118a6286862886ef01e41bb4551885615426fec5410b892b661308ad880e702440394d75809e35d2005c04f001537ee0a88dda9bf318ac23846338c6614c26fbc27f043d26d62028409136937d610c81f29a3710dc68d4df388c20b6c23a4dc79b8e084a6f8c4f709d2093a247c529091d2ed62948cd917690ece1d981269bdf118c0ce82769bdb118c13b4deb84de20d215dc3b5057537a6204878a962f149c58b4de7883e322a6f2c03f00c137862168de09bc705ec0ea4593803a164a6f0c16f16032c040a44ddf8556008a6e6c4051b9937761ab8461055607626edc0a301b5376610e81f29baf084c0228dc69bab08740f68dd383fe0a6a6e8c3590009373e27885469417039450582030bf136ee12a825e987314a45dacbbb09f524166dd8904975f10e44a3434b976a2ebc1a58c389b9b10244854bbb845237325dacbb51775373611580229b9713541df4dc9872611426e3c2f108c209da5dac1c3037a2ed26e2c25f1915370e5e18c6d038231626e0c52b076e08ac27d4d25885a336401180cb042d1e763ce82610f0d275e093814a9377275c20289ba910725cc1308882941714ac692499180f220ba125c0e50495230e13788c292ff1014460497392e625fc201899092e710144b949d793ae100c5054c53880e24325ddcc5306962eea6dfc22d055d36f6482826110b936ee13788ce815b02b405784fa86ef10bc1bb4db9824e05126c2c51f1b0926fe2988adf137d36de4478393110136d61cc89c5135936be433826f107d197632e8a869b5b149c2464da990c2369e22b863a893b072c1a1849c9b4b0aa41884da388ae1262220c50f0881283e1d183a1141d2cc6251863f1a3d2ad63158b3093e7099c44845a3880227ca052c0a50b4529de29384fb08ca2ad22a8c2dd06e111063068ce3075211041f3855101ae29da6d0c50b1719367632e8cf2971b115c5c64a99953211b26cbc09f1a791676200859c9b270af462f4d8f84ce227229cc2230a2214e254cc3d3153136360ef8d7e99d333a429a4a8f8a162a3a6c5c52f19d333a43e94d898446145c29c4b95875a089c32947ff9052099c45947838f06099c5ca47838f061ffa6c3c4550ca520b6133882c9b0b096c0b44d83886e10e45074d7f88ae126a6b8c4ab1ae135f658e8d79894222da264c4c9098d35de22c8515094235be0d684849adb0b7462f42b7856e0d6230bc617093135a601083b8881b103433a481f868a0d923fbc7f7103e21aa3fbc2630fed358615983149abb107433a4d5587322ada2cec5090b39353e10082448c9f193c2264b5d876a2d726a5c4a7193d18ce31984c69a930e5c6a3c20b156d35162518c409a8334646774d3b84ba29fa327c4ad0c9d34de1cb839312f934d652684749a470b146814afd97d618cc69148ef8cc20fa424245c1893e08e2112c11511dd055e113822502ae030a17fc20516c505d60ba82ff0b822bf2699c45f03b108f6111823c87af0e8c1a28403058a0e4c1eb4609805e05542be43d7877e0d941eb86088b5f16bc1b24aa781ca2a9a698c3971a5f128c261461d89fe117c30e459b868a166a693c3a31a91190e3218530937710244dd4c9f841631022a7c5110a9d2af6111850b047526fe28388b6910726fc4418403113526fe55e840910f125ce2048972937326fc4d989b893ef331461a8449199526e64fb83ff137123b6282850b0a0e23b264ec397073221da43dc40110f522be64e88af086622a264ec439086e227a54ec395153930ae1d78b5c984f309c64f844b1855309e2238445184d30a66148c9d0892328a469c50b0a12234a690c3450bc533e615d802299e7128c543447b868a11ea667c25d0a7d178e21985e319ad27161cb83931389))) (q (ReplayFast.packedGroup 6 0xdf4027859f1af617b403383df1c0a319c638802d1935019e0278c7518d23294016c09f0605002e0fe831706660cdc0ac800b046e02740a880ab007a2894057844b014632fc65b8c690706315a005c09d02a2013c0fe81f704062ae4102847d0016112c65b8c69194a33341be8067051213046af8d731b22075c0ee8295005a2f820acc317066632d419b8cc507be02ac5fb8d970b3e17b47028cbd01f700f4057c179034a0b7c53840ab815603fc64440ab8f762dbc0ac80fb066e0ccc18b80ab089632da055c0a102a208dc06c859f0bda0274055822b007a05e41be87fb08fa0c141ef8b99015d1fee0fe8c1b14891eee0bc803d15210a5618282a507be32fa005c00b18dd02be057861d0349056607580ff180903ee5b780fb066e0ccc0c581a900aa07dc1018ab901d6338407f82950ff605646a78c7f11a6002c3dd83df1915002e639800b18e9234e650800b19491eee14487bb132a234c57f4b6f81f603fc6124a91949a0692512cbf917ee002c5fa40d5952203540ec451f84b6147c5124a1986de1642321c5070c85281e02181a48e772dbc130873a8053337c50c83f9140d009e02e802700522f42631ccf11b59270621b8433138127361ae849883c3320c5ef8c6318fa312c4e681e09a9f305c2258c1497ff05540af8bfc888b353c2228c3293ef013c0288bfe888b11144fb4d4f888e27da61bcccb186e112c66346e184d2099c3704d03818e05120f1c8a907fa22720ccc1e30331301e6a78def14990f6e1ed83dd180d17be1fd8d030bde0cb231dc4550c75384e15984909b6b08fc69e4d81872e131a6bfc4051a2535d622c85149ab7062c0ec44cd83f213326a7c4750b7a067c10945f9977617e205fc85f0e6e02fc49d45f98a56356c2fc424f89ee093a69cc405123934760fe837a8e7709a439d4d1784d21db2614ce1312b51cce42d82690e652ee621c8b9e9767214413487288bb314241d484330bb1239e285850511cd2e2606480d100450f961fd83e482b3149c0ac400b813a002a287c50f1711138e20c82e28623138c188415b84b6056a131c1d704c52c4e10e81ec804f009c61442a187b60a822fac40b0be905060a0804095f309fc6a749c784522ee24dec9bd0872271a54dc0471a3929160dd82371ae901fe0f4807e862313a427b84ef0621290e165840517650a2e1458af8947f2c4c29a4a3d885a345a26fc4df047128e611c849f1c2d183625b8ac28963150415a43e7885a2b121d5c27d052d030e28d886f040a0c6a043c3a10a1210142998a9b0cb6196433188310c1a12b46c48d0107ce0eac226803502a2030c04e84b1010d0b8e06882e3039906260db81888cdf129c3378b288c7f18fc29844ed880e13b20f1c1e3147a12ac52041e38946129c51c4199947e29142508a42806306f40b981e3012200c40cc40b3816608b255ac4a3156a297269ac42b0369093e6ad824e8a6f192429b851499f310046c5424d849a123243cc0191b0206921e6c0d3079a33e22b8c3a10a1215c23e4c4f7045608a469a458184fe16023e0c2df042519ae3e0866b0f910ace159830c8f8b21dc16588788cd719ac3e082c50f891f063e0866a9847128c6bf4c2184ae0a6260fc521043d15762ae821e975b011c021814a975701340e08d388083010403e431185660c420acc41302b127166da89c513cd2ea65d48bab175a06fc6114bab838606f45d54ba998422ea40e08c1e9c2f0e5c26142b985720d5a531c62b0b9a298c2364bcf98c2313c0df8bce82b7107428f815a95ff14c457f81c688d70b2c2354e1586160c6a6cacd83145516be1a285af06912b5e1d78a868bff0b842ff81cc931313a42ee460f87fa2d921b6c645063f0af4569424d89ee13a4126407f808601fc6768ad6805b0db43364011880210144c4400d805a0c9c307400b86fa054418f83df00160034008400b863e05441ef800a973708a45cd8bb89abf0e046ca430183822c8a005c00b06010c0e0ae8d5e854b0a941814d5f80ce36520d7c1af1abe017a307c09900b916de10b85b70c1d098e40382631091384e47e826f118d384647f826f11912416482896e91d7336c47548339066101441245f9977617e2403c26104ce201a044c4ff0111315e0338d7485ef012c17b453d811a14f2155c04509fe140415540d580920352155c2ab18ad016e1ee805a9bb713f46ed4e0f96e201142ad40118c4e002c00883009c1b09943914e0b92f2098443f4e09872e11426c4c3a107fa0f0230bc2e11a65108e1a2861708452cee59d8d009a1f146c6874b0f8a362c3a0a9c5ed02a5327e2518c9e96f3008400f822c8c7b0ea41a28d890c7a1262552c42b05ce2a942f54a5596f229721bac37906ea0af41a18a549bbf05bc067860695db0bb45764dbb80fa07c26b7c463033a17aa5c5c4ff1add2d9e1658a5c81e3299c0788b8e95ab0c841938b8b16f503c61908b7a80b72d540788ad51b76016a2cac099012e2cfa02dcad50206377c07884fd14ce2aec5a280290146025c02d85750b2a311406e8b67046e0a3c12f4dbb89be139427e81f9052607dc6dd4ddf95aa2d540818a6706562e3a3b2c0a301b91b6e3b281950db5376e12f8b5481e32b540788b5488430dac21084709adf07a400c4b8b96e2012c2ad4aeb82e606c256ac3f715aa2bac223844b1715315e1b682f6988b) (q (ReplayFast.packedGroup 6 0x285a01ccd9b002e048c2a180390076275a1e4c3c90799025e04b8baa893b0ecc2db4377889612741bb465f8cbe2162537cadf0e26198244fccef1a02227a481ca6b12051fee3fd88fc8223128c28740a9822202a407446f794de1bda518c4050f1d22561a288948dd309a437441dd84d2077436f472d84d21cb2507ca0f077d1d062518a308e7f2d0c134874085ff0c2c22f82ff0a4d02a608980a902211ce639c8b7f0e7d2e4620585f2971309bc3c24b8184c223fa49fc94b086624fa5bcc0e315812dbe70889628b4710142d14b638a162e02472c50711c92cd6133885495ff2054135872e9403101450046cd84d2099c3664ad7880a225a551caa30d9a099c3674aa384d209ac3b84a9d84d62072548c80104ce20d253bc40511c52896512885494eb201c13187ec94df09ac3f645278a4e3852472c5090a162392525c2f503e601d46e34a4590e6215a40cc81910b5290622f8bd6910714b444144cf84d6099c37b421b8436133a512c26710250f1e27f8473078d285e16c8474931b07f44c64a078086011c0a6431b88be0c6c1548be68ed309a43b44281850212ec53749cd94b21f4616d87d090e7099c40a481984ce2062299c5330cb620c42e68873046920b641688b493530b8410942e9880a0ba23e8c45f05da1f424d3c5bd08e926561708c5e931b07dc0f648ef81fe0d0225cc401125d123629484b9037306e424648e78666002c18d43c7878e13ea469c2ed0b79176e10982d90bb521d66f982e7154611d42318b8890c3103c56b47fb84c22152169c2d31a491dce3c382670ee5085e28084fb0a86085a3e8c50117691f0e15e8d0081e7041c079825085d310043e84145808605120e9c42b076233645c482e903a5119623384f508ca2e2410b47bf83da281c0f747bb8a0a10dc68247658872021a14cc25705311d2e1858b34849b14a40fc81fb04991d260db848e8e730994134886a8ae710e42008572876b0ed453b4723817636fa372c7231222245422b85050dc91c8e1c5891a8ce3062c3384713894611120c3c18703a91b961c1884a87170e2c3a24243984e090a338c2bd0cad0d7e33886e506be0d745ec46e598f20d8c5ed467197ba32041b08c7a8717150415a838a8ccb199417946398c72181a159cb79056517fe27a84f91c2517b613487128bab09a43a445c18b8209a413587f08b831bec13386e48b3f383439c826910c1124643f82690e9504e609c8490859f0b3c26143df83960824527438b87be0e2a2adc1950f3d153e26b846a8997099c404438b92322444479838b0996296c45e45398cc2292c14d44cb9216142c425853104ce196c404862b04d21c8c03c85b909ae2b1c3cf438b91e6242c4848a5b071512965c885d4892f065453a4489840207fc12144839012099c425444b80f207c2222c56f187e13121e8c345059617041e843df9a7623ca1eec01d1ad10e3e5c888748717244448c88bd0a16290a1c1c0850f3d0a6613e829885af0b5c69a4381953a14ba1b9c5390ce10d4e2008482867306b42a74305841618ca181c507094218fa06cc0d918150bd603c81f2854b115447742958942130a144c1c3176d08ae06c8c0883d70e4c163836a83c307844848397122d07861c98399125107761358710830712941c784c2830310b40e9415d939a130a0adc4190bfd05660d68abc82a710143fa40678016019c0a9848703ee2b440fe81eb19fe0dcc0f041538212035e08180af888a30da033c33305520c3c199803f00160aa401684890ab60c341d7840f00ce03240578183004502be10187c280cf00b42f88a8905e500b654482f4801700f4030802d01ae002c0bc80671572080c0a98109015d054e0a98179005a035c0058cf10c95054e0bc8067157200f4101802d01ae002c04480af0c9613bc0c0833881f7142447340dd99b206ca06cc0d907c60f7464a40d9992e0f7c651402d801605e406c802d02f200f455c80e1034a16f432540d9801605e40338ab90406036407f80ae81b3019c55c815b02f2081410181f70996002c0c581a900aa02bc08182570212192c27a81cd183203645fe8c0d0512300a06ccc0f17ca03644c683bd182d036606e80d9135212844d340dd8f7e12843de40d98a0e2bfa057cdf10c9502ae5c481cc813b142467c4067801605e4016c03d034a117c325402983fa07ba005c00b0052305407a8c88805308140fb80fb00160cdc01e808902f2133c01481fd04061f0c0d2815b08e60b845268dc101c2305c6098c031832300424b84c11482285c1fe8a02805307dc07d83170666002c01681791572019c19b829f0666133c01e81a508e60b845b18c6d1922322c260802880cf2ae423e820306fa014c08180f517fa304c606806902a60a92016cc1101ea31fa005c0ab066e0ccc18b800b013a07f40fb8203157208140168c31020631fa016c47d009e02bc1be806701b20f7c1828d9101ba2fb45f7802d17e503766228c2d020631da06ccc350206322a033c37d0b3e35ec2f6806707be0c12057cbf7198a328466483df07150276055833706660c5c01e8179046e02745fb8cc5196a0f7c3b281a50b3e0b5416f85ed1c0a0d4c65e409d846e0cdc199831702f200f40fb81fd040608140d282d505be29341a980a1013a32ec6378c6519320e0404f815d18ad027604e80dd01b20f7c0ae8ca4813b) (ReplayFast.packedGroup 6 0x129208bc19f01b901be53a8227029a01bc0b58479022e074c28585310cc20fa4132826115e2101431c83990572167a113c11700de05340b5886108f2142c130884f10b60c0c20288570c722cf41cc88f283a72184320416b80de045c56c850b06da1fea08bca7510ca089c0a6806f08f205ac0e9852d10c2045c59e89731b89089e285814d00de11e40b581d30a62198c25683f708260a2c3038163044e2d44228839912ed089e5a8899a83a7218447b417588ae19141ef87d2822f142c2988659022e0c0c5a8899882d705d40a6806f02d60534285852d1622190420285c906ce167a0bac14d00de05ac20783af0afe10ac0da82bd0a162c442cf840914a905ae2858d150a62196c0b5899716a2262a0b5c62b063e29720abc4590956145208bc98f10e2266c2b689a280df01bc0b586e280df05ac0eb806f029a1cec08b826504c210242028e0d0c82055c38285f50192301a0abc50b0a62196c0d3862b0cf2115c32287d3059a0b042cc411782d61cec037814d0a161024202859f0c820ebc2718117162217d417082ff0176032439f84590a62196c2e681a7044e0d1424c8b77093e15643a3411782d6142c298865b0c8a1cec160862b0fa600dc0eb86d3034e2acc37c869510d20d140ab83ad022e339a0b5c06f029a34540b58261080a213a0b5c06f029a10140e9406f94ea0f9c0ba8cdb0cc612b432d8831096a05340eb852d04ca098439d836704be167c1c98dc902d6322c2078641058a2c1c1b583bf005e01bc1d385788b331c0c1a28b9502ad15b622c83a317050f9e1f3817504c205342968367109a214c1eb88f287cf05d40a682611a2a213a0baca750a1614bc33184ad0cb620c425a817503ae053439d83e70b3e166432082c50ada0f122ccc73b0b3e0e4c207852d04be32122b6cb9f072637241b581350c110f9e1f3814c82eb142c297865b106219640ba814d03a62ed447d83a319de0d1c22c8b7f05fe23cc16288f487cf14b41b3c4131b890a2e32d88310b9a02ec06380cd078a344c15e822790d22d242de8d5a83a7345447b417594ea0534285817503a62c4432084a50e75074e3fd850b0a5e196c31583e682eb075c0a68d150e761ce42858a550582362c01b852f0cb6069c22b865902ea09a434a8869068a055c1d68227068d05d62858a550582362c01b852f0cb6069c22b86810df21cf45478345075a055e2d681750b31053632181d302ae0534161840910f626542dc41d382ae053423c828b03a6190c28585310cc20fa457882650c720e6437d82b9967a1c1c6bb86ce83a70a2c0e9815714ea14b412f8b471bcd0a2e0ab814d0c86074c296825f109a142c298865b106215b40c5828b057a29c41b3428b8a1614c4330860514b231f423a82b919060d741a288ab0f260a2c668456d8426377415e83679906227c44a41d38c86055c285814d08f215b41b382650dc62bc40e986390732106437d43678ada0b9c21583668adb142c2b68af10e760e5c31c456d8a16265453581e10c71055e0a6856d02ae0984161c4050802224a0abc56d029a0b0c3218ae50a1614c432d81a708ae29546c585ad006e142c298865b1062196413286410cf2055c38042c38d7a1fea0abc3a1058636240ab83468d7b15b4285814d0a62196c1308d8b0316295415e81a708ae29d41bb87b48c8709840a64639851618ca2b6c14d0ada2b641fb850b0a62196467180cf0962060415e86450c7115b60a68ad90a1614c432c8ce3096215b431cc2610f6e22822b6c4b10a1614c432c8ce314aa0af4130856d18be2b341cf88af177a2aa46828319110916e613284010e0115b6130885083a735bc0e98a8688770af4109414d829a21921a4c1351c1105361a4814d002223dc47c850b0a5e196c4188d0107420af452c843b074221b45da8a8a887729641118a8b11fd0d26285814d0692004453a852f0cb6069c32180791316264c1d085b88693053400887fb0a1614bc32d88310c561f4c433823311ee14bc32d8831094a36244c1414d8a1605346698b3318be0af43158ab314ba10ea0a6c50b0a5e196c55980cf0692060415e8a55029a10ee6b68995130a264c4748996869310640a6c42d0a020d2423c814d05ce373c56643498962142c2978663095a033c1a486e510c6264c3fb89a1087218e21a4c50b0a5e198c256865b15660d24431899313422ee44c2434992ea25c44c08439069225da1b3c56d14e90536285852f0cc612b4330856f0cb612d409486bd029a1b0c4c186c1130e060c1cc8d29098e114421d8d50829b10b4067850b1b9234dc0b1814d00d60dac1b382bd068a2b34434839f13362a3c24983808d7b1af435f897d12e234dc5e8ce091c2e2b2c2638155047e3542431c50b0a5e196c315842d08ae19146d382bd159a0e7c53a8a8f0ada218a5dbc2bd017606025dac2231091219639088488f73034c06585bc8f6f2ef445947b5909e129442646d384d21b4a1f3ca5d057a115c28587b507ce1edc0428863148621923dbc7b9094a1eda3dac4570f6a02146d488628f6b1edc6d387b490cf219c431860f10c90dfe1bf84c297572554252892696ff2e044364b438942385a588cb1110d5190e6c5845714aa0f7e0c582bd06ed0c0e32183df06052b5617e85d8849b07dc1264a17880a0e3a2ecc4010bb119be286866e8b6f0c5c56a43cd88c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba40e58adb025e06ee6ec8591042504be09781e503b904be20281e503961e146f68adb025e3764049821d151206ec13541e583ca2b6c0e582130b22376437b428981260dea0f2cadb03ca09dc2748df683cb072c56d840503c909ae1a58289020e37520f2c50b0a5e09a433083e91512084c2c88dd904ce1bc4366887302ae1bca0e5c7330396020413581e5107909ae13581cb04d2216441d84050a6a19842b7865b034e0ae432e8a89108509ae0e5871d0e2a10141cb85350cc215bc14a8a890e35072e285826b039609a404085310cc20fa43ab8a890c81072e135850b0a6209a433083e903961b543a88d7715121d3a0e5c26b0a1614c413482230cb2174c06d8663095a19842b78adb050a0bb433b81ca85db09ac285853104d2088c32c85d301b6198c25686610ade0fa456d8285069235dc54482ec86931a0c0e542ed8d66072a15cc663095a196c418840506922c1a135c8590f0e0f3c544885682b321fc44681590ff107961348716839710140b5414184d21c42029c38900a504de13486d8825f1bd43f540819352020204bc26d0d0902060408adb026e025c0978a891bb208740e583f702820a6c13681e50a1614c432c85d3157a06b42048490828316440a082b883972b6c040812f162607f46ec8ad1026e08741a58289020e374a097c097039604bc0f2c4090bd904be0e58097025e10242ea412f8a16072c0408097026e1024134874d072e04ba0e5c1cb0a6a19841ea808104260bb46dd81fd057a025c09b826b03ca1752135c2690ea507961cc832f156e070c0e08c3a8397020410982bd012e04dc56d81d7050a072c134874d072e07920e5c5350cc612b433083d50cb612d41b38393173e0cbc1b5815500ae09a42be415982b208241ca8632812f04dc56d8081012e20ec41c84090726072c6ec8b13043a2b440fe884105120d4c207883e839707944224097826e2b6c040850b0a62196c0d380970ed609ac5448b130e8e072c3a08859068a2b3a135c7a7038b3274097c1c50c65025e09b8adb0102025c5448dd91626087456881fd05120d2c2078101020e2ea4091812f10ee22344458ad5111104be09786fb0e061c041c98352825f04bc09a87e317d1025e28585310cc612b4330856f15b60a1404b870b0dfa19ec33c816a812f020410982ed1b7607f415e850b0a62198c256866107aa04dc135888f0d3221dc64e8d290822114419781550712015c55b8097038630ea135c213057a142c2988663095a196c25a826b110232741ef8e0884d7084c15e85310cb612d41b3839307bd079655b81c5841205660f981ed15a2347209bc6d104d202040eb8adb050a37a4344868b0f161b3c3c2878d0a6a142c1c98663095a37240b28167026e1e5c58987930f760d4c3cd87910a46122209bc5350cc612b41c98ab71b6a0e02040c755026e02042e086df15b60e4c13486c10dda16043dd86f2826f099c040c15901022a8c0e287f10dba1fac3f9836715121fe40fb81ad026e2f520e2c6f502b22a8c29a86610c0a020410485c115121ed40fb839304d61c1c0d68703038a0d4c0f28701081e2f4a0acc7550f6e17040ac86df8e7e1b9a0acc7b715b62a8c3f685350cb2174c544836702c609a414d86df0dde09b40ac47b784ce1bda37fc4090fe11b8637086f68dd31ba437f47b58e7e1bf23d3c40911011dae20488768eab10242e04747881221fa3a0c40910f91cfe13582690fe51cf6204887a8e770e4c3a947058b2237d237cc3cf10091bae2038cee8daf2a7439b46c392560d144a845f3881e17ca360c6ed06a61baa35fc93907f2251a35ec8310c8e28e234ac43307c11a061cb89da8bdf231445f897f0bde232a327c933126a24dc1e788c08b531eb43d587a10f5e1e8c3d387a5068a0ff42d446438f46290c3d046418dae1d546bb87168c7324a44ab8a17126d188646588bf16862322304cbab12690f3e3ee83cf1aed17d63d787ad0f562d0c3d045ef868a16a22e4ca1113f5021e2198086829b0534297865b0b920e8c252865308aa24922e4c9330b9224ba0a6c931127a053449045c98752361a174c2e90fae0fe43ea420b841618fa10dc4bb043516e61a289dc8b5b33bc4ee42af855e2ab2168c39905a112e620284b88b3f22fc13788f48af315e458f89fc8b33252446188f88af3282457b8a048adb0e5c2104515927623dc13788c0876b0e6428a432b8866287a0edc4a10e81053e0ed8c50814f23b4298408b829e05440458d3f014d0ca658b83b500450c962b6832b06520c945e4432b978a0cac656456d995e33141938bca8a2b274c1cb89b0875b29c40028b731aad0a4628a83ac85130a2453d8bb10382310a144cc55051230f2054c2910151153e4e089bc8a2b272428a453b8946128450a45378f9e0d143ed45159396275224dc39313e10f9e250876a8347360c0d18d9487c3193c26343df826e0daa1d6c53b13a10c561ca831486db14dc70b4315858a0bf42f74307880a10244db42f5879e14c2153c38b1109004e17a8a4f15a626440bd80130629014e02982a707c20c1a1b3c4091b92188466e431f954a17ac166c0c901a216f208bc117093501be03782cd11750c0e46088c7142e22fa166c26110690b0620c82e10573076427a81cc8517135c1e14227880a1142037c06f1a99074e2a7824882d70e5c5e8414d87fa) (ReplayFast.packedGroup 6 0x297415e81a708ae19842b78da702ba317c440416195be196c31587d30cb2338c330856f034e1414144878d0d2e223c0c784a91b3a308c251860b1a8a058470084c2860b02c4121827b057308745a6826d16d2339213dcadf0cb2338c330856f0cb6069c315850503ae21643e9830504f61e3434b888f031e36746118d4509520ae213dc62b10b2297422b827a860b2b7c176c26b0cc10b065b485e0857310fc10785c2851334c4144426b843a09aa144ca17113109ee0d3873302bb128c0ae426b96d20fd212acd3110b1093e10e810a849334c44aa424380ae215210dc21d162637640eec1fd051102c6058865082270b2c6e584a48163081c05881dd0436099c40586e104ce2b7c33184ad0cc20f5432d84b50c56090c0f581130ee9090e370826715be196c315819508e20b1c0898808843707740588adf0cb618ac103821b048608a43c642438dc22b7c33184ad0cc20f5432d84b50c56090c0f581130f15090e56f865b0c5608a63ec885884372b7c33184ad0cc20f5432d84b50c561fcc0f587f10dc2044e20c811283d718ec0f542158fe6285c3fa420780ae204c02b8b3481631dcc058865083cb099c42f40b180ae289428280b104ce2e3442c40b19016015c0f28a2515be196c25a80b10dc107ae2048b9f07260b1c6d3843708720d941a7832c816310b468a80cf1bc205bc0358821028e02c4086841903d61b920f2c05703ba1ffc0f28d8f142e27ca0f2c823142e20920eec057144a0774133884d04ce1414521884e83bb14144068a431015074e16581d283ab135c12441938a62099c56e4153859611c209fc13f080a28c41338776827f064c0ca8152825f2c0c58d81bf14cd0386103829a817304bc29840579512015a040c9b307fa314a02bc08103aa301c13b805709d213dc4c680e115f60952040c13f010212c409f81d51bae354c5254081827e02e40408479110614d432d8661106215bc481865511e610ec5958579094e128c6778a2083ab020453a418993be34044f040ab875e103c055413f81022b6a085c2570429036e27a87b91b7d020602b827b00ae3084544808101b6015c12b85df083234ac17084ff0582076427b84e9049e3584075833a81b710c406d408181020fdc085813f085a033c0a1c16f093a051a089c257019e05bc6f08821022504fe0f287550101042e6e6808180ae020414c81888103062402b80810426379412b80cf02de28f469f810a81a710b400b80d313ad020623c80810412075410982bd1bea01ac09f89691276254c49683d7123504fe68f865b096a20c409f8b310285075623c8081041220643288b3101ab184c42c40ad815a03520c4c08104321b820c3c1130216039420f4081951202020c2c2290311056629481ff03fa07541008187030a2e6c52883eb0bfd020604080b902b102060f2808100ae0eac26881dc81b713fc06d412f8cc215bc097881882b3020429681591bcd0796382821283bb1ccc36b8aff09060e6457e415980ae020450584f704ed043e072810e8103095c02bc08109fe015c0ac842d08f233ec46588cd117e23440e5ca931a61056602b8159119a2a242f788c8838b1884466415980de16c4548805780ae11e40ac41438286249a0acc7af0a1614c4330856f097e2a242fa4143897e273c1b5413f860e086c1b4836b139e0d144e2412f825e099c43988171686202a097c859109a2d0c42b40db825e151a02bc08100ae02e609782b4812f0e643dd405788f2015c202809680af084c23c8057012f2a2432740579512015c15e808100de377404b82850252142c297866107d2196c41883c519de02e44f18d7713c902e628582230a5e19642e980db0cc612b4330856f04663134034816a812f0204037815909fe015c285852f0cb2174c32d883108f2088c0ee8cfb03960af40ec84f509ee13a422f8df5027e050c0e280b9012e090a0eec50b0a5e196c11181dd057a0764229845f0ca6142c297866107d209ac1d181e5141109ae5158a2702ae288a10dc5ad13cd0776285852f0cb620c40ee866107d207946778a2702ae2a2451141e58a1614bc33083e91406055c54489fe83bb28ac6778a088397253c6778936838b16f403a8df48377148451c41599512015c0ac822304ce21cc4088b611019056630980578a16020427f8859037607942168cfb0a6219842b78057111e22441e784a3111a2cac6ff887680af142c0dd808103ca10b427f806f02b233ec29886610ade2164142812900ae0f3c0e28dff03b9015e28585310cc612b433083e907aa196c25a81d71172086c22f8dff03b21e9c44082bd173e0e4c197836706d610fc02b857c82b307940dd850b010205644ca87a7193a0c1437f41598376079442c81590fe6223c6a383cf193a185c44641598a1606ec0f281cb10b220641e7815905c234cc6a487f882b314bc330856f1a9228e4290815883cb21640dd850b03ca0ae429786610cc615bc25682ed151209ac42d42ed911e0f3c544888c85732a242028899079e225a135c3cf14722b2c45585230866228a0f2c50b037614c433083e90ade213442c8a8903ca086e45c8157116907961e781dd9a6222da0e5c859039614c433088190ca215bc69841cb8fe6223c64f8890837701bc2d8806f1512086c42c89bf0cc2194442b83e902ad04be27782768103072c56d81bb0102)) (q (ReplayFast.packedGroup 6 0xc40de81b080eb239c52c4021832614a40104045809601146b14021832600840678159030a0fdc29a865b0c5601d406e82bd01f5037621681b301ba13e41d981b701e6051a0c2c42d08ca12320acc469003200dc53a40fb88e229740c58859006e01de13081950f79008603b85bf08d2064c01080fb0b0a04740848b568043140401089c706b200144c881ff030901de280846909e213e40c982b70aa201dc66c84f10a0226440ac818580320612195c32b141a284a1e1c40116b50eee1658ab485670acc18643b59a2a17c42c843b187ba05fa195ca0d065503661ed80d88757080c1028d0c872b12f4148854f191d039e17282d501ce293208bc42d019e045a15cc43705710dfe6f78023033e176a073c0e70bf10766231819d03b10dae27a8aed19b10da621b8d191a250b362a08cec82b71774166815a86cf14a452c8a890636012c11d434d863e015a1a5c43906910c461888da508e90d2622686251651036e46980da8607129c51a419790b2065442c81970ef90b4e1648886851f217413487348513217413ec2671035092e453889a84870ed424d89d2839f2b0c13e82050495034e58e885880eb01d406941c585a60d320ddcb8110ad064e003806e8227041c080860681f707146924007810a044c0038ddf010a05bc07d80071a2a021207dc193010a044c2178007019e051c07d83b3093a06cc1fb82bd14aa03520c9c0850962001e003827f010a044c003842f0c02087a003c08502de001a09fc3651535001e0428113000e01e42178149039e181a003c1bb0486035440c813f04da001c328413f8486206406a852d051204fc32d8adf032620ca09fc62b027e1f4a144c4570a6a2a6429c84a30f05090e2668d08837705bc0424113810a090c25880370316044c69c84690606142c675865708ae0b2c49a4113806e062c674892704860d2429a865b006e062c31586370cc215bc4188113069606ec4994243806e062c042836707ee0da41218289010a33ac68a80fa8513134c298865b14c62edc6fc424386d20d9c69c803703160a3c22b828904850a3e573828e86d300dc0c58add0cbd0d9e01b818b0a6a196c31587d308e20d9c49382bd010a11a41638c5f0dc90d9e01b818b08d214d432d8a9909a618ac3e9860886cb0084584434f8fa621621a5c4690c71018e33184ad0cc215bc32d84b500c605aa121c24313dd0d262d88469060b006401b42ed9932120462d4085810a2b6a167c2690db505060c0885e810b350c167814104d2142c22b80850da10b3e3708d43059e0504285853110be19841358733088a127c2508a6510ad0b5e134871e859f350c3708adf0cc21c4c3998adf1a860bb43704141828220d215cc4390eb90a3e6758a990a1629da10dc2c90dd508560208d62840f0b2c1e141dd806e2b6a049c0930b220cea0c2c4670309074e2808c2a838b0ec416b41619312105a04ec0cb079101fe5c5807e806f00dc0b08299013905366128449191102760ee8037013a154c6fb409d83ba07e401b8a6503ba015c0b0809d03a6080c0a681c50f32324410a87ae838b10b41478de1019e28f403a8127093a0ecc00f841905e636fa0a6c057006e05840ee809d040604a414282390a06148c29886610ade071431c85a90f3214c433184ad0cc215bc02b837b01ea04244fb8207044612e40a6893f1995081e42c83cf0d662b5c0b5888c83bb00dc60f803700ae058404e8b4d040e127c1048541184e0ad428181dc842b1eb425087aa840f091401b41dd8c7e18e20e9c057006e05842a082b5042a289204ec03702c20a6401b809d0976168204ec03702c2077424f84b7040e074c4728a910ee614c404e866110b2215c1f48d7483a712dc68a821b0ee62d8c0e94215842a086e133880b142e203210ac859042a2a446d0877283bb00dc5348037040e077404e877283bb1dcc2ac88e503a721645c687ec82c300dc52d81d302c2050410d8161032a142c15c4161906a142c37081610a6219842b7884d0e66360410481ed03ba07ca15cc5310cb609ee31582498fa6350a10dc05703d71cb442a416182c2074e058878682c3086c37040b184d21b4204ec195170e21ca01bc03700ae02c40e9816112b61ecc0ca8969013a34544a44161816207ac0b04243942e28120f5c92d142e24ea0e9c0b1006e0606134873682c302c402b895a816300dc05881d7050a015c56f865b0c56058413d824903d6074c56f86610ade196c3158289072e34c43d6819508e2298c15e80bb03020fdc3dd894c83d72b7c32d862b0f5e07ac14482428493255c4918adf0cc215bc12441eb92522b7c33184ad0cc20f5432d84b50c5607ac3d78917032a364c238428995be196c282818f0c862c2c49a427b82c20ae4058416195be198c25686610ade196c3158037050a015c13d81610e5a09a4399867f0da21c940ca847114c60af405d867d02d610042f9872884f702c410e803715be1964671826905821caa0e9c1d3048706540eac7d3124d074e56f865919c619842b785050f9a1f2c348868f0c1635146ce84a306fd063e31581d282c31cb40b082690e49058656f865b0c5609a439386d1158e0b2c0ea415d8a16238a01bc85f048602c40eb8adf0cb6198431581a70ade09ec182885914ba1f4c01b8161077605744478d9d094610dc59582cf1b45057656f865b0c56) (q (ReplayFast.packedGroup 6 0x1940b5405380ca014a00ac0650029076603285e483730194333417380ca189a08cc0650b1902de0328118816b019425740a180ca34f204cca8908be0264247800b18fe028419e4099967a0d446418c89062e11a405a8331066a31f45e182a306ba02641c340b594b20ccc05a848705c20c2c645829f049a370c17440b588be14a40dc40a1814208ac64140a1803a0c5c23e86730bd233d43e482e116ae117c27f85290c3a0abc11b80a1016a02dc60282b11839053664e8db682630b2c0ca823509b2136c2378631040d04163e282c705a5019e033894f024216c407b406792a603dc033810502432d3c4294105820a09444a5410590a609a435682850a821cac15a80df1262248420280630a69019e4a9806712a103de42980ef84ce2042062c6610ade28e2033cd5d121d006e0328ad117be01846f2803b18fa2fc4646801b18fe0e240338c8b01ee04146028bff184a028c1f1808f0c4d019e1508447180a03bc612401b991a018401d80171bca2b4401880670252006a033cc7d17e2322c1de8bdf00ce03bc6028e070b2e163c09881211839019e0f28c8a80633234082814c80370194646806100762fc46f28c7d00f6312c012801b15a22f7c187830d00ce0f6462c805102e600c464580f7020a30145ff8c25014637ec2b485971b56163c03882bf018900c66258bdf08fa31640188c6d191a0fdc0ec81e5888e30920ecc0ef03f6318a0e9c203040a09120e7c00703d5059628c828e827f0a5c0fd824481d7059421f844e80cb1a4c13080eb027e0194285869c80cb03ac0328530827f04fc52d86a0827f03ac0328adf0d7501a60a1853480cb196c559813f00ca01a435d84270d5d04fe5af8ab300ca01a425886a708521aba075c0eb15921a4a075c6b90d5e333c20d841d04ba1054075861509c21a9c35586a508660bac4ce86b281d70194034842919ae1b12068c26111e90326064826715be196c31582290f0d03260f28263000e099c561849f10b2115c06485351532196c0d38d8c8193050c059c257039d024e2ef8d15012502ae0378dbc8083103405585df1a2a010403740ab9a2a0a3a020c5230a8201f42ef83af0a021614244804103e207bc0bf80b301a20324055813e816701ec28085230a82103c2f9804b0cca11cc0e980b31c060432020c40f0a82161402083b50be502ae2808023045a16f45ae40938e1a021439c407d881615fc1d78d1509c6085c5c8833b00fa024c05581d9042a2dcc43c409386120aec1b2809303e501f6075830b06120ebc271857f1a2a01f4205821717220cec06485df03ee0d7c667821d03f60d840ee819301f607aa1b0c5df12c215640cc83610f610d7e1d784e30afe345403e82170bbe07dc075830b08162e4419d806f0d8e097c4b0835f0f9e292446f40eb8816085c0758b9086770d44075c33b01d62b0210bcd15081615fc10b81dd075a333c14743ad9a2a2b6a10bc21705c20ebc27185010ad6147468a85df05c20a3c0c981ea842f102c2bf83af09ce13bc2798543042e2b1468a821514e200140fc83ac87d72dd40d243299962331c1938bcc8577118415d42e584c225e216ac0df15b504ee17282d5177613fc185845f02760ca21e9c43907d50a2e23584d7040d08d60ca82cb046a173c2e883d305150c8e1918da5064900e601c806087db06b43144143828612e2008c2610021050e1fb83ed07e20fbc216814287e3033c1f7c40117650fb6200885104c223e21f5c4330ec102462c5809f01222e9a1efc3cd06c90f0e1068d80847b142c11e407580ea2a220ffc509078504ee2338748803f04ec52f8127003e3742091c1230a86171c0ff81e916010f761fe857087af098436942db87ae29640be82db01710f6e22c87c687af0f340be437b94fe0dea0a7c14f0b750f2616a8a58821f104c087435988560d620b4c25d08fe05a21dbc4a7188102366be84c4804f0234317802686eb17ac02b4359836e171219bc6c312cd06463c187e11052064445942f9885e0dd217ac8e1072e23c2128ca5b0325039e322885881cb128c65c40e38a0e0bd424240b994b22a24061804b0acd0076072801d0a561f24128401d85fe007455c817901ce11d400e8ab9040613dc2f3401d88f21f0402b806d051201b43e08057003a084c13b82bd08a6117c4b0898d1ac601ac05c8359093e15640cc40b98fca1fa43e7853709420be424c401d803a084c13b833305ca0cdc1f880e30b7900f605c8a44803b00f416a801d05be03ec336833308260fb407580ef1b721b8201ec03d003a269a05cc5070171007600e833316f10d866308cb317c6330c0d6836111bd007620980e3076e0fbc00e84e90c950a867038cf70541092e161824a8767359c019437f95422a7c2a3437580f20dd21bdc4bd19210d665e781fb06f50bae1fd8512836f13bc577847505be06da16ccad10239022e04580fc81bf01e4217882f05b2037c0a542d995a60b64063837e851711bc23b828a84572cf458c40d981b208aa166c4390aae143a152c507054a29b211dc019160606f60de878083ff281c0d041bd837a22c45d087fc837b1f7c4588826836f018408e418589fe0b320bec45f0a362f9c102830d10dd05660c58036805b14a422f83cd148211d41758be7047600b207dc19f033a008a059c17d016503ce0d688bc81bb06f454b403182e6) (ReplayFast.packedGroup 6 0xe443f82e5018b00e4062891301560b6c1c540c5882a02aa01cc745018a00e424180d111e605bc53e40d184b602aa062c84b04c200e4055847d01c603441488917018a09644bd80ef01f503161bd80aa8073034423e8479097a0a44062803902590316055856301e611e448b80e3018a03ec15a8105135e26b443b89ab08b210dc1d18373165104160558ccf07ee034423e8291122e038c08289c3086e273c1a44105922e11641b6879e81f725ec4bb847b12e1031606280e281e711e448b80e311b603bc46b847b11b103be48b80e30906037c17c891081c7246c068c8f314b602ac3cf83ab04ba03cc62c40c584de0ce43cf40ab815603143a240ab923202ac0c980690cb618ac234838b054e27442ad87d2818b03140558919032601a432d862b122a297415e8505034e120c0ba8105159a13c415a40c58156246448a84570a0a0e0a055c9150e8a2464241891101be23cc00285b1122e246c56f86610ade07846974067850200f2008c067002200f2016c44d005a160a008c0c50156010c06f80690cb6069c0088a690472127c00280a90376034467e83db169d0346002885907b60482062c0ab0086037c00280111206031405440ab808600145828405015503363fd80af960a285c05440ab960a1fec1c78a3f057a2b4c054c0d1109901fe2c18cd513e9019e0028ada8087001453a40118a4a004401ec00500dd00b61c882d08023146442e802d007a010c00885191256146429089610a4615244a3807f062a019a03fc3970a320cdc2f1402d8a320a2401680df02c9010e28c8938807b00f428c896a807b146429280ab04f900b6016851912b100b601e802d0a3214844b0849700860e8449c40438a32148c4a3403d8a321494467402d8a321ec2008c5230a321afc291851904960014008402996561d12002c27f043e038c27484750a82038c00285b109d209dc014807f033a074c2918dfd0a920a1415e802d062e0b7c1708a4d00ce10c40a1812902de340c08a8d3f13ee14d432d86610cc620c42b784ad19de167449b806513b100b607185231bfa14b401680e309d209dc014807b0a46296c01e8117015d00f614680a88053038c00284e904ee37f457c81ef08ea0dbc13f8028805b0f2c20f4029969a2dca002c0e3000a061437040058dc20a6407180570b2600a427f800509ea16f4016804302de36e2002c0e300ae00a427f8541056a00f42c98541000900f60b780e300ae164c093803d019a051201ec0e300ae150415a802909fe068400581790079021e05181d8807b11e41568527007900161d88005120d00a6370852300521494290828502522a44522864d01de2144043885281df03bc111826707462a2c40b40e381f6001c51280e302de043208bc293027d043613f8219053503ee14c80e281c307ec07040e394b6073a06ec0071449036606c894105da32a2022c3d305721d7a011c4611bde03ec0118045042502ae2d880aa817f057c0b940b384d222ba053c069014d027e16b88468103129c22a823700d2038c5a083b7170e339433080dd07d215bc5468a9517d60df404f81b8805b011c005402989621b82005c541177d001669685930771000e0168003010200b400580050052000c034866301be099c265864d101e06141f286508053000c016800b00d2198c0148909123a247c13088f514b60f944964029801601a432d8005000600b44188261016611e401440b380d2196c41880bf0cc612b4330856f0166242c4978b050702127c5618acb087224ea059c129021a348c059410d82521aa403240bf89aa14244978253121902ce3518064805324dc4a28d23122d0016001802d001601a432d88310cc61c845708745176636241f28a5b017d000e00286e108be0dd40ce80030a862732001c45f06ea0674002818b001614a4034865b0b9a0dac059854109e6000c03481430cc2181405881c7035201a432c82690e521cac2208736800b10b4016810d08f2037c22f8375033a002c034865b0b9a062c29486610c0a0dac0598003000a082408b81c90f5d001622f82d91aae07bc0148005040204e2059c45f09fe14a43e880b309f5045e03486610ade08240f084c6821b00b41b340b389f2088452381b2805b00b404c825714e900b60a1852900ea047422f8475057a0f240b58dff005a01a432d809909fe20c461c839f04ae0efc47b402d84c2002e0168dff0166117c01683750a52296439e831b001622bc08e8ccb191a09041e340b3805a01a4330856f01662b0c306849f10b6130c64e839906b206142e040b3816629a442d40b3815a150422f802d06ea01a4330856f04c604340598ada821b1fcc3f783c30ee102ce0ce87d1022d00b601680b314b602b616a8a74805b14b40598b3d083e26e464580b3167a14b420f89b908be14a40348663095a09dc01683df1732037c5f380ad048e002c0868163115e113a059c0b314d207c2103c84d0f0e0f0c42441f190b602cc294884d018b031403441e3822234c444440b380d20b0c32d88310166078c42d845f0919078e33184ad0cb2338c330856f0cb620c40f182551111078e3438af508722b2c14388870eca04d431a40b39152078c59d889c80d301a42ef8535016607962028b0482d7067c5778056827704ec52c40b38a6a14c42838adf0a5a02cc4dd874b140102b627f80ac80cb)))) (q (q (ReplayFast.packedGroup 6 0x13c403080f501fe1f9c0a381150b8e0fcc3df80e10b6201d45d281990aca167429d8a1a814307a409181488137072c4914091999e1b8a006c4c11641002e006800a811f0034159408d801a33b2044c00d138d021e006817e81031cdc5c9872e80f70a0c06c859916de10cc2fb4073884a08942274053801a33ea025c00d05ba106421581b509f213c427582b706e10096025807b004a21d401c840900a5017e006854680a70034029805f023a01cc5558cc480e711e401c814d04d20e6439d405f80de00e402f840f0649017e002805300720ca4059804480a70034037842d1bc20b642a3404b804a015c18f802500ae012c06f8479007210ec204803d0a6a196c3268663095a19842b783d510620efc26a865110320e646948227098e0cb457e843f0136014a02dc01115be0574298404b804a015c18f80250072016c203847904260af401e804b0a6a196c4188663095a0f14399805f00e304d45ac405f8a6a19842b7802909460604387405b8072102423c805b0eb2216a02dc025007211e401e8213057a012c02d875b1139016e1cc80e480972164574803d0e1214c432c85d30cc20f5432d8831080e09a43b6871d0ede1b641118d01077e0f141cc804b074e0e94060832f031a06fc00a4025832600943fd40599a3e23aa012c02501b900be1c987bb0041009601c8059004a10240028007164e347c33184ad0cb2338c1348719004217f468d809702c609b42da8762804b001c02d802f006e001c002802502de0d9401c842d1a2a3784503832b15a20bcc1944025805e0bbc01c80250652017621b8020805f00340b78607005e0474676405b800a256a02cc00710a9011e10e82c1004100be01d8060804b2b4401c806f003603d407f8103021210241428be1182e2fe461a802f0266023c0a8857d02da075c2d383051b5601c2010c121004218b40124021808e008447d404784c2214a010c951000a254c0238007004202044a78951008e001c02c824f0049008602f805b12a2011c00380690cb618ac012805d006e062c3e98a2714422794010818f13f1017602e8951008e001c034865b034e18ac00289530a0a00940ba894c80bf017402d8951008e001c012824f115901764a88059008d016e4a88047000a254c0128059129a001c034865b0c561f4c17c815880b30324408404b8a0a14c432c8ce30952198c25685d30cc215bc32d85cd073210245a48b2b0c6634a4228854b0872021c11e4047929603dc01280df12422544002895315be19842b780471a622532023c5b1129d004e10480128067026c050402b859200e2013cb3d00710096395826910a500360068b5501fe042407a854506fe2e5c55d805b17390036006808d09a100360468b45004a003402c80890056299c5c7808d0b2a16dc04684ff00321efc0b8847d00be15d46ac81b116350096044810d14ce070458d400d811a13fc039801902f635ac0eb85870096003459f8a5714f2009459b400d801a01cc0bd8587009613fc00c81d71ad6022453381c1162a29cc586802586c60c9c29e400d80e635ac0bd85870096011c01284ff0032075c04680c50122299c2a2837909fe14040068a8116da19ac18b805d004e15ec2e58210801b2dc400685771b5600cc54240c5811a2cfc52b8a79166e0ecc0064073811a2d14015ca6701122c6c02c8089025e2c0c015847d15d616cc6ac8dab0aea0c0418b80f1171e01cc0068e0e80b302240468a67168a2e3c58d81c10f5e13045d180c5062e08040468b450382165459780d102ee016411b81ae80b302345a28ddb050a0162044c08d09fe13f40d4808903fa299c5a28b8f01a203bc58181ed038606f43bf877b0ef2130415240ef811a13fc0bc80f281a313fc0eb801901dd022653380fb0112043427f801908fa1404245849f171e2dec0688b030022070c01581910ae6162207dc10d090e299c5c78ba309821ebc0e180fb160502265338b7b021a11f40468b8f01e200e419e808903e62c0c155802b020a2e1413c8b38821b02345a2408980960222082c1c3164501ce581808d168a13fc27e81f3150a29d40de830506b601ca07dc08d09fe05e40fe80f38f7e0062077cb2f03be2c0a055c5a30b91023604680ab02862d545cb810715c502ae055821901a1038e4b7896b0946259a055c4fd1b7902360468b5505262b8a046c1f9011a307c05584fd04be2d2c037890480e30d6c03840d189fe13f411d408d811a07ec26f408d88f2023427e84bd03322e8a046c1f508f2140400884bd174615e410484ff165e03440468859145a28ec133850515be20ac32d818f04d227a43b3844b0ce22b4a046c501002213fc04681db145d023628080110af2064c034865b0cc218ac2b78b6701de03cc071808d10b503ce24a819300d2196c315846d0316297415e81a706ee3664133885681df27b46a289ea81c71da413483e681a3140400884ff01a212ac2508a371172064c034865b0c562dac3d740d189fe140400880ef01a20e8c07140ef860628ca071c8590a0e064c22a80690cb20d1c1178cea81a328a42538a26818b2e3c533803901e2157c1938b70815713940fb81f9154d00e60558039165a23ca01cc0c508f2034401c80ab04ba0e52068c0ab082a00e601c8e0a818b00e40628e0b01a2343c05540d181560e2c28c80d114b22df4102831a81a3) (q (ReplayFast.packedGroup 6 0x19646718019005a00d4133885f0956011e2f08020806b232c4b481ad029d00b640b80a70cc20fa4014c81d02ae200200cc95d12c624cc00c8924801b029c33184ad0cc215bc006804d080a09a401680290d6200d2016c8cd0d6e011a014c6610ade00a40168926808f029c33184ad0cc215bc1f48035008e2594028c065124d011e014803782ae25b201ac95f00ca2492006c0a70cc215bc42d8859001a00a4446402d8cc215bc70b8063094e1b2a014c385079e0bd414a401d870a0f3c04f4007806e0e1437c4001800a001c0a08033000a00440218285046e01a4330856f0cb2338c23c8007000209a400e80690cb2338c330856f0dc21ccc6a181b702220e142518bb30c3204ec014401d8e4a1ccc6988d428003216c42c8ae10282133c202850509520e146798d2f09462bcc6988857087e0e6c0148001167a1bf2003c04304ae001a006ce171a6235e2003c00702860044204801d0071001e094800508f201a4330856f07d2196c4188043050a0044019802100b20144326800d0ca233bc01a80690cb620c467783a30cc612b432c8ce31566001c0238a53086e1eec1ae8cf30059014625e8021025201a433184ad050a037c023805f041201444968e0902c60a7202fc0690cc215bc6c084c5125a129c49240598022026401c8005004201a432d88310022016404b893b0ca213b406f892c80b304a423c8043050a0014023c96d008e24da028cc91094e367a026c937127615e42618e170d020e14492400d906219341e084d709aa194440c8a45076e0e1425384c310b200342994047880a01a432d8ab3106208dc6898565014a349a021c479000a004453a890315b6037c03780690cc215bc02188590caa34c4054404381be01bc03486610ade098447a86551a6233f2020c005028100f61928038806f1284105401f8b7201fa009c409028601f401c40118022001c0f5400982ce000656f86610c0a001c13482730bae36c425980b700a2013400080090336071a008c007144a001c4aa8007006e00444ab8d450026007a01bc007000a256a00fc007013500460028011003e093c01b401f8a5a001c037801f043a008401e80ab01060a6c4ad826d0ac900f6037800700b219646718047000e256a008c0071449002e5ba800a800b00f403486610ade0044002805f00ce21d40208261040e240a020c01100860104002803d00be000c43a8903007a01a4330856f000a240447f8b4311e9017e0028037800e1fea019c0070f521e1c058803700c200cc20287a28067018400880330f5e14d432c8ce300be1eca019c0110f0e14d433086630ade12b434687a10f66099c6c08e09159610f421f8261006501864ca803702521e1c01c8025081201a433086630ade12b434687a108f21ebc130806480bf1e740238772806f037c3b940198b360082003c19300d2196c3158019000e017c0ee4007806e13c415a8006806f064c00c807903ba001c0678061000e006403c81dd006e01a432d862b1b7e0af452e807710b101e601b80690cb618ac003818b08e20af45668ada80c301a432d862b08e20af400387d3006e0d3c53187230e8500de034865b0c56001c00c8037031611c415e80611b7e0d3c05d8a6280c301a432d862b003200dc02fc18b0491007e03082b4800f064c00c846900d2196c3158831000e007c02f828b0c1e054c119808510a1017e00f80190151007e00380690cb620c4315801f05160b2c235815309a608cc073401f803200dc00c80690cb618ac0c581d4800f001c00c891c800f01a4330856f000e24dc008893b1a6224d2003c019015e006401b801f000e08740858ae0803f062c00c80690cb637e4165862b03a9006600c819300d2196c02f80bb14c6065400f85df0f4a01e402f80bb03260064034865b08ae298c01086590a120ea405940798032064c034865b00be02ec0508a6280bf064c034865b003218ac03c819500be006403c8195003e2ac43d68457003206540c985df0f4a0e7c00c819300d2196428480b3845e0d1a03cc007032601a432d801f04f610ac03c8379057a358c0c58df880bf0af452e87ac803f064c034865b1062007c01c8021043600640d3862b000e004449a893b0a0a05d4393401f8166017c05980c9003e064c034865b0c56031202fc05f0193007c0c980690cc2001c1358d428167064c00f801900d2196c31580b301922c946a140c9803e012c0088019032601a432d862b000e11a409b87d314de0b3a062c7d30e8502ce00f8019032601a432d862b0f5e06543e98d1680bf007c1eb8018803f001c21780790166181c0a5801f00bd02ce0038019032601a432d80790176298c0c58d62814306543d64019832601a4330800710b20064135801910b2001c42d8a6f000a217a00cc19300d2196c315834f0316069c42c800708ae297415e837715b5001e00c80c914ea001c034865b0c5629843e9401994ea001c12b819708d200646254093846e1454165808b846e167c49640858a5a024c06640838106021442a8083010a1cb2041c16f1a2a07940b78d150022058c5418021086e195203ac2c500710186030821903da05bc6e940618a8605bc050816f0a8604a4142829b04062c0403c835500c203f4045811f023604ac0928db300a219a4041406182de150c14d8b0103ce1504085829d035609b4503802109ce) (ReplayFast.packedGroup 6 0x3222013c013050500960368000803f004c5c48788803b004c6f58848803710cc6a040199b0a000200bc01315b50056582801382d20002008c02b0bf500360068bc500722f1a007ccb500c62f22006c05f00c232aa005c99d0001001e5e08c47038631aa001c0010a7e342c275842d012200040018007004201bc28f800b001a00042a18ccf157e0694043817902f6146428d8a1903de07ec074856100f500360038a191ac5002e000806f02c2035c00240098a7e0002003c001039a01bc29f8d0b0a3623bc07f804e80070b8c00381cd0076000a003c03f00de00160008d0b0a36013a001c04900790006017800700e20004003806f0086003400e801300b6002a000c007009600840048043000a01bc00180191bfe000422b8037008d002e01b80568013010c003806f0012002c00082570036007c00a839f0042004400b800e803f001c21680288037001c037802100222d4a00ac0430012005412b800b000a001c0378089004200441f5800f189201941cb87ae802b005401040178006115c01b8422802b095c003806f0022321a005c0090086001c0028dff004a095c6444009800e161412b8b56800b001c0028df3005a16c40048007000a002c00f84bd00960084003806f0022000c1ab8cc1068a003a005c033000e01bc188800b004a32d402c801c801721d40034009800a001c0268bd708560b9c1ac84f509d2002c10940058012004c02280330002001c0378005006a19ba003c007003100260268053085e00a2003c029000e1504046804c800f002403a80bb005e00b40228013000e009c00e803502de181c007807315960d2c30f8033106234045b282bd14b20002004c00500ea02ec022802f005a001c0b78607001e01cc004800100ca0b2c2648421041201ac6dc81f3002e21e2004c045005a00bc03a80bb000e05bc3038073001e030405e8013000a08c400d80090a220f64022806705fe00cc25381ad1c2e0db4324845b08ba137400a4067808a01440338020803700bc12b810f0036061a03ac005008a12fc003801300ea007401b860280eb00b40228013000e01d40008131001e0be40014075808a037c039807700ea00ca03bc2ff00a20da40104075894e143402e8d0680e70e5c007404d805e003c026800d000600a4039803308b21284026800d053200241b6800480e7000c007807500de001c290804d001a01dc29082ff00421af4039407780020f4401040758006003c014804d001a0e5c2a0801d056a00840138d2080e701d40288cee80e312c4014406f9a2a1b24014406980b60f82033c4371a820d2415e8a590065019600081950031015e02b82cc802310dc219801080730c6401c4063863a00e2030c3210071017e193803880b70e6401c405985fa00e202bc3ff007101462018038808b0114006404f864600e2026c0450a321572023c00f001218f400e4045805e010e2d8802c80830e4c01c40018002256201bc00101c500d60008bae806700044b0402f800236f2016c001051100a6000828e804f000435f40258002090a00fc0010331007600089468033000442e4013800225ba008c0011439003e000892a801b00044b540098002233a003c0011271001600087b08007259c000c0010022001400385df0005001623c8021000e00440008009069a01a432d842d0cc612b432c8ce315660014019800f175a00640ce80df002600342ec83a906a607fc21982fb00e607841a180cb038a036c04e40198ca2178406982671ae20352007c021000e0004034865b1566001401981151aca00362ef8941128a25241c2894280130104010800d000e01a433184ad0cb2338c11b800100860a1401986e103ae177c0a185650bc217f411f80eb0011003600380690cb2338c00080050bbe01140408730800f0044000815b0049000600e8033000a00440218001000e003400c800f15be1964671801f0946011a00fc033000a00440218001000e003400e800f15be196c5598831003216c401382ff167a29640a182bd0042068c507801e804f00cc002801100860004003800d003a003c2d8802701be1cca013c307007200bc494400f803216c4142896d04d2003c17f8b3d14b2050c15e85350cb612d44188189072e207c010400f8a5a00e44dd83991aaa337410786610cb2198c2b785d3095a060c226845102aa05b42d585a5001e02d413a804f047a1a7a00ec033000a00440218001000e003400c85b1050a216c00e84050a6a196c33086590cc620c42b78ce3095a009c34d88470a1600a401c8d29073235540c18451041e055408c80b5073a16940b6807107ba35fc221402985fe29643e188a8804f128c595803905fe2cf40f1401d8022003402185b110b6001400080070032227402d84a30cc215cc2b7889316560bfc01c4019803216c438485310cc612b4330856f10b20a141348d4312ca1ad406f80508033050c17f89b4801b03540028651001a001c008803315be327c25186610ade34c459580271015003623c8818800f00140198007001a11e44ae8963105a327c40a400d800e003400880df0c35001e00680050002010c0088033000e16c406f8733003a350a003c479014e19841f480070052205a003c00712ca352c4b44007814e19841f488ed000e00dc466400d800a00040218285002200cc02b818b157200342d88de3014e))) (q (ReplayFast.packedGroup 5 0x1ec03e83970775003e00e81950ad9002e0058066801b01b403c807a8017005c0048019000201b40138a8904ee12f403e80230946031c6548c4f17f608cc00e400980020172002c01700f2011417c8038800300b402b83f7004a0084000806b000a002c13082230096145c001804b0752005402d80090866178c014861f0c46013c329856f0926130a005c00307ee016c007800b0f1e1e540068790801f000c0258015008e0036219802b1a81002e1fb820d0016228421980688017000c02d8069098e10cc3238011112500160358021004a015c1fb8019000a1e1401f883f00b6083434a400580060054001806b0002008402b8041004a00642a0805100160bbc002400b87ee099c004803d1006099400387188013016c0158261001a3502000c00100120154399400980020084012800f009601240048433001616bc021400f80060004010802500ae0fdc130814d1132229400d800b80ae010401280190a82014415e8005811e002a000c02100a6000c02b8037008200cc012805b000a30545e48c3301460254000805707ee0c4c0078d41086a10cc05f40558a820232029c003002900a602d844c800700a4001860100a5001e0898006808304240034037820e001a019c0f9000d00c6003810700a90036219804a80170cf4005400180ea0f34000400b801a00da003c073000d002602d80410091001e0058009006600c404184791912021462c81d3040607dc55c80810f5e01c40034083810600c40e8808c806300c40044085808202043d789eb035a2372041c4790e66322402d80330011020602d8c8880e30104009401d803a217a009c01300e2238201bc00f195900165fb8c89020200dc6448bf701fe0094002403797ee322407f80371791004e009808a80ff004c049407d8026353203dc013015101e600980ac80ef004c0dd400182fa000203ac0b9000101ce308800080e3004c2cf406f80262e02036c0130ff501ae009890280cf004c53a406581860002031c013185101860098b6e80bf004c403405d8026195202cc0130e41015e33a800080ab04f400040539a160002028c5190001013e009899e809b004c47a404b802623e2024c013130d011e009886a808b004c48040438026269201fc013106d00f600988d48077004c45d4039802623f201bc00100aa10741a0833f055215540004035961e0002019c41d000100be009879c805b3574000402988360002012cd110001007e01480250c4615bc016826f003e11e4422820d098d00b6009847910e234bc42c402580520054012805d0899009600983f9004a36ba014c02919410096012805080530004009854901da) (q (ReplayFast.packedGroup 3 0x6b462e40038012002c035801700020064013818b000e098401d802f00c6000c1f680608007000c017806b0012002c00b80010032009c003806306ca098401d8271002a099c018800500260bdc03f8131001e2abc6174005802e098402f8009000a01aa003c00304c2006401d802f002a017c02c833900de00c400883650036001c2a6401b800600e417b804d0596324a008c0df0021005e035800900320004017801d0036005c03b401b871a0ce401f40178062000c00c8001003a009c0048c2d194e112400f40118006067c52c8065055200d4178400b80d6019c0058009002e004417c807c8023000c00580150012) (ReplayFast.packedGroup 1 0x8f2005c004806b00160064000802704c2016402f802f0076001c00184690022003455c8061072e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21375 : (runProg 6 (evenMask 217) (s21375,get4 s21375 0) p21375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h48 h52 h64 h76 h84 h87 h90 h93 h104 h109 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s21375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5208 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5782,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u48 Z2248 48),(R (R Z7236 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3689⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z5360 u90 90),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u87 Z1597 87),(R Z6082 u104 104),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2632,(R (R Z7754 u28 28) u104 104),Z2632,Z2632⟩,Z4069⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1787,(R Z6364 u28 28),Z1787,Z1787⟩,(R u126 (R u121 Z2997 121) 126),(R Z4943 u90 90)⟩,⟨⟨(R u65 Z851 65),Z5597,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z6660,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5264 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R (R Z5828 u109 109) u117 117),Z1235,Z1235⟩,⟨Z2310,Z7400,Z2310,Z2310⟩,Z3760⟩,⟨⟨Z387,(R Z5384 u90 90),Z387,Z387⟩,⟨(R u1 Z1663 1),(R (R Z6164 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2826,(R (R (R Z7789 u52 52) u104 104) u116 116),Z2826,Z2826⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z5534 u29 29) u93 93) u109 109),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1825,Z6452,Z1825,Z1825⟩,(R u121 Z3055 121),(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5642,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6708 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443,(R (R (R Z5104 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5319 u90 90) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1369,(R Z5869 u117 117),Z1369,Z1369⟩,⟨Z2413,(R Z7512 u28 28),Z2413,Z2413⟩,Z3823⟩,⟨⟨Z460,(R (R Z5421 u29 29) u93 93),Z460,Z460⟩,⟨Z1718,Z6236,Z1718,Z1718⟩,⟨Z2888,(R Z7841 u111 111),Z2888,Z2888⟩,Z4425⟩,⟨⟨Z689,(R (R Z5554 u29 29) u93 93),Z689,Z689⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6516 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u126 (R u121 Z3151 121) 126),Z4986⟩,⟨⟨Z976,Z5679,Z976,Z976⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6839 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3521,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5340 u90 90),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6008,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2541 121),(R (R Z7632 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩,⟨⟨(R u76 Z522 76),Z5463,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1752,Z6300,Z1752,Z1752⟩,(R u121 Z2950 121),(R (R Z4923 u29 29) u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z5579 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,(R Z6584 u104 104),Z1931,Z1931⟩,Z3320,(R Z5035 u109 109)⟩,⟨⟨Z1082,Z5724,Z1082,Z1082⟩,⟨Z2200,(R (R Z7032 u52 52) u116 116),Z2200,Z2200⟩,Z3635,(R Z5182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5223 u29 29) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1182,Z5787,Z1182,Z1182⟩,⟨(R u48 Z2259 48),Z7261,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3712⟩,⟨⟨(R u7 Z315 7),(R Z5364 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1614,Z6104,Z1614,Z1614⟩,⟨Z2659,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z2659,Z2659⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u76 Z592 76),(R (R Z5521 u29 29) u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1793,(R Z6412 u28 28),Z1793,Z1793⟩,(R u57 Z3021 57),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z859,Z5608,Z859,Z859⟩,⟨(R u7 Z1995 7),Z6672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3386,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5302,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1276 121),(R (R Z5834 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7457,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3775⟩,⟨⟨(R u65 Z415 65),(R Z5389 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z6180,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2833,(R (R Z7796 u52 52) u116 116),Z2833,Z2833⟩,(R (R Z4385 u29 29) u93 93)⟩,⟨⟨Z652,(R (R Z5539 u29 29) u93 93),Z652,Z652⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,(R u121 Z3059 121),(R (R Z4970 u29 29) u93 93)⟩,⟨⟨Z917,Z5650,Z917,Z917⟩,⟨(R u57 Z2095 57),Z6779,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471,(R (R (R Z5109 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1376,Z5960,Z1376,Z1376⟩,⟨(R u48 Z2463 48),(R (R Z7528 u28 28) u111 111),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3828⟩,⟨⟨(R u76 Z470 76),(R (R Z5426 u29 29) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1726,Z6252,Z1726,Z1726⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R Z7848 u52 52) u104 104) u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,Z4707⟩,⟨⟨(R Z702 u94 94),(R (R Z5558 u29 29) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1888,Z6532,Z1888,Z1888⟩,Z3211,Z4991⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5698 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2166,(R (R (R Z6876 u52 52) u104 104) u116 116),Z2166,Z2166⟩,Z3547,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5344 u90 90) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z6024 u52 52) u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2560,(R (R Z7683 u52 52) u116 116),Z2560,Z2560⟩,Z3875⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5487 u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1756,Z6328,Z1756,Z1756⟩,(R u121 Z2955 121),Z4927⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6596 u52 52) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3324,Z5048⟩,⟨⟨Z1114,(R Z5743 u117 117),Z1114,Z1114⟩,⟨Z2224,Z7055,Z2224,Z2224⟩,Z3647,(R Z5190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5227 u29 29) u93 93) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u23 23),Z5805,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2276,(R (R Z7276 u52 52) u116 116),Z2276,Z2276⟩,Z3722⟩,⟨⟨(R u7 Z337 7),(R Z5372 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1640,Z6120,Z1640,Z1640⟩,⟨Z2665,(R (R (R Z7768 u28 28) u52 52) u116 116),Z2665,Z2665⟩,(R Z4147 u84 84)⟩,⟨⟨(R u76 Z597 76),(R (R Z5526 u29 29) u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1815 u67 67),Z6424,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u57 Z3031 57),(R (R Z4952 u29 29) u93 93)⟩,⟨⟨Z875,Z5615,Z875,Z875⟩,⟨(R u48 Z2038 48),(R (R (R Z6684 u52 52) u104 104) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3415,(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5309 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1294 30),Z5856,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2396 u109 109) u112 112),(R (R Z7472 u52 52) u116 116),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3782⟩,⟨⟨(R u65 Z424 65),(R Z5406 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),(R Z6196 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2842,(R (R (R Z7815 u52 52) u111 111) u116 116),Z2842,Z2842⟩,(R (R Z4401 u29 29) u93 93)⟩,⟨⟨Z657,(R (R (R Z5543 u29 29) u93 93) u109 109),Z657,Z657⟩,⟨Z1846,(R (R Z6488 u52 52) u116 116),Z1846,Z1846⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4975 u29 29) u93 93) u117 117)⟩,⟨⟨(R Z940 u23 23),Z5661,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2117 121),Z6802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3498,(R (R (R Z5113 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1391,Z5976,Z1391,Z1391⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R Z7576 u52 52) u116 116),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3833⟩,⟨⟨(R u76 Z481 76),(R (R Z5430 u29 29) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1735,Z6268,Z1735,Z1735⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R Z4907 u29 29) u84 84) u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z6552 u28 28) u104 104),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R (R Z3234 u61 61) u64 64),(R Z5008 u117 117)⟩,⟨⟨(R (R Z1047 u23 23) u29 29),(R Z5704 u117 117),(R (R Z1047 u23 23) u29 29),(R (R Z1047 u23 23) u29 29)⟩,⟨Z2185,(R (R Z6899 u52 52) u116 116),Z2185,Z2185⟩,Z3569,(R Z5148 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5349 u90 90),Z269,Z269⟩,⟨Z1572,Z6048,Z1572,Z1572⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7721 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3883⟩,⟨⟨(R u76 Z578 76),Z5507,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1760,Z6336,Z1760,Z1760⟩,(R u121 Z2959 121),(R Z4933 u117 117)⟩,⟨⟨Z811,Z5587,Z811,Z811⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6622 u52 52) u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3337,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z5750,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2239,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2239,Z2239⟩,Z3656,(R Z5196 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5232 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1210 87),Z5814,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u76 Z2283 76),(R (R Z7292 u52 52) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3739⟩,⟨⟨(R u7 Z341 7),(R Z5379 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6148,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7780 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4271 u90 90)⟩,⟨⟨(R Z620 u29 29),(R (R Z5530 u29 29) u93 93),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1819,(R Z6440 u111 111),Z1819,Z1819⟩,(R u121 Z3045 121),Z4960⟩,⟨⟨Z885,(R Z5627 u109 109),Z885,Z885⟩,⟨(R u48 Z2047 48),(R (R Z6696 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3425,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5315 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,(R Z5864 u117 117),Z1358,Z1358⟩,⟨(R u48 Z2407 48),(R Z7491 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3801⟩,⟨⟨Z436,(R Z5416 u90 90),Z436,Z436⟩,⟨(R u65 Z1704 65),(R Z6224 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u87 Z2858 87),(R (R (R Z7830 u52 52) u111 111) u116 116),(R u87 Z2858 87),(R u87 Z2858 87)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨Z679,(R (R Z5549 u29 29) u93 93),Z679,Z679⟩,⟨(R (R Z1865 u104 104) u116 116),Z6504,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z3119 u116 116) u128 128),Z4979⟩,⟨⟨(R u87 Z961 87),Z5670,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2131 u109 109),(R (R Z6816 u52 52) u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3505,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1427,Z5988,Z1427,Z1427⟩,⟨(R u57 Z2518 57),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩,⟨⟨(R Z514 u12 12),(R Z5446 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1744,(R Z6284 u111 111),Z1744,Z1744⟩,(R u57 Z2946 57),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u7 Z719 7),(R (R Z5575 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z6568 u28 28),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R (R Z3260 u111 111) u128 128),Z5018⟩,⟨⟨Z1077,Z5708,Z1077,Z1077⟩,⟨Z2189,(R Z6993 u28 28),Z2189,Z2189⟩,Z3610,(R (R Z5169 u84 84) u109 109)⟩⟩,⟨⟨⟨Z293,(R Z5353 u90 90),Z293,Z293⟩,⟨(R (R Z1579 u23 23) u29 29),Z6058,(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,⟨(R Z2611 u118 118),(R Z7742 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4057 u90 90)⟩,⟨⟨(R u76 Z582 76),(R (R Z5512 u29 29) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1764,Z6348,Z1764,Z1764⟩,(R u121 Z2963 121),(R Z4939 u90 90)⟩,⟨⟨(R u65 Z840 65),Z5593,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6644 u111 111),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3353,(R Z5067 u84 84)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5764 u109 109) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u48 Z2243 48),(R (R Z7168 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3671,(R Z5203 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5216,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5783 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u48 Z2253 48),(R (R Z7246 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3707⟩,⟨⟨(R Z298 u69 69),(R Z5361 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z6092 u111 111),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R Z2634 u52 52),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u76 Z589 76),(R (R Z5518 u29 29) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1788,(R (R Z6394 u52 52) u116 116),Z1788,Z1788⟩,Z3018,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨(R u65 Z853 65),Z5599,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z6664 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5267,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1239 57),(R Z5829 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7412,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3761⟩,⟨⟨(R u1 Z389 1),(R Z5385 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z6168,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2827,(R Z7791 u111 111),Z2827,Z2827⟩,(R (R Z4373 u29 29) u93 93)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5536 u29 29) u93 93),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1827,(R Z6456 u28 28),Z1827,Z1827⟩,(R u121 Z3056 121),(R (R Z4967 u29 29) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5644,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R (R Z6710 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3447,(R (R (R Z5105 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5322 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1372,(R Z5871 u117 117),Z1372,Z1372⟩,⟨Z2427,Z7518,Z2427,Z2427⟩,Z3824⟩,⟨⟨(R Z461 u12 12),(R (R Z5422 u29 29) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1720,Z6240,Z1720,Z1720⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7842 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4427⟩,⟨⟨Z696,(R (R (R Z5555 u29 29) u93 93) u117 117),Z696,Z696⟩,⟨Z1871,(R Z6524 u111 111),Z1871,Z1871⟩,(R u126 Z3198 126),(R Z4987 u117 117)⟩,⟨⟨Z982,(R (R Z5683 u109 109) u117 117),Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3524,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5341 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6012 u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2542 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3863⟩,⟨⟨(R u76 Z523 76),Z5472,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1753,Z6304,Z1753,Z1753⟩,(R u121 Z2951 121),Z4924⟩,⟨⟨Z758,(R (R Z5580 u29 29) u93 93),Z758,Z758⟩,⟨Z1937,Z6588,Z1937,Z1937⟩,Z3321,Z5044⟩,⟨⟨Z1088,(R Z5727 u109 109),Z1088,Z1088⟩,⟨Z2207,(R (R Z7036 u52 52) u116 116),Z2207,Z2207⟩,Z3642,(R Z5186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5224 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1195,Z5788,Z1195,Z1195⟩,⟨Z2270,(R Z7262 u111 111),Z2270,Z2270⟩,Z3713⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5365 u90 90) u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u30 Z1620 30),Z6108,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2660 u116 116),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u76 Z593 76),(R (R Z5522 u29 29) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,(R u57 Z3022 57),(R Z4949 u90 90)⟩,⟨⟨Z864,Z5611,Z864,Z864⟩,⟨(R u7 Z1996 7),(R (R Z6678 u104 104) u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3388,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5303 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1277 121),(R Z5836 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),(R Z7458 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3776⟩,⟨⟨(R u65 Z418 65),(R (R Z5392 u90 90) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),Z6184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2836,(R (R Z7801 u52 52) u116 116),Z2836,Z2836⟩,(R (R Z4387 u29 29) u93 93)⟩,⟨⟨Z653,(R (R Z5540 u29 29) u93 93),Z653,Z653⟩,⟨Z1836,(R Z6476 u104 104),Z1836,Z1836⟩,(R u121 Z3060 121),(R (R (R Z4971 u29 29) u93 93) u109 109)⟩,⟨⟨Z919,Z5653,Z919,Z919⟩,⟨(R u57 Z2099 57),Z6780,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3473,(R (R (R Z5110 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,Z5964,Z1388,Z1388⟩,⟨(R u48 Z2472 48),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3829⟩,⟨⟨Z473,(R (R (R Z5427 u29 29) u93 93) u117 117),Z473,Z473⟩,⟨Z1729,(R Z6256 u28 28),Z1729,Z1729⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z7849 u52 52) u111 111) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z4717 u117 117)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5560 u29 29) u93 93) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1893,(R Z6534 u28 28),Z1893,Z1893⟩,Z3231,Z4997⟩,⟨⟨Z1023,Z5699,Z1023,Z1023⟩,⟨Z2173,(R (R Z6879 u52 52) u116 116),Z2173,Z2173⟩,Z3550,(R (R Z5144 u84 84) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5346 u90 90),Z247,Z247⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6028,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7688 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u76 Z574 76),Z5498,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1757,(R Z6330 u104 104),Z1757,Z1757⟩,(R u121 Z2956 121),Z4928⟩,⟨⟨(R u48 Z778 48),(R (R Z5584 u29 29) u93 93),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6604,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3326,Z5050⟩,⟨⟨(R Z1123 u94 94),Z5744,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2230,Z7057,Z2230,Z2230⟩,Z3649,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5229 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1205 u23 23),Z5806,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u76 Z2277 76),(R (R Z7281 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3735⟩,⟨⟨(R u7 Z338 7),(R Z5373 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1649,Z6124,Z1649,Z1649⟩,⟨Z2731,(R (R Z7774 u52 52) u116 116),Z2731,Z2731⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u76 Z598 76),(R (R Z5527 u29 29) u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6428,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u57 Z3032 57),Z4954⟩,⟨⟨Z877,Z5619,Z877,Z877⟩,⟨(R u48 Z2041 48),(R Z6688 u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3417,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5312,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1305 30),(R Z5857 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u48 Z2402 48),(R (R (R Z7481 u52 52) u104 104) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3784⟩,⟨⟨(R u65 Z427 65),(R Z5407 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),Z6200,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2849 u23 23),(R (R Z7817 u52 52) u116 116),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z663,(R (R Z5546 u29 29) u93 93),Z663,Z663⟩,⟨Z1848,Z6492,Z1848,Z1848⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4976 u29 29) u93 93)⟩,⟨⟨(R Z942 u23 23),Z5663,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2119 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3500,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5332 u29 29) u90 90) u93 93) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1392,Z5980,Z1392,Z1392⟩,⟨Z2507,(R Z7578 u28 28),Z2507,Z2507⟩,Z3835⟩,⟨⟨Z484,Z5434,Z484,Z484⟩,⟨Z1740,Z6272,Z1740,Z1740⟩,(R u57 Z2939 57),(R Z4908 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5565 u29 29) u93 93) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z6560 u28 28) u111 111),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3255,Z5009⟩,⟨⟨(R (R Z1049 u23 23) u29 29),Z5705,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨Z2186,Z6967,Z2186,Z2186⟩,Z3572,(R Z5151 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5350 u90 90),Z270,Z270⟩,⟨(R (R Z1574 u23 23) u29 29),Z6050,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨Z2596,(R (R (R Z7725 u52 52) u104 104) u116 116),Z2596,Z2596⟩,Z3884⟩,⟨⟨(R u76 Z579 76),(R (R Z5509 u29 29) u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1761,(R Z6338 u111 111),Z1761,Z1761⟩,(R u121 Z2960 121),Z4936⟩,⟨⟨(R u1 Z814 1),Z5588,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6628,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3341,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z5755,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2240 u111 111),(R (R Z7143 u52 52) u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3658,(R Z5197 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5233 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1217 87),Z5815,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u76 Z2284 76),(R (R Z7341 u52 52) u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3756⟩,⟨⟨(R u7 Z342 7),(R Z5380 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6156,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7785 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4309 u90 90)⟩,⟨⟨Z621,(R (R Z5531 u29 29) u93 93),Z621,Z621⟩,⟨Z1820,(R (R Z6442 u52 52) u116 116),Z1820,Z1820⟩,(R u121 Z3046 121),Z4961⟩,⟨⟨Z889,(R Z5629 u109 109),Z889,Z889⟩,⟨(R u48 Z2050 48),Z6700,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3427,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5316 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1363 u28 28),(R Z5865 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2408 48),(R Z7496 u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3803⟩,⟨⟨Z440,(R (R Z5418 u29 29) u93 93),Z440,Z440⟩,⟨Z1706,(R (R Z6226 u52 52) u116 116),Z1706,Z1706⟩,⟨(R u87 Z2860 87),(R (R Z7832 u52 52) u116 116),(R u87 Z2860 87),(R u87 Z2860 87)⟩,(R (R Z4419 u29 29) u93 93)⟩,⟨⟨Z680,(R (R Z5550 u29 29) u93 93),Z680,Z680⟩,⟨(R Z1866 u104 104),Z6508,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z3120 u128 128),Z4980⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5671,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2136,(R Z6829 u28 28),Z2136,Z2136⟩,Z3512,(R Z5118 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5337 u29 29) u90 90) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5992 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2521 57),(R (R Z7603 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3859⟩,⟨⟨(R Z515 u12 12),(R Z5450 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1746,(R (R Z6288 u52 52) u116 116),Z1746,Z1746⟩,(R u57 Z2947 57),(R Z4920 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5576 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z6572,Z1924,Z1924⟩,(R (R Z3261 u111 111) u128 128),Z5020⟩,⟨⟨(R u30 Z1078 30),(R Z5713 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2194,(R Z6995 u28 28),Z2194,Z2194⟩,Z3611,(R (R Z5170 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5354 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1584 87),Z6060,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7743 u28 28) u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1765,Z6352,Z1765,Z1765⟩,(R u121 Z2964 121),(R Z4940 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5594 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R (R Z6646 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3357,(R Z5068 u84 84)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5777,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2244,(R (R Z7172 u52 52) u116 116),Z2244,Z2244⟩,Z3672,(R (R Z5204 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5221,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5785 u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u48 Z2254 48),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3708⟩,⟨⟨(R u7 Z304 7),(R Z5362 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1606,(R (R Z6094 u52 52) u116 116),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R (R Z7759 u28 28) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u76 Z590 76),(R (R Z5519 u29 29) u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1790,Z6404,Z1790,Z1790⟩,(R u57 Z3019 57),(R Z4946 u90 90)⟩,⟨⟨(R u65 Z854 65),Z5602,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R (R Z6666 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,Z5276,Z35,Z35⟩,⟨(R u57 Z1250 57),(R Z5831 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7451 u28 28) u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3762⟩,⟨⟨(R u1 Z392 1),(R Z5387 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z6172,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2828,(R (R Z7792 u52 52) u116 116),Z2828,Z2828⟩,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5537 u29 29) u93 93),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1829,Z6460,Z1829,Z1829⟩,(R u121 Z3057 121),(R (R Z4968 u29 29) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5647 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R (R Z6712 u52 52) u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3469,(R (R (R Z5106 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5324 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1373,Z5872,Z1373,Z1373⟩,⟨(R u48 Z2459 48),(R (R Z7520 u52 52) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3826⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5423 u29 29) u93 93) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1723,Z6244,Z1723,Z1723⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7844 u52 52) u104 104) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4555⟩,⟨⟨(R Z699 u94 94),(R (R Z5556 u29 29) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1879,(R (R Z6526 u52 52) u116 116),Z1879,Z1879⟩,(R u126 Z3205 126),Z4989⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5684 u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6861 u52 52) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3545,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5342 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6020 u111 111),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2547 121),(R (R Z7671 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩,⟨⟨(R u76 Z529 76),Z5476,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1754,Z6308,Z1754,Z1754⟩,(R u121 Z2953 121),Z4925⟩,⟨⟨(R u48 Z762 48),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6592 u111 111),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3322,Z5046⟩,⟨⟨(R u30 Z1093 30),(R (R Z5728 u109 109) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2210,(R (R Z7051 u52 52) u116 116),Z2210,Z2210⟩,Z3644,(R (R Z5188 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5225 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1200,(R Z5790 u109 109),Z1200,Z1200⟩,⟨Z2271,(R (R Z7263 u52 52) u116 116),Z2271,Z2271⟩,Z3716⟩,⟨⟨(R u7 Z335 7),(R Z5368 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,Z6112,Z1637,Z1637⟩,⟨(R Z2661 u116 116),(R (R (R (R Z7766 u28 28) u52 52) u111 111) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R (R Z4133 u29 29) u84 84) u93 93)⟩,⟨⟨(R u76 Z594 76),(R (R Z5523 u29 29) u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6418,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u57 Z3029 57),(R Z4950 u90 90)⟩,⟨⟨Z866,Z5612,Z866,Z866⟩,⟨(R u7 Z1997 7),(R (R Z6680 u104 104) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3390,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5304,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5853 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2393 126),(R (R Z7459 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3778⟩,⟨⟨(R u65 Z421 65),(R (R Z5394 u90 90) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),Z6188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2837,(R (R (R Z7810 u52 52) u104 104) u116 116),Z2837,Z2837⟩,(R (R (R Z4389 u29 29) u93 93) u109 109)⟩,⟨⟨Z654,(R (R Z5541 u29 29) u93 93),Z654,Z654⟩,⟨(R Z1839 u52 52),(R Z6484 u111 111),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3071,(R (R Z4973 u29 29) u93 93)⟩,⟨⟨Z926,(R Z5655 u109 109),Z926,Z926⟩,⟨(R u57 Z2102 57),Z6782,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3489,(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R Z7555 u52 52) u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3830⟩,⟨⟨(R u76 Z477 76),(R (R Z5428 u29 29) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1731,Z6260,Z1731,Z1731⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7851 u52 52) u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4904 u84 84)⟩,⟨⟨(R Z704 u94 94),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1894,(R Z6536 u28 28),Z1894,Z1894⟩,(R (R Z3232 u61 61) u64 64),Z4999⟩,⟨⟨(R (R Z1044 u23 23) u29 29),Z5701,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z2177,(R (R (R Z6881 u52 52) u111 111) u116 116),Z2177,Z2177⟩,Z3564,(R Z5145 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5347 u90 90),Z267,Z267⟩,⟨Z1553,Z6036,Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u76 Z575 76),Z5502,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1758,(R Z6332 u104 104),Z1758,Z1758⟩,(R u121 Z2957 121),(R Z4929 u109 109)⟩,⟨⟨(R Z779 u12 12),(R (R Z5585 u29 29) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1957,(R Z6610 u104 104),Z1957,Z1957⟩,Z3328,(R Z5051 u117 117)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z5746,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2237 u111 111),(R (R Z7116 u52 52) u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3651,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5230 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1206 u23 23),Z5810,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u76 Z2278 76),(R (R (R Z7285 u52 52) u104 104) u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3737⟩,⟨⟨(R u7 Z339 7),(R (R Z5374 u90 90) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1653 u94 94),Z6128,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2732,Z7778,Z2732,Z2732⟩,(R Z4261 u90 90)⟩,⟨⟨Z599,(R (R (R Z5528 u29 29) u93 93) u117 117),Z599,Z599⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6430 u104 104),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u57 Z3033 57),Z4955⟩,⟨⟨Z879,Z5623,Z879,Z879⟩,⟨Z2042,(R Z6690 u111 111),Z2042,Z2042⟩,Z3422,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5859 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2403 48),(R (R Z7484 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3787⟩,⟨⟨(R u65 Z428 65),(R Z5409 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1701 65),Z6212,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2850 u23 23),(R (R (R Z7825 u52 52) u104 104) u116 116),(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1853,Z6500,Z1853,Z1853⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R Z943 u23 23),(R Z5668 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u121 Z2123 121),(R Z6808 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3501,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5334 u29 29) u90 90) u93 93),Z141,Z141⟩,⟨Z1393,Z5984,Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7584,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩,⟨⟨(R Z491 u90 90),Z5437,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1741,(R Z6276 u104 104),Z1741,Z1741⟩,(R u57 Z2940 57),(R Z4910 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R (R Z3258 u111 111) u128 128),Z5016⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5706,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2187,(R (R Z6969 u52 52) u116 116),Z2187,Z2187⟩,Z3575,(R Z5155 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5351 u90 90),Z290,Z290⟩,⟨(R (R Z1577 u23 23) u29 29),Z6052,(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7728 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3885⟩,⟨⟨(R u76 Z580 76),(R (R Z5510 u29 29) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1762,(R Z6340 u111 111),Z1762,Z1762⟩,(R u121 Z2961 121),(R Z4937 u90 90)⟩,⟨⟨(R u1 Z817 1),Z5589,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6632,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3351,(R Z5061 u84 84)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5758,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2241 u111 111),(R (R Z7156 u52 52) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3663,(R Z5198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5234 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1223,Z5816,Z1223,Z1223⟩,⟨(R u76 Z2288 76),(R (R (R Z7360 u28 28) u52 52) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3757⟩,⟨⟨(R u7 Z343 7),(R Z5381 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6160 u111 111),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7787 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R Z623 u29 29),(R (R Z5532 u29 29) u93 93),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1822,(R (R Z6444 u52 52) u116 116),Z1822,Z1822⟩,(R u121 Z3047 121),(R Z4962 u117 117)⟩,⟨⟨Z897,(R Z5631 u109 109),Z897,Z897⟩,⟨Z2053,(R (R (R Z6702 u52 52) u111 111) u116 116),Z2053,Z2053⟩,Z3428,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5317 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1364 u28 28),Z5866,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2409 48),Z7497,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3805⟩,⟨⟨Z450,(R (R Z5419 u29 29) u93 93),Z450,Z450⟩,⟨Z1712,(R (R Z6228 u52 52) u116 116),Z1712,Z1712⟩,⟨(R (R Z2872 u103 103) u117 117),(R (R (R Z7835 u52 52) u104 104) u116 116),(R (R Z2872 u103 103) u117 117),(R (R Z2872 u103 103) u117 117)⟩,Z4421⟩,⟨⟨Z683,(R (R (R Z5551 u29 29) u93 93) u109 109),Z683,Z683⟩,⟨(R (R Z1867 u104 104) u116 116),Z6512,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3121 u116 116),(R Z4983 u109 109)⟩,⟨⟨Z971,(R Z5672 u109 109),Z971,Z971⟩,⟨Z2151,Z6835,Z2151,Z2151⟩,Z3517,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5338 u29 29) u90 90) u93 93),Z164,Z164⟩,⟨(R u76 Z1439 76),Z5996,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2522 57),(R (R (R Z7625 u52 52) u104 104) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3860⟩,⟨⟨(R Z517 u12 12),Z5461,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1749,Z6292,Z1749,Z1749⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4921 u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,Z6576,Z1925,Z1925⟩,Z3318,(R Z5021 u109 109)⟩,⟨⟨Z1079,Z5714,Z1079,Z1079⟩,⟨Z2196,(R (R Z6996 u28 28) u104 104),Z2196,Z2196⟩,Z3613,(R (R Z5171 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5355 u90 90) u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1586,Z6068,Z1586,Z1586⟩,⟨Z2613,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2613,Z2613⟩,(R (R Z4065 u29 29) u93 93)⟩,⟨⟨(R u76 Z584 76),(R (R Z5515 u29 29) u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1773,Z6356,Z1773,Z1773⟩,(R u126 (R u121 Z2992 121) 126),(R Z4941 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5595,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z6652,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5779 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2245,(R (R Z7200 u52 52) u116 116),Z2245,Z2245⟩,Z3675,(R Z5206 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5222 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5786,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2256,Z7258,Z2256,Z2256⟩,Z3710⟩,⟨⟨(R u7 Z308 7),(R Z5363 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u30 Z1609 30),Z6100,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2658,(R (R (R Z7760 u28 28) u104 104) u111 111),Z2658,Z2658⟩,(R Z4123 u84 84)⟩,⟨⟨(R u76 Z591 76),(R (R Z5520 u29 29) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1791,Z6408,Z1791,Z1791⟩,(R u57 Z3020 57),(R Z4947 u90 90)⟩,⟨⟨(R u65 Z856 65),Z5605,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R (R Z6668 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5301,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1251 57),(R (R Z5832 u109 109) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7456 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R u1 Z398 1),(R Z5388 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1674 1),Z6176,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2830,(R (R (R Z7794 u52 52) u111 111) u116 116),Z2830,Z2830⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R Z5538 u29 29) u93 93) u117 117),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1831,Z6468,Z1831,Z1831⟩,(R u121 Z3058 121),(R (R Z4969 u29 29) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5648 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2093 57),(R Z6726 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3470,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5326 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1375,Z5956,Z1375,Z1375⟩,⟨(R u48 Z2461 48),(R Z7522 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3827⟩,⟨⟨(R u76 Z467 76),(R (R Z5425 u29 29) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1724,Z6248,Z1724,Z1724⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R (R Z7846 u52 52) u104 104) u111 111) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4603⟩,⟨⟨(R Z701 u94 94),(R (R Z5557 u29 29) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1885,(R (R Z6528 u52 52) u116 116),Z1885,Z1885⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z4990⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5686 u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2164,(R (R Z6867 u52 52) u116 116),Z2164,Z2164⟩,Z3546,(R Z5138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5343 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z6022 u52 52) u116 116),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2548 121),(R (R Z7676 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩,⟨⟨Z535,Z5480,Z535,Z535⟩,⟨Z1755,Z6316,Z1755,Z1755⟩,(R u121 Z2954 121),Z4926⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6594 u52 52) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3323,(R Z5047 u117 117)⟩,⟨⟨Z1108,(R Z5729 u109 109),Z1108,Z1108⟩,⟨Z2212,Z7054,Z2212,Z2212⟩,Z3645,(R (R Z5189 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5226 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1201,(R Z5793 u109 109),Z1201,Z1201⟩,⟨(R u76 Z2272 76),(R (R Z7270 u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3719⟩,⟨⟨(R u7 Z336 7),(R Z5370 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1638,Z6116,Z1638,Z1638⟩,⟨(R Z2663 u116 116),(R (R Z7767 u28 28) u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4145 u84 84)⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5524 u29 29) u93 93) u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6420,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z3030 57),(R Z4951 u90 90)⟩,⟨⟨Z868,Z5614,Z868,Z868⟩,⟨Z2036,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2036,Z2036⟩,Z3413,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1293 30),Z5854,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2394 126),(R (R Z7466 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3780⟩,⟨⟨(R u65 Z422 65),(R (R Z5396 u90 90) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),Z6192,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2839,(R (R Z7813 u52 52) u116 116),Z2839,Z2839⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R u30 Z655 30),(R (R Z5542 u29 29) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1844 u52 52),(R (R Z6486 u52 52) u116 116),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R Z938 u23 23),(R Z5659 u117 117),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2112 121),(R Z6796 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3491,(R (R (R Z5112 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1390,Z5972,Z1390,Z1390⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R Z7566 u52 52) u116 116),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3831⟩,⟨⟨(R u76 Z479 76),(R (R Z5429 u29 29) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1734,Z6264,Z1734,Z1734⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z7852 u52 52) u111 111) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R Z6548 u28 28),Z1897,Z1897⟩,(R (R Z3233 u61 61) u64 64),Z5007⟩,⟨⟨(R Z1046 u23 23),(R Z5702 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2183,(R (R Z6883 u52 52) u116 116),Z2183,Z2183⟩,Z3568,(R Z5146 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5348 u90 90) u117 117),Z268,Z268⟩,⟨Z1560,Z6044,Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7716 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R u76 Z577 76),(R Z5505 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1759,Z6334,Z1759,Z1759⟩,(R u121 Z2958 121),Z4932⟩,⟨⟨(R u76 Z796 76),(R (R Z5586 u29 29) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1968,(R Z6612 u104 104),Z1968,Z1968⟩,Z3335,(R Z5053 u117 117)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z5749 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2238 u111 111),(R (R Z7126 u52 52) u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3653,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1207 u23 23),(R Z5811 u117 117),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2282,(R (R Z7288 u52 52) u116 116),Z2282,Z2282⟩,Z3738⟩,⟨⟨(R u7 Z340 7),(R Z5377 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6136,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2735,(R Z7779 u111 111),Z2735,Z2735⟩,(R Z4269 u90 90)⟩,⟨⟨Z606,(R (R Z5529 u29 29) u93 93),Z606,Z606⟩,⟨Z1818,(R Z6432 u104 104),Z1818,Z1818⟩,(R u57 Z3034 57),Z4956⟩,⟨⟨Z882,(R Z5626 u109 109),Z882,Z882⟩,⟨(R u48 Z2044 48),(R (R Z6694 u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3424,(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5314 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1341,Z5861,Z1341,Z1341⟩,⟨(R u48 Z2404 48),(R (R (R Z7486 u52 52) u111 111) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3789⟩,⟨⟨(R u65 Z431 65),(R Z5411 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z6220,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2856,(R (R Z7828 u52 52) u116 116),Z2856,Z2856⟩,(R (R Z4409 u29 29) u93 93)⟩,⟨⟨(R u30 Z666 30),(R (R Z5548 u29 29) u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1859,Z6502,Z1859,Z1859⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4978 u29 29) u93 93)⟩,⟨⟨Z958,Z5669,Z958,Z958⟩,⟨(R u121 Z2125 121),Z6814,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3503,(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z157,(R (R (R Z5335 u29 29) u90 90) u93 93),Z157,Z157⟩,⟨(R u76 Z1426 76),Z5986,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2512 57),(R (R Z7586 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩,⟨⟨Z493,Z5443,Z493,Z493⟩,⟨Z1743,Z6280,Z1743,Z1743⟩,(R u57 Z2945 57),(R Z4911 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5574 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z6564 u28 28) u52 52) u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R Z3259 u128 128),(R Z5017 u117 117)⟩,⟨⟨Z1076,Z5707,Z1076,Z1076⟩,⟨Z2188,(R Z6987 u104 104),Z2188,Z2188⟩,Z3609,(R Z5163 u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5352 u90 90),Z291,Z291⟩,⟨(R Z1578 u23 23),Z6056,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u76 Z581 76),(R (R Z5511 u29 29) u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1763,(R (R Z6342 u52 52) u116 116),Z1763,Z1763⟩,(R u121 Z2962 121),(R (R (R Z4938 u29 29) u90 90) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5590 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),(R Z6636 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3352,(R Z5063 u84 84)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5759,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2242,(R (R (R Z7165 u52 52) u104 104) u116 116),Z2242,Z2242⟩,Z3665,(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5241,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5827 u109 109),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R Z2289 u112 112),Z7398,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3759⟩,⟨⟨(R u7 Z344 7),(R (R Z5382 u90 90) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,(R (R Z6162 u52 52) u116 116),Z1659,Z1659⟩,⟨Z2825,(R (R Z7788 u104 104) u111 111),Z2825,Z2825⟩,Z4365⟩,⟨⟨(R Z625 u29 29),(R (R Z5533 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1823,Z6448,Z1823,Z1823⟩,(R u121 Z3048 121),Z4965⟩,⟨⟨Z909,(R Z5639 u117 117),Z909,Z909⟩,⟨Z2083,(R (R (R Z6704 u52 52) u111 111) u116 116),Z2083,Z2083⟩,Z3430,(R (R (R Z5103 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5318 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1365 u28 28),Z5868,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2411 48),(R (R Z7499 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3806⟩,⟨⟨Z459,(R (R Z5420 u29 29) u93 93),Z459,Z459⟩,⟨Z1717,Z6232,Z1717,Z1717⟩,⟨Z2878,(R (R Z7838 u52 52) u116 116),Z2878,Z2878⟩,Z4423⟩,⟨⟨Z687,(R (R Z5553 u29 29) u93 93),Z687,Z687⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6514 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z3123 u116 116) u128 128),Z4985⟩,⟨⟨Z973,Z5678,Z973,Z973⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6837 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3519,(R Z5124 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5339 u29 29) u90 90) u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6004,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R (R (R Z7630 u52 52) u111 111) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩,⟨⟨Z519,Z5462,Z519,Z519⟩,⟨Z1750,Z6296,Z1750,Z1750⟩,(R u121 Z2949 121),Z4922⟩,⟨⟨(R u7 Z723 7),(R (R Z5578 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,Z6580,Z1928,Z1928⟩,Z3319,Z5028⟩,⟨⟨(R u30 Z1081 30),Z5716,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2198,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2198,Z2198⟩,Z3633,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5358 u90 90),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 Z1588 87),Z6080,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2625,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2625,Z2625⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u76 Z586 76),(R (R Z5516 u29 29) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1779,Z6360,Z1779,Z1779⟩,(R u126 (R u121 Z2996 121) 126),(R Z4942 u90 90)⟩,⟨⟨(R u65 Z847 65),Z5596,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z6656 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373,(R Z5070 u84 84)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5780,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u48 Z2247 48),(R (R Z7225 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3677,(R Z5207 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21375 ok21375)
