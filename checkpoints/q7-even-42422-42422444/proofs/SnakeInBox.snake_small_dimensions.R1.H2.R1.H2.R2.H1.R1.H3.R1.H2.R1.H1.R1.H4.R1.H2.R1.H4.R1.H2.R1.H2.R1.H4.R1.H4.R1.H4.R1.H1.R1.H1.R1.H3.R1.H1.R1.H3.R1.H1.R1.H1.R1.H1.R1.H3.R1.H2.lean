import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 9371981929517390020684) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 891817187206545470) (lf 15101321435) (lf 15101321435))) (node (node (lf 614411) (lf 954865381221548043) (lf 614411) (lf 614411)) (node (lf 12013854883) (lf 8855392013067104190508) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 5903624711100845686792) (lf 954875284410613892) (lf 954875284410613892)) (lf 4353927054535982596134)) (node (node (lf 7674638256168252833928) (lf 1117012562409111563) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053944579064430763) (lf 9371972909123995729972) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448523) (lf 792710507210866700) (lf 14027448523) (lf 14027448523)) (lf 64877763379250)) (node (node (lf 88520954929301) (lf 8043699234030272217112) (lf 88520954929301) (lf 88520954929301)) (node (lf 434227) (lf 9150639008433912496192) (lf 434227) (lf 434227)) (node (lf 16577519767) (lf 7453277323980437848090) (lf 16577519767) (lf 16577519767)) (lf 3162383))) (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 8634085118581622439964) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287689374) (lf 9371972926716181774420) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 53332622835744)) (node (node (lf 918828891648401540) (lf 1116998268757737483) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829174317131) (lf 7674701293364533772296) (lf 58829174317131) (lf 58829174317131)) (lf 61030076604459)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 792728653582860428) (lf 126456320278586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 936825695689637900) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791)) (node (node (lf 119309428072601) (lf 8486511163792654336024) (lf 119309428072601) (lf 119309428072601)) (node (lf 29140413874196) (lf 128657088397396) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101272277) (lf 7969759139746015428640) (lf 15101272277) (lf 15101272277)) (lf 3162395))) (node (node (node (lf 2483200005) (lf 1116976278524854283) (lf 2483200005) (lf 2483200005)) (node (lf 87046200935750735069642768) (lf 7527082324569524437036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115624272048) (lf 9150612001129799385178) (lf 106115624272048) (lf 106115624272048)) (lf 7181459523)) (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 1035923583015338118) (lf 136351522422836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398212802) (lf 8191020978444014092300) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 69826572574767)) (node (node (lf 99516339658901) (lf 7822230218754297856024) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 112163071557696) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 7453205263087864905748) (lf 1794259) (lf 1794259)) (lf 2089087)) (node (node (lf 102814874558611) (lf 8633850931400998748188) (lf 102814874558611) (lf 102814874558611)) (node (lf 64875347099670) (lf 139653010145376) (lf 64875347099670) (lf 64875347099670)) (node (lf 50033282596890) (lf 828755801064947750) (lf 50033282596890) (lf 50033282596890)) (lf 3309863))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 581639) (lf 581639)) (node (lf 123708011454609) (lf 119858310889516) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 9371981942711529554020) (lf 15235375299) (lf 15235375299)) (lf 57181383442468)) (node (node (lf 2214731785) (lf 1008922871206674443) (lf 2214731785) (lf 2214731785)) (node (lf 101166882259080) (lf 9371900851529957670964) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027432133) (lf 693631315811188748) (lf 14027432133) (lf 14027432133)) (lf 62129454063665)) (node (node (lf 10256524826167014998022) (lf 8486367048604578218008) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 9150539929242110165056) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 101165136936982) (lf 119311307415701) (lf 119311307415701)) (lf 3252619)) (node (node (lf 144131132739452940) (lf 105563585773596) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 34088820293674) (lf 8043735291414593568844) (lf 34088820293674) (lf 34088820293674)) (node (lf 1745101) (lf 7969849217236121141290) (lf 1745101) (lf 1745101)) (lf 3260741)))) (node (node (node (node (lf 548869) (lf 3227993) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 8633995046589074866204) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 8265123246295321624660) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587355) (lf 8191327250706466537534) (lf 17114587355) (lf 17114587355))) (node (node (lf 80999653353768227677749252) (lf 1116994971229945914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8338730055520019054755) (lf 8486484153190006341676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 8191020976244990836744) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 135255434215590)) (node (node (lf 5570207763) (lf 1053965465221333003) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131685) (lf 9371999930721760002100) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 936849886958714892) (lf 14966972619) (lf 14966972619)) (lf 1859795)) (node (node (lf 101715631349911) (lf 9150503878454858579992) (lf 101715631349911) (lf 101715631349911)) (node (lf 417827) (lf 119860458373196) (lf 417827) (lf 417827)) (node (lf 1108004269683425430) (lf 7453340374375221149722) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 14966841503) (lf 8486529180390187106332) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 8855491114249139077204) (lf 1581121) (lf 1581121)) (lf 123710025179345)) (node (node (lf 139271) (lf 14227767307) (lf 139271) (lf 139271)) (node (lf 12148056197) (lf 7822284277342989189172) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 58830449360938)) (node (node (lf 29139004497941) (lf 8633778871607937433624) (lf 29139004497941) (lf 29139004497941)) (node (lf 96768634421388) (lf 139650460008506) (lf 96768634421388) (lf 96768634421388)) (node (lf 1080978823360118928) (lf 828744804740546580) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023655)) (node (node (lf 7969822190145161576596) (lf 9371954879332323426328) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 99517816152213) (lf 123159932829786) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 101165808074784) (lf 15101272217) (lf 15101272217)) (lf 3178785))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (node (lf 106113677910173) (lf 8633886968994110799916) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 9372063002007264231514) (lf 1597507) (lf 1597507)) (lf 15369789635)) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 12416589991) (lf 8412634130898297126964) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 7453160222693544607756) (lf 42336231399437) (lf 42336231399437)) (lf 69826438324271)) (node (node (lf 117110136316053) (lf 8633886957998994522136) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 69826908110910)) (node (node (lf 120409073901723) (lf 7822230220953321111580) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066955) (lf 891813892429758502) (lf 122610245066955) (lf 122610245066955)) (lf 3244331))) (node (node (node (lf 1630343) (lf 12080021515) (lf 1630343) (lf 1630343)) (node (lf 8265006124671624773776) (lf 128654404042796) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042086981) (lf 9372063007504822370404) (lf 55531042086981) (lf 55531042086981)) (lf 15369781444)) (node (node (lf 5436088337) (lf 1080980467862077524) (lf 5436088337) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 8634058110177997701172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 7453205258689818394636) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129386946608)) (node (node (lf 711652314142883974) (lf 9371810764144247308312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607919) (lf 8486484164185122619456) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564352199) (lf 828750302701420570) (lf 14564352199) (lf 14564352199)) (lf 3326211)) (node (node (lf 17594132365324) (lf 8633941003393546321948) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911276715) (lf 9150539935839179931724) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 972881985465417790) (lf 1826911) (lf 1826911)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405471) (lf 8486511196778003169364) (lf 106115691405471) (lf 106115691405471)) (node (lf 9371954918371161129118) (lf 7969930296323065118788) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000834017453136196747268) (lf 12886007872) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 55528894341157) (lf 8634085127377715462188) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229558381068294) (lf 828747002958528520) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129454243941)) (node (node (lf 10403094675) (lf 1053967664244621323) (lf 10403094675) (lf 10403094675)) (node (lf 26391299309604) (lf 105565599039546) (lf 26391299309604) (lf 26391299309604)) (node (lf 53331750412365) (lf 7674701295563557027852) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 119309428007063) (lf 8634031073187070640152) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170899) (lf 128656551526476) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 936833392271032346) (lf 66526963769429) (lf 66526963769429)) (lf 3227925))) (node (node (node (lf 1089541) (lf 810731504870522904) (lf 1089541) (lf 1089541)) (node (lf 53330676293663) (lf 8634112140179386712092) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738289045536) (lf 9372026969911710318676) (lf 35738289045536) (lf 35738289045536)) (lf 15101272225)) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 125906229502117) (lf 112162266251316) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 6493920523659648335884) (lf 129206509478091) (lf 129206509478091)) (lf 15772237994)) (node (node (lf 46732801187861) (lf 94568200896536) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 9150593969139103825978) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 7010456383720266088468) (lf 1728595) (lf 1728595)) (lf 8121139304)) (node (node (lf 1269787) (lf 9150638986443679940632) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 131956025983066) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904298930329) (lf 8191210140623480274976) (lf 136904298930329) (lf 136904298930329)) (lf 3326241))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 9150422824656682041388) (lf 88521223381137) (lf 88521223381137)) (node (lf 13356277955) (lf 9371972933313251541088) (lf 13356277955) (lf 13356277955)) (lf 15504007331)) (node (node (lf 1695903) (lf 981896874993221643) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 9371864822732938641460) (lf 11879620745) (lf 11879620745)) (node (lf 42336164282380) (lf 6493947545257412608012) (lf 42336164282380) (lf 42336164282380)) (lf 110620845065368920025317422)) (node (node (lf 6641530511650192507012) (lf 7084387477402337886232) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446959) (lf 136352327729216) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 8191210134026410508308) (lf 48933972254741) (lf 48933972254741)) (lf 17114775774)) (node (node (lf 981886983952629915) (lf 8633886960198017777692) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 136354877866086) (lf 12953526425) (lf 12953526425)) (node (lf 999919527894007962) (lf 999900283486847014) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244337))) (node (node (node (lf 1188959098322862084) (lf 981883680853491723) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2617548835) (lf 7822338316140471222316) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910645915652) (lf 9372063008604333998182) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15369535652)) (node (node (lf 11879456909) (lf 1144030862041055243) (lf 11879456909) (lf 11879456909)) (node (lf 129204361732267) (lf 8486511179185817124916) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 828755799320117260) (lf 6376005711) (lf 6376005711)) (lf 16174940336)) (node (node (lf 48929945346069) (lf 123155503644696) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607917) (lf 8634085138372831739968) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577667271) (lf 828753601236353050) (lf 16577667271) (lf 16577667271)) (lf 3260681)) (node (node (lf 86322065875085) (lf 112160655638556) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454634) (lf 9150566957436944203852) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701903) (lf 936856486981271620) (lf 69825498701903) (lf 69825498701903)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 9371900838335818137628) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866543) (lf 9371954912317672259668) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 999907976310145094) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835717) (lf 954868679756480523) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185315) (lf 9371972904725949218860) (lf 11611185315) (lf 11611185315)) (node (lf 15503777987) (lf 891813890416492552) (lf 15503777987) (lf 15503777987)) (lf 1621357445551800420)) (node (node (lf 12013723795) (lf 1117021358502264843) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771728) (lf 7969903243938975268876) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8523800679)) (node (node (lf 119307280490633) (lf 8265123213309972791320) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (node (lf 1549291054346960920) (lf 7674593220167616217120) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 954846689523597323) (lf 4630585349) (lf 4630585349)) (node (lf 53330676293661) (lf 9150666010240467468316) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389089) (lf 8634085152666482901082) (lf 106115691389089) (lf 106115691389089)) (lf 1859683)) (node (node (lf 385055) (lf 15301640203) (lf 385055) (lf 385055)) (node (lf 6912598055) (lf 125356405981236) (lf 6912598055) (lf 6912598055)) (node (lf 981897982156300482) (lf 7305577262904345001996) (lf 981897982156300482) (lf 981897982156300482)) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 8264916047727113371672) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 9371981919621785370682) (lf 7449468971) (lf 7449468971)) (node (lf 12470404363979179180050) (lf 828750302298767380) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 16712122552)) (node (node (lf 85232590957988797898440714) (lf 94568469331996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34088216215574) (lf 126458870415456) (lf 34088216215574) (lf 34088216215574)) (node (lf 50033349713947) (lf 828753601907441700) (lf 50033349713947) (lf 50033349713947)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 918828887084204043) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 9150449846254446313516) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 9150666047623862812768) (lf 13624729795) (lf 13624729795)) (lf 1876069)) (node (node (lf 1140957193) (lf 1144026463994478603) (lf 1140957193) (lf 1140957193)) (node (lf 101166882275492) (lf 8486457135990288580660) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (lf 1974385)) (node (node (lf 7822230220957683957892) (lf 105563317338136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 8412634137495366893632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216432660) (lf 828753600967917590) (lf 48384216432660) (lf 48384216432660)) (lf 140204243140798)) (node (node (lf 18143888236565) (lf 7084387479601361141788) (lf 18143888236565) (lf 18143888236565)) (node (lf 1116998273120764056) (lf 139653681234026) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1794205) (lf 936839989340799014) (lf 1794205) (lf 1794205)) (lf 3350935))) (node (node (node (lf 684626317392527492) (lf 1116991671687872523) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11476967587) (lf 8043735273822407524396) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 5460866824533992112136) (lf 125908377247941) (lf 125908377247941)) (lf 61029942616103)) (node (node (lf 14026940553) (lf 1053962166686400523) (lf 14026940553) (lf 14026940553)) (node (lf 129205167055019) (lf 9371954894725486215220) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 765688909849247756) (lf 7449731147) (lf 7449731147)) (lf 974899)) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174686353) (lf 8634103152771341254720) (lf 16174686353) (lf 16174686353)) (node (lf 14161600663) (lf 7674611231267590848538) (lf 14161600663) (lf 14161600663)) (lf 3195149)) (node (node (lf 10805813397) (lf 125354795368476) (lf 10805813397) (lf 10805813397)) (node (lf 855786745484361882) (lf 9150593979034708475980) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393756454942) (lf 118759604682840) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 139648446742556) (lf 2214846491) (lf 2214846491)) (node (lf 4362592303) (lf 9150639015030982262860) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 7969930293024530235454) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 981886979388424203) (lf 1155085) (lf 1155085)) (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 828743704423596040) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 127008828350631)) (node (node (lf 1204243) (lf 1144034160575987723) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 8634112153373526245428) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027448519) (lf 855785093665898508) (lf 14027448519) (lf 14027448519)) (lf 2023651)) (node (node (lf 84122774184073) (lf 8265060162915189489688) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 9150666030031676768320) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621060294) (lf 7674638252865355120666) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 14966579355) (lf 8855446047466539712540) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 8634112170965712289876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332220182560)) (node (node (lf 918828892453732493) (lf 1144019866924613643) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148121765) (lf 8412553066105004310580) (lf 12148121765) (lf 12148121765)) (node (lf 58829040083011) (lf 8191210127429340741640) (lf 58829040083011) (lf 58829040083011)) (lf 60480320979018)) (node (node (lf 1220629) (lf 7822122132363240767512) (lf 1220629) (lf 1220629)) (node (lf 96768634470564) (lf 128655343566906) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353681) (lf 972854492708667404) (lf 132506252353681) (lf 132506252353681)) (lf 2040055)) (node (node (lf 119309428007049) (lf 8634085116382599184408) (lf 119309428007049) (lf 119309428007049)) (node (lf 3557064724) (lf 131955623329876) (lf 3557064724) (lf 3557064724)) (node (lf 16711885013) (lf 891813892027105312) (lf 16711885013) (lf 16711885013)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 1143997876691730443) (lf 4630683653) (lf 4630683653)) (node (lf 87046201075363972919820304) (lf 7822230229749414133804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115624272032) (lf 9150621008329054142554) (lf 106115624272032) (lf 106115624272032)) (lf 7181459491)) (node (node (lf 1302673) (lf 16107044875) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 139650057355316) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 666609717644263436) (lf 1679437) (lf 1679437)) (lf 69826438324327)) (node (node (lf 117108525703317) (lf 8043591147639215128600) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 7674566191972782178324) (lf 1728707) (lf 1728707)) (lf 69826975227999)) (node (node (lf 120407060603027) (lf 9150359765465805717532) (lf 120407060603027) (lf 120407060603027)) (node (lf 531458844245934102) (lf 126459138850916) (lf 531458844245934102) (lf 531458844245934102)) (node (lf 14967070923) (lf 828759099599880230) (lf 14967070923) (lf 14967070923)) (lf 3326247))) (node (node (node (lf 1122439) (lf 1144008871808172043) (lf 1122439) (lf 1122439)) (node (lf 7084274890716363292816) (lf 123156845821996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8338874188302428700867) (lf 9150639028225121796196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 55531914428452)) (node (node (lf 3288473609) (lf 1026937269984591883) (lf 3288473609) (lf 3288473609)) (node (lf 1400875) (lf 8265123228703135580212) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 6493974566855176880140) (lf 114912724033677) (lf 114912724033677)) (lf 62129789796432)) (node (node (lf 10268893331) (lf 8633941001194523066392) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 9371900858127027437632) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 101165136986134) (lf 14295802005) (lf 14295802005)) (lf 3260675)) (node (node (lf 17594132414484) (lf 7822284264148849655836) (lf 17594132414484) (lf 17594132414484)) (node (lf 34088820293658) (lf 8265096220299510841420) (lf 34088820293658) (lf 34088820293658)) (node (lf 1745053) (lf 8191210146121038413866) (lf 1745053) (lf 1745053)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 8523341883) (lf 8634058127770183745620) (lf 8523341883) (lf 8523341883)) (node (lf 14967070879) (lf 972881980499361854) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 1116994970222805003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351717) (lf 9150566939844758159404) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 5903633718300100444168) (lf 1630279) (lf 1630279)) (lf 127008761233574)) (node (node (lf 1812127763) (lf 1080987063388209163) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 9150666023434607001652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 999900281742016524) (lf 14966972615) (lf 14966972615)) (lf 1859763)) (node (node (lf 119307817394327) (lf 8043735262827291246616) (lf 119307817394327) (lf 119307817394327)) (node (lf 417811) (lf 123158993305676) (lf 417811) (lf 417811)) (node (lf 1108007568620961942) (lf 882790196339834906) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 8634103132980131954716) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 9150639019429028773972) (lf 35738356162593) (lf 35738356162593)) (lf 123710025179297)) (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (node (lf 15369412773) (lf 8043645206227906461748) (lf 15369412773) (lf 15369412773)) (node (lf 99740291179273090748661770) (lf 6051198665889813790732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 129207851638955)) (node (node (lf 46731190542357) (lf 8855139800492854706200) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 9150539925943575281722) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 7969669061156398088212) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 9150611964845915668504) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711884953) (lf 7453340377673756033056) (lf 16711884953) (lf 16711884953)) (lf 3211553))) (node (node (node (lf 11074084997) (lf 10469212171) (lf 11074084997) (lf 11074084997)) (node (lf 106113677910169) (lf 9150395803058917769260) (lf 106113677910169) (lf 106113677910169)) (node (lf 4765294659) (lf 8486529217773582450784) (lf 4765294659) (lf 4765294659)) (lf 15369789603)) (node (node (lf 1433735) (lf 17046757502) (lf 1433735) (lf 1433735)) (node (lf 11879637129) (lf 8486421107193269551156) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 5903651734897633214476) (lf 44535388872717) (lf 44535388872717)) (lf 69826438291535)) (node (node (lf 99516339626117) (lf 8855247886883911794712) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 7010528441314304147476) (lf 1744981) (lf 1744981)) (lf 69826907979838)) (node (node (lf 120409073868947) (lf 8264952078723155656732) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622745) (lf 139653278580836) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 909828290939273254) (lf 122610245066907) (lf 122610245066907)) (lf 3309867))) (node (node (node (lf 1122313) (lf 918833289090400308) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624741008) (lf 131952938975276) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042021381) (lf 9150639029324633423974) (lf 55531042021381) (lf 55531042021381)) (lf 15369781412)) (node (node (lf 5436219409) (lf 1080980466318344203) (lf 5436219409) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 8855419039062914973748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 720652913575460876) (lf 1695823) (lf 1695823)) (lf 1974480)) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 9150566950839874437184) (lf 12953460909) (lf 12953460909)) (node (lf 14967054535) (lf 7010483408616565243930) (lf 14967054535) (lf 14967054535)) (lf 3178761)) (node (node (lf 88521223397525) (lf 8855301932278463594524) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 9371900864724097204300) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 104465953521726) (lf 53332690034767) (lf 53332690034767)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 8634031075386093895708) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117051) (lf 8634085149367948017748) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 936856481612562500) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 12885426187) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773132750418740527108) (lf 9150593961442522431532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558850871302) (lf 828750301493461000) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 66527500755045)) (node (node (lf 12013707411) (lf 1117018060974129252) (lf 12013707411) (lf 12013707411)) (node (lf 26391299309580) (lf 8412580091001303466042) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192781) (lf 7969849200743446724620) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079)) (node (node (lf 88520954912905) (lf 8855392002071987912728) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 131955086458956) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 999883787054333978) (lf 53332287332377) (lf 53332287332377)) (lf 3277077))) (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (node (lf 35736342732825) (lf 9150620974244193681436) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738289045536) (lf 9372062998708729348180) (lf 35738289045536) (lf 35738289045536)) (lf 15101206689)) (node (node (lf 385035) (lf 15033171979) (lf 385035) (lf 385035)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206375243971) (lf 828743704692031500) (lf 129206375243971) (lf 129206375243971)) (lf 129207784521898)) (node (node (lf 46732801122309) (lf 7527046284777389129752) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449485359) (lf 9150611983537613340730) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 7305604288900155785236) (lf 6107603027) (lf 6107603027)) (lf 8121139288)) (node (node (lf 50031738724379) (lf 9150666008041444212760) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517749035156) (lf 136354072559706) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117015867454554264) (lf 7969885240535582031904) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 810742494416699403) (lf 13221601413) (lf 13221601413)) (node (lf 106113677893785) (lf 9371783753541599313964) (lf 106113677893785) (lf 106113677893785)) (node (lf 13624713411) (lf 9150621011627589025888) (lf 13624713411) (lf 13624713411)) (lf 15772442819)) (node (node (lf 1695919) (lf 1008918473160097803) (lf 1695919) (lf 1695919)) (node (lf 12416491657) (lf 8043735278220454035508) (lf 12416491657) (lf 12416491657)) (node (lf 43985633050636) (lf 828747003226963980) (lf 43985633050636) (lf 43985633050636)) (lf 110621361578709332567638062)) (node (node (lf 7822122132367603810436) (lf 102264782405656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605713) (lf 139650862661696) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216547396) (lf 7674755343157132083220) (lf 48384216547396) (lf 48384216547396)) (lf 17114775742)) (node (node (lf 981886983818403986) (lf 8855247889082935050268) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 139653412798566) (lf 16711688377) (lf 16711688377)) (node (lf 1843419) (lf 101166210678822) (lf 1843419) (lf 1843419)) (lf 3260721))) (node (node (node (lf 1188963496369373188) (lf 1008905281637974068) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2885984291) (lf 8043699245025388494892) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565911115702276) (lf 9150666053121420951658) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1892455)) (node (node (lf 14026940557) (lf 1008926169741606919) (lf 14026940557) (lf 14026940557)) (node (lf 102815948431523) (lf 8634085131775761973300) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 7010528436916257636364) (lf 7449747535) (lf 7449747535)) (lf 16174940336)) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833297) (lf 8855446067257749012544) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564253847) (lf 828755800259641370) (lf 14564253847) (lf 14564253847)) (lf 3293449)) (node (node (lf 10537361557) (lf 116558702215196) (lf 10537361557) (lf 10537361557)) (node (lf 104466155454618) (lf 8412724216084984234060) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701855) (lf 108864000081990) (lf 69825498701855) (lf 69825498701855)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 12819112095) (lf 9150566931048665137180) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 8486529211176512684116) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332287299617) (lf 936859780147445834) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552966797) (lf 981890277923356683) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148056227) (lf 9150638997438796218412) (lf 12148056227) (lf 12148056227)) (node (lf 15503843527) (lf 972878683709308936) (lf 15503843527) (lf 15503843527)) (lf 1621361844068098150)) (node (node (lf 14161207443) (lf 1117024658043895920) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 8191264172823892541452) (lf 132505178595533) (lf 132505178595533)) (lf 1040503)) (node (node (lf 119309428007061) (lf 8855419023669752184856) (lf 119309428007061) (lf 119309428007061)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248486494232) (lf 7969741125347505913888) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3227927))) (node (node (node (lf 1409392645) (lf 981868287690473483) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293657) (lf 9372026939125384740892) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 8855446081551400173658) (lf 106115691323553) (lf 106115691323553)) (lf 6913040483)) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (node (lf 10847144907794593103878) (lf 126455917625396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053955576194228418) (lf 7453151215494289850380) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129856929871)) (node (node (lf 117108257235091) (lf 9150359763266782461976) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 9150639005135377612858) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 7010483405318030360596) (lf 1745107) (lf 1745107)) (lf 136905708208312)) (node (node (lf 85232590957989897410068490) (lf 7527046286976412385308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 64875347197990) (lf 128657893703776) (lf 64875347197990) (lf 64875347197990)) (node (lf 51683154083914) (lf 828755800930730020) (lf 51683154083914) (lf 51683154083914)) (lf 3211559))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 106113677861009) (lf 9371810775139363586092) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161600707) (lf 9372026976508780085344) (lf 14161600707) (lf 14161600707)) (lf 57731139264581)) (node (node (lf 2214731789) (lf 981901273039798283) (lf 2214731789) (lf 2214731789)) (node (lf 96768164659336) (lf 8634031088580233429044) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758980293) (lf 7674539165976971395084) (lf 13758980293) (lf 13758980293)) (lf 62129856913489)) (node (node (lf 7822230220957885309060) (lf 7527136356769936703512) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795126800) (lf 9150503900445091135552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 7010528442413815775254) (lf 119311307530389) (lf 119311307530389)) (lf 3162371)) (node (node (lf 18143888236557) (lf 102265050841116) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 1843413) (lf 999890383721447462) (lf 1843413) (lf 1843413)) (lf 3178821))) (node (node (node (lf 106507) (lf 1144013269854748683) (lf 106507) (lf 106507)) (node (lf 12013838499) (lf 8265096202707324796972) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 5682227753418909384712) (lf 125907840311429) (lf 125907840311429)) (lf 57731273252903)) (node (node (lf 11879587985) (lf 1080983764853276683) (lf 11879587985) (lf 11879587985)) (node (lf 129205167022243) (lf 8486529193584326639668) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 7453277316283856453644) (lf 6375989319) (lf 6375989319)) (lf 811091)) (node (node (lf 48930482233365) (lf 136349643374616) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607889) (lf 9150611986836148224064) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577716423) (lf 7969759136447480545306) (lf 16577716423) (lf 16577716423)) (lf 3244301)) (node (node (lf 10805813389) (lf 126454307012636) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 12348932200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 8412634117704157593628) (lf 2214846487) (lf 2214846487)) (node (lf 4362592287) (lf 9150666036628746534988) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 8191291221909447508030) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 42333143932933) (lf 1026922976333217803) (lf 42333143932933) (lf 42333143932933)) (node (lf 12013887651) (lf 9371900847131911159852) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 7453151213295266594824) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 135805189808295)) (node (node (lf 1543675923) (lf 1026943867054456839) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 8855491096656953032756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966989007) (lf 882806691430170636) (lf 14966989007) (lf 14966989007)) (lf 2023635)) (node (node (lf 119307280507029) (lf 8412634115505134338072) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 9372062987713613070400) (lf 3557187603) (lf 3557187603)) (node (lf 999917878626533526) (lf 8191147086930162090010) (lf 999917878626533526) (lf 999917878626533526)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287591070) (lf 8855473099850629562452) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15101321425)) (node (node (lf 918828892453707908) (lf 14227767303) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 5534689831825006821388) (lf 58829979623499) (lf 58829979623499)) (lf 60480320978986)) (node (node (lf 29139004465171) (lf 8412417942723020161048) (lf 29139004465171) (lf 29139004465171)) (node (lf 96768634470540) (lf 131953878499386) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080987069898670284) (lf 76973196771340) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114783975)) (node (node (lf 6789122479188201341064) (lf 8855446045267516456984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973740197) (lf 136353669906516) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368537) (lf 909828290536620064) (lf 14564368537) (lf 14564368537)) (lf 3244315))) (node (node (node (lf 4630814725) (lf 810733703893778460) (lf 4630814725) (lf 4630814725)) (node (lf 87046201075363972919787536) (lf 8043591158634331406380) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115624206496) (lf 9150639022727563657306) (lf 106115624206496) (lf 106115624206496)) (lf 15504023779)) (node (node (lf 1433745) (lf 16643981319) (lf 1433745) (lf 1433745)) (node (lf 12416508069) (lf 8043699249423435006004) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 666609718046916620) (lf 44535388921925) (lf 44535388921925)) (lf 61030076833839)) (node (node (lf 99516071190661) (lf 8412526029114077249560) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 119859653066816) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 7969714097152671875092) (lf 1728659) (lf 1728659)) (lf 69826438225983)) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 128658162139236) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 855785095410728998) (lf 14967070875) (lf 14967070875)) (lf 3162411))) (node (node (node (lf 1237127) (lf 12080021511) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 125355869110316) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (lf 57181383196708)) (node (node (lf 5435957257) (lf 1053958870097805396) (lf 5435957257) (lf 5435957257)) (node (lf 25841543503907) (lf 8412697181293080428596) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027432077) (lf 7010483400919983849484) (lf 14027432077) (lf 14027432077)) (lf 62129789796400)) (node (node (lf 10671562903) (lf 8855301930079440338968) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 8265123235300205346880) (lf 12953460911) (lf 12953460911)) (node (lf 972894631594852500) (lf 7969903249436533407766) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293443)) (node (node (lf 17594132414476) (lf 8265006121918684200988) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820228122) (lf 8412670172889455689804) (lf 34088820228122) (lf 34088820228122)) (node (lf 1679517) (lf 855777395071238186) (lf 1679517) (lf 1679517)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 9371864809538799108124) (lf 4228112411) (lf 4228112411)) (node (lf 8523341871) (lf 9150566961834990714964) (lf 8523341871) (lf 8523341871)) (node (lf 17114587343) (lf 104460987465790) (lf 17114587343) (lf 17114587343))) (node (node (lf 81000834017446539126980612) (lf 1144016568389681163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140078338083) (lf 9371927868729675431980) (lf 29140078338083) (lf 29140078338083)) (node (lf 1468216364241534982) (lf 828744803935240200) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 1108012517094375590)) (node (node (lf 5570224147) (lf 1117015860944044043) (lf 5570224147) (lf 5570224147)) (node (lf 24741897609229) (lf 9372026952319524274228) (lf 24741897609229) (lf 24741897609229)) (node (lf 999913480378728646) (lf 101164465897484) (lf 999913480378728646) (lf 999913480378728646)) (lf 1728691)) (node (node (lf 101715094462601) (lf 8412670144302153367576) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 125358016593996) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568218308758) (lf 8191291202118238208026) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 35736342749213) (lf 9150611967044938924060) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584112) (lf 9371999948313946046548) (lf 4362584112) (lf 4362584112)) (lf 123710025113761)) (node (node (lf 385041) (lf 14630469643) (lf 385041) (lf 385041)) (node (lf 15369281669) (lf 8265006135112823734324) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 6124985642184786214924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15772434634)) (node (node (lf 46732801155093) (lf 9150287705672744402968) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 9150566947541339553850) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 5903651739295679725588) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 66528440295513)) (node (node (lf 7969822190145161576584) (lf 9371972893730832941080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101167217918116) (lf 126458467762266) (lf 101167217918116) (lf 101167217918116)) (node (lf 136904298930389) (lf 7674701306558673305632) (lf 136904298930389) (lf 136904298930389)) (lf 3244321))) (node (node (node (lf 13221568645) (lf 954848891969896476) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954585) (lf 7084387488397454164012) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033730115) (lf 8634103170363527299168) (lf 5033730115) (lf 5033730115)) (lf 15772475619)) (node (node (lf 1695879) (lf 17046683659) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 8633995059783214399540) (lf 12416508041) (lf 12416508041)) (node (lf 43985633099844) (lf 6125012663782550487052) (lf 43985633099844) (lf 43985633099844)) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 9150395792063801491480) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 128655746220096) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 972878684514615316) (lf 48933972369429) (lf 48933972369429)) (lf 69826371108926)) (node (node (lf 837756402579759250) (lf 8412526031313100505116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 128658296356966) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 936849888703545382) (lf 122610245001371) (lf 122610245001371)) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 954862086109429812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 136350985551916) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 11953868503918561476612) (lf 9150666050922397696102) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 125909249589412)) (node (node (lf 9731940489) (lf 1117009264881107028) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 9150566944242804670516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 828753600296828940) (lf 5436465227) (lf 5436465227)) (lf 1974448)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686289) (lf 8412724209487914467392) (lf 11879686289) (lf 11879686289)) (node (lf 16577716441) (lf 7305631313796454940698) (lf 16577716441) (lf 16577716441)) (lf 3211529)) (node (node (lf 88521223397517) (lf 9150449837458353291292) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 8265123241897275113548) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 104465953570878) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 8855392004271011168284) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 8855446078252865290324) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690018385) (lf 999906876395864132) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552868493) (lf 918839882200645643) (lf 112711552868493) (lf 112711552868493)) (node (lf 10773348923200854310916) (lf 9371954890327439704108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 7969714090555602108424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528037642343)) (node (node (lf 14161191059) (lf 1117018059967332363) (lf 14161191059) (lf 14161191059)) (node (lf 24741830492172) (lf 9150449853951027707962) (lf 24741830492172) (lf 24741830492172)) (node (lf 12396644407632502292496) (lf 7453376395475658784780) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147495)) (node (node (lf 119307817394325) (lf 9150539907251877609496) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 136353133035596) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 7969732118148251156512) (lf 66526426865689) (lf 66526426865689)) (lf 3326229))) (node (node (node (lf 1409359877) (lf 918817895927611416) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 9150638988642703196188) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362469408) (lf 8412724223781565628506) (lf 4362469408) (lf 4362469408)) (lf 123709622460577)) (node (node (lf 647179) (lf 15301640199) (lf 647179) (lf 647179)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314784459) (lf 7010429357724455305228) (lf 129207314784459) (lf 129207314784459)) (lf 129207784521898)) (node (node (lf 83417800140907063963435012) (lf 7822194189957278826520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 9371972912422530613306) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 6051252713483388846100) (lf 6107586627) (lf 6107586627)) (lf 8121024600)) (node (node (lf 85231410240267290920763402) (lf 9372062965723380514840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101167217803412) (lf 139652607492186) (lf 101167217803412) (lf 101167217803412)) (node (lf 1794139) (lf 909815092638990368) (lf 1794139) (lf 1794139)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 837764092583575563) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938201) (lf 105564659515436) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161584323) (lf 9150639026026098540640) (lf 14161584323) (lf 14161584323)) (lf 15772442787)) (node (node (lf 927837191354318982) (lf 1053954470104891403) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416589961) (lf 8265096207105371308084) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082885) (lf 7010456379322219577356) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332299202606)) (node (node (lf 7822230220957885309074) (lf 9150422813661565763608) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446957) (lf 7822338327135587500096) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547348) (lf 828750302432985110) (lf 48384216547348) (lf 48384216547348)) (lf 140204243140798)) (node (node (lf 981886983952621714) (lf 9150395794262824747036) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136902151184537) (lf 131957099724906) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794261) (lf 101166210727974) (lf 1794261) (lf 1794261)) (lf 3309873))) (node (node (node (lf 1188963496839159814) (lf 1026919677798285323) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 2886000675) (lf 8265060173910305767468) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 9372063010803357253738) (lf 125907840311491) (lf 125907840311491)) (lf 65428391796839)) (node (node (lf 10805715081) (lf 1008926169741606923) (lf 10805715081) (lf 10805715081)) (node (lf 129204227498147) (lf 8855446060660679245876) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 7453250294686092181516) (lf 5302214727) (lf 5302214727)) (lf 974947)) (node (node (lf 48930482233367) (lf 126454038577176) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953460881) (lf 9150593972437638709312) (lf 12953460881) (lf 12953460881)) (node (lf 14967005383) (lf 7010528444612839030810) (lf 14967005383) (lf 14967005383)) (lf 3326217)) (node (node (lf 10537361549) (lf 119857237147676) (lf 10537361549) (lf 10537361549)) (node (lf 104466155389082) (lf 8634085144969901506636) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364451407) (lf 936859785516154954) (lf 69825364451407) (lf 69825364451407)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 8634103163766457532500) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332622901328) (lf 122053173510238) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 774704907479523460) (lf 1008911876090232843) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15369281699) (lf 9371999926323713490988) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 101164197412872) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1925227)) (node (node (lf 12013756563) (lf 1144046255204073483) (lf 12013756563) (lf 12013756563)) (node (lf 95119232770189) (lf 123157785346106) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 909804097522712588) (lf 132506252353743) (lf 132506252353743)) (lf 974951)) (node (node (lf 101715631349897) (lf 9150566928849641881624) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557179428) (lf 125358553464916) (lf 3557179428) (lf 3557179428)) (node (lf 1549304248956297240) (lf 747685506456010784) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3277079))) (node (node (node (lf 2483134469) (lf 1008889885857349643) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293649) (lf 9372062967922403770396) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 9150593986731289870426) (lf 106115288670369) (lf 106115288670369)) (lf 7181475939)) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 15503515811) (lf 128654940913716) (lf 15503515811) (lf 15503515811)) (node (lf 1053962173398221003) (lf 7674512144379207122956) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 98966247473176) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 9150666026733141884986) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 7231844334202947633172) (lf 14295916739) (lf 14295916739)) (lf 136905708208312)) (node (node (lf 102815008792731) (lf 7822194192156302082076) (lf 102815008792731) (lf 102815008792731)) (node (lf 64875347197974) (lf 131956428636256) (lf 64875347197974) (lf 64875347197974)) (node (lf 51683154083866) (lf 101166076461092) (lf 51683154083866) (lf 51683154083866)) (lf 3227943))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 188423) (lf 188423)) (node (lf 123705863905425) (lf 112161729380396) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 9372063005305799114848) (lf 15235342531) (lf 15235342531)) (lf 57731139018789)) (node (node (lf 3288473613) (lf 1008922871206674439) (lf 3288473613) (lf 3288473613)) (node (lf 101166211170440) (lf 8855392017465150701620) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 8191048000041778364428) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 1237015) (lf 7822284261949826400280) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 8486457142587358347328) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112149942421) (lf 891813891356016662) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 15944730714125) (lf 9150422815860589019164) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 139654083887216) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843405) (lf 999890384124100646) (lf 1843405) (lf 1843405)) (lf 3195205))) (node (node (node (lf 221195) (lf 864793387331960843) (lf 221195) (lf 221195)) (node (lf 15235063971) (lf 8486457131592242069548) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (lf 65428391780423)) (node (node (lf 14027071633) (lf 1117012562409111559) (lf 14027071633) (lf 14027071633)) (node (lf 837765199746654370) (lf 8634103146174271488052) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449731143) (lf 7674638245168773726220) (lf 7449731143) (lf 7449731143)) (lf 811059)) (node (node (lf 48929945329673) (lf 139648178307096) (lf 48929945329673) (lf 48929945329673)) (node (lf 8855301943827497320592) (lf 9371972915721065496640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966907031) (lf 8191120065332397817882) (lf 14966907031) (lf 14966907031)) (lf 3260685)) (node (node (lf 10537312397) (lf 128653330300956) (lf 10537312397) (lf 10537312397)) (node (lf 4362592315) (lf 9150611993433217990732) (lf 4362592315) (lf 4362592315)) (node (lf 12913288357932668928030) (lf 882809987951788094) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3211609) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 8486421093999130017820) (lf 4228128799) (lf 4228128799)) (node (lf 8523358271) (lf 9372062994310682837068) (lf 8523358271) (lf 8523358271)) (node (lf 14967070927) (lf 936853183480332350) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217805837) (lf 1080966172666970123) (lf 42334217805837) (lf 42334217805837)) (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 7969660047360073564168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135255434215622)) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 9150639001836842729524) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 909828289194442764) (lf 13893198023) (lf 13893198023)) (lf 2023603)) (node (node (lf 88520954929289) (lf 8855355973274968883224) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 116561923440716) (lf 483379) (lf 483379)) (node (lf 1108007568621060246) (lf 909828290133966874) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 14966579351) (lf 9371954881531346681884) (lf 14966579351) (lf 14966579351)) (node (lf 1144019321196232862) (lf 9150621005030519259220) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 15101321377)) (node (node (lf 139275) (lf 14228185172) (lf 139275) (lf 139275)) (node (lf 15369347237) (lf 7527136372163099492404) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 5682263784414951669772) (lf 58829979639883) (lf 58829979639883)) (lf 60480320782378)) (node (node (lf 46732801122323) (lf 8486204919017992585240) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119165653132) (lf 136351925076026) (lf 95119165653132) (lf 95119165653132)) (node (lf 1008921229322190992) (lf 5903633724897170210836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2089207)) (node (node (lf 7969714099905612644488) (lf 9150593950447406153752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711950553) (lf 972878685319921696) (lf 16711950553) (lf 16711950553)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 810733698323546123) (lf 9463472261) (lf 9463472261)) (node (lf 88521357631641) (lf 8264952087519248678956) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115221553312) (lf 9150666044325327929434) (lf 106115221553312) (lf 106115221553312)) (lf 15772459235)) (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 8265060178308352278580) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 5682272791614206427148) (lf 44535388921869) (lf 44535388921869)) (lf 69826438324303)) (node (node (lf 117108257235077) (lf 8486313005409049673752) (lf 117108257235077) (lf 117108257235077)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 8191075026037589147668) (lf 14698569923) (lf 14698569923)) (lf 69826908110942)) (node (node (lf 102815008776339) (lf 7527082315773431414812) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288703129) (lf 131956697071716) (lf 106115288703129) (lf 106115288703129)) (node (lf 14698504347) (lf 882806693175001126) (lf 14698504347) (lf 14698504347)) (lf 3195179))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (node (lf 8265006124671624773784) (lf 126455380754476) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 46734412128323) (lf 9372026978707803340900) (lf 46734412128323) (lf 46734412128323)) (lf 125909316706469)) (node (node (lf 3288604689) (lf 1053958868151468043) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 8486484157588052852788) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 7305631306099873546252) (lf 13758931085) (lf 13758931085)) (lf 62129789599792)) (node (node (lf 10671546515) (lf 9150449835259330035736) (lf 10671546515) (lf 10671546515)) (node (lf 16174686383) (lf 8412697187890150195264) (lf 16174686383) (lf 16174686383)) (node (lf 14967054547) (lf 6272613645666841002010) (lf 14967054547) (lf 14967054547)) (lf 3318163)) (node (node (lf 15944663597068) (lf 8486367050803601473564) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 8634031101774372962380) (lf 32438948806682) (lf 32438948806682)) (node (lf 1008926177527169180) (lf 891817192172601406) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405487) (lf 8412724220483030745172) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114587295) (lf 909834883848290372) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017453136398098442) (lf 12885426183) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 55528894275619) (lf 8412724198492798189612) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106338197510) (lf 7969669054559328321544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 135255433986214)) (node (node (lf 10134659219) (lf 1144037459110920203) (lf 10134659219) (lf 10134659219)) (node (lf 26941055082509) (lf 9372062981116543303732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 7453340366678639755276) (lf 1712209) (lf 1712209)) (lf 135255098540210)) (node (node (lf 119307280507017) (lf 8486457120597125791768) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 936833391868379162) (lf 1777753) (lf 1777753)) (lf 3195157))) (node (node (node (lf 873787397950718084) (lf 702645113813434392) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 35736342749209) (lf 9371972895929856196636) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362584096) (lf 9150666041026793046100) (lf 4362584096) (lf 4362584096)) (lf 15101272273)) (node (node (lf 647185) (lf 15033171975) (lf 647185) (lf 647185)) (node (lf 99517413499013) (lf 8412580087702768582708) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 6272559594774731063308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15772434602)) (node (node (lf 29139004465157) (lf 9371648634557661675544) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719399) (lf 8412724206189379584058) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 828747003763834900) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 66528373178456)) (node (node (lf 7969822190145161560200) (lf 9150620972045170425880) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167217918100) (lf 128657491050586) (lf 101167217918100) (lf 101167217918100)) (node (lf 136903762026649) (lf 7969849211738563002400) (lf 136903762026649) (lf 136903762026649)) (lf 3277089))) (node (node (node (lf 10000375941) (lf 1116978478555529244) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454623) (lf 102266124582956) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033746499) (lf 9150612004428334268512) (lf 5033746499) (lf 5033746499)) (lf 15504007363)) (node (node (lf 1433759) (lf 954875276826345483) (lf 1433759) (lf 1433759)) (node (lf 12416589989) (lf 9150503893848021368884) (lf 12416589989) (lf 12416589989)) (node (lf 43985633099788) (lf 6272586616372495335436) (lf 43985633099788) (lf 43985633099788)) (lf 110621361578709332567834670)) (node (node (lf 117110136283269) (lf 9371756720948718764056) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622125) (lf 131954281152576) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 7674701299961603538964) (lf 46734814781461) (lf 46734814781461)) (lf 140204310257855)) (node (node (lf 981871590655615122) (lf 8486313007608072929308) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614280857) (lf 131956831289446) (lf 136901614280857) (lf 136901614280857)) (node (lf 120410684874907) (lf 972878685722574886) (lf 120410684874907) (lf 120410684874907)) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1335331) (lf 139649520484396) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 9372026979807314968678) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 125909249589412)) (node (node (lf 10805715085) (lf 1117009263874179083) (lf 10805715085) (lf 10805715085)) (node (lf 102816082665643) (lf 8412724202890844700724) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 747674511339733004) (lf 5436465223) (lf 5436465223)) (lf 16174940336)) (node (node (lf 13745439023113) (lf 119856968712216) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 8486511185782886891584) (lf 16174686381) (lf 16174686381)) (node (lf 14967054487) (lf 7453223280784909303834) (lf 14967054487) (lf 14967054487)) (lf 3227913)) (node (node (lf 10805813403) (lf 9371810766343270563868) (lf 10805813403) (lf 10805813403)) (node (lf 102816351084699) (lf 8412697194487219961932) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 909834889216999492) (lf 53332690034719) (lf 53332690034719)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 10805829787) (lf 9150539909450900865052) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 9150593983432754987092) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018337) (lf 999907975907491910) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293049477) (lf 954868683179196480) (lf 95118293049477) (lf 95118293049477)) (node (lf 10773348927598900822020) (lf 9150611975841031946284) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165251) (lf 828753600028393480) (lf 13893165251) (lf 13893165251)) (lf 66528037642341)) (node (node (lf 10403111059) (lf 1144039658134208523) (lf 10403111059) (lf 10403111059)) (node (lf 26391299260428) (lf 112162668904506) (lf 26391299260428) (lf 26391299260428)) (node (lf 12396716465226540220432) (lf 891789699415851020) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 991351)) (node (node (lf 101715094446217) (lf 9371900836136794882072) (lf 101715094446217) (lf 101715094446217)) (node (lf 837768498751226002) (lf 139651667968076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769369) (lf 828753601639006240) (lf 66526963769369) (lf 66526963769369)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 954846692946640920) (lf 2483101701) (lf 2483101701)) (node (lf 35736342732817) (lf 9371999917527620468764) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691389105) (lf 8486511200076538052698) (lf 106115691389105) (lf 106115691389105)) (lf 1013431976446263456)) (node (node (lf 385031) (lf 15301927012) (lf 385031) (lf 385031)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (lf 62129856929895)) (node (node (lf 83418980732527781374738436) (lf 8043555118842196099096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 9150620990736868098106) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 6125039689778361270292) (lf 6107586579) (lf 6107586579)) (lf 16712122584)) (node (node (lf 85232590831888008332066826) (lf 6641602571436743295004) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228177943) (lf 125359358771296) (lf 4228177943) (lf 4228177943)) (node (lf 52232909840411) (lf 972865487422292000) (lf 52232909840411) (lf 52232909840411)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (node (lf 106113677893777) (lf 7822284272944942678060) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 9371999954911015813216) (lf 15235326147) (lf 15235326147)) (lf 8634112179769926238370)) (node (node (lf 1187857) (lf 1117004865827602439) (lf 1187857) (lf 1187857)) (node (lf 828759099600830600) (lf 8412670159695316156468) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432139) (lf 7305604284502109274124) (lf 14027432139) (lf 14027432139)) (lf 110621361574202983892762670)) (node (node (lf 7822230218758660702340) (lf 9371783742546483036184) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446929) (lf 8265060184905422045248) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734747664404) (lf 7969714098252183502870) (lf 46734747664404) (lf 46734747664404)) (lf 17114579134)) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 136355146301546) (lf 16711622809) (lf 16711622809)) (node (lf 1794253) (lf 8191246172719034187814) (lf 1794253) (lf 1794253)) (lf 3326257))) (node (node (node (lf 10268844169) (lf 1116991672695062580) (lf 10268844169) (lf 10268844169)) (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 9372063014101892137072) (lf 125908377182403) (lf 125908377182403)) (lf 61029942616135)) (node (node (lf 11879456905) (lf 1026940568519524363) (lf 11879456905) (lf 11879456905)) (node (lf 129205167038635) (lf 9150593965840568942644) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 8191120057635816423436) (lf 6375989323) (lf 6375989323)) (lf 974931)) (node (node (lf 48929945346057) (lf 128653061865496) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174817457) (lf 9371954901322555981888) (lf 16174817457) (lf 16174817457)) (node (lf 14967005335) (lf 7453250302382673575962) (lf 14967005335) (lf 14967005335)) (lf 3178765)) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 8855446073854818779212) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825364451359) (lf 114361558171728) (lf 69825364451359) (lf 69825364451359)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287689390) (lf 9150611997831264501844) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 53332622901280)) (node (node (lf 918820095555379332) (lf 1080969471201902603) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565667) (lf 9372062976718496792620) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 101164197462024) (lf 1663051) (lf 1663051)) (lf 61030076801099)) (node (node (lf 14161240211) (lf 1144050653250650123) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 909804097925365772) (lf 132506252353741) (lf 132506252353741)) (lf 17114800375)) (node (node (lf 119307817394313) (lf 8412724187497681911832) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557179412) (lf 126458065109076) (lf 3557179412) (lf 3557179412)) (node (lf 12691900407449987481624) (lf 7010528447911373914144) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 1116976279532273688) (lf 4630618117) (lf 4630618117)) (node (lf 87045020344130017658339344) (lf 98967589650476) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194036617376) (lf 9371954915616207143002) (lf 869299194036617376) (lf 869299194036617376)) (lf 7181492323)) (node (node (lf 81605370723245044590002182) (lf 16107044871) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173263995074) (lf 7969660049559096819724) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 62129856897071)) (node (node (lf 117110136283283) (lf 7527082313574408159256) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 9372062984415078187066) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7305631310497920057364) (lf 14295916691) (lf 14295916691)) (lf 16711876792)) (node (node (lf 120407194837147) (lf 8412490002516081475612) (lf 120407194837147) (lf 120407194837147)) (node (lf 64874541793302) (lf 136354475212896) (lf 64874541793302) (lf 64874541793302)) (node (lf 51683154018330) (lf 855774096536354852) (lf 51683154018330) (lf 51683154018330)) (lf 3260711))) (node (node (node (lf 319495) (lf 1026915279751708683) (lf 319495) (lf 319495)) (node (lf 123708011454617) (lf 116559775957036) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (lf 57181383442500)) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 5435957261) (lf 5435957261)) (node (lf 101166882275464) (lf 9150539922645040398388) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980237) (lf 693631315408535564) (lf 13758980237) (lf 13758980237)) (lf 62129856716849)) (node (node (lf 2080579607) (lf 8265006119719660945432) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333678096) (lf 8634031095177303195712) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564368533) (lf 972878684648833046) (lf 14564368533) (lf 14564368533)) (lf 3227907)) (node (node (lf 18143888187405) (lf 9371783744745506291740) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 139654620758136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843357) (lf 828759099868315690) (lf 1843357) (lf 1843357)) (lf 3227973))) (node (node (node (lf 352267) (lf 12482723851) (lf 352267) (lf 352267)) (node (lf 11476983971) (lf 8634031084182186917932) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 5682263782215928414216) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 61029808136231)) (node (node (lf 14027202705) (lf 1117012563415990362) (lf 14027202705) (lf 14027202705)) (node (lf 1053937981860438178) (lf 9150611980239078457396) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449862223) (lf 7969786150348663422988) (lf 7449862223) (lf 7449862223)) (lf 679987)) (node (node (lf 48930482233353) (lf 7822338305145354944536) (lf 48930482233353) (lf 48930482233353)) (node (lf 1466419) (lf 9150620994035402981440) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 765696606430642202) (lf 16577716375) (lf 16577716375)) (lf 3326221)) (node (node (lf 720662262378037388) (lf 131951865233436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244511) (lf 9150621000632472748108) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357382577569822) (lf 8191246185913173721150) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p35070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x663b480188ec71d8c00c475f8ebe00627ccc2031f310a0e39182829c9303f472442c180ce0b0224ec069093905a603281689f431c8439b4e53809a394a70fc0671c3d3e7e38e87009f3b05fc1204f9b80ca08640c481689daf086403281811dad3e6603e810703b206d203ac61b00e93e5e329802e9f2b054c2f0809e9f27019410c818702d11f3e19880e708560d623e3c7cf0f8d3e460b58079808e018c07680789f1f087431582648feb15042e847c18fb21fd23d0c82b0f411d9600c87650f813e36033821902d13e2e10c80d49c73013471c4ebd8e361c0205fc0bf0dbe3af22dcc5b90e010aee02f82ba9f1303d47c3c06300f13e160318f848f0f1e1c05f4f858b5201e27c1c0ff1f03140c06a4f7f81fe3df628280d493b3101c4ec4f7b86ce03527bcc0f701a91e4e41187929eef1b7c28b4f75885608fa7b9c62b0b113dc63f2876a9edf1e8c3f34783817e1fcc3c14f6d8fce1fce41687f29ed70d0406a478180b602fc3c0882b0ed601c40038ec686e70dcc06a4f6981f609923f4c053013d1e1605f87810f0a20ac414876b0fd201bc004848c9ecf019c1a180d49ecb147c379407580ea3d8e78a82449ec301440524f5f806602327aec0e309ea1d827adc7f70a2d3d6629080d48f171e2c05f4f578e8a17fa7aac0bf0f0220ac3b580709ea7016c0b981609c8718647214f518ede1fea3b0c05b0ec13d3e1ef870094b71e0405f4a4d949a102c52d4ebd9d7a0d7a763cec7057501b602d806c9e9b1dbc3e84f4b81c23d2602d807480db00dc0364f4780b63b9a7a2c05b007201ba7a1c42b06bd3d0630c85189dbb02fc76e82448f9720543e547df90521f7a79fc10f1e311fbe3ec87ee9dfb3bf405f4f3d8f0602fa79dc3dd1dc302fc77081b49c8702fc28c8e430f013ce602d80d9011201bc79bc76f0ef50ba603f82e89e6b20043ec877e9e1303c418f8f089e6709fc1a3830492933cc44a48adb02562742798cf31025204b45094f31932204c44944765902a1d92797c58d0316160a796c5331e5716542aa47898f1202fa794c383073d3c9e1c183e69e4b101c2164f238442109a790c38708160f8a775c0ef1dd51e3e3c7882d0ed93c7e1c183e29e3b14cc3804f1b869a0b7a3b3c0ed0ecd3ae60618eb89e33019411281688f8b20ac3e24f1788520d7a3dec8290f793c563d6876f90521dba789c173047d3c461c1839c9e1f03f431a826a9e1b03442134f0b8f8e1f3c1ad4e6b809239aa3bcc82d0ef13afe75f835a9e13014404e4ef580fe017c13a8ef505d61eec783c82d0f8d3c1612c84469e07017c77a4f018406076c77fc0bf01163bf63c0882b0eed3bb607984e30f73014c0504767808e02723aec7b90f821d743b3876b0fda3bb277dc785017d1d8605f87810f0a1d743b0876b0fd23bb67768070891f02fc24787851df320a43f44ef78f8220543f64ef584ea0aea779c44f09293bc63bc87cf905a1f3a777c50101a91e6e414879a8fab1d9c3ea4eed8012123a775c1f71d711e5e41587969db7017476d4ee980ba00dc07081731dcf01b475dc0bf1d761daa3d3c8230f4d3b4e76987b89dcb20ac3dc47a3905a1e8a3f2c82b0fc93b8e05f8ee18f4620b43c14edf8f52090276ecebb0f513b6e0858ed9817e1e143b0879b02c13b5e08781688f3b1e7441187be9dab1e5c769c82b0ed53b463d58ecf905a1e3a766c4d909793b2e3b387c09d9318f43514ec78f8202fc3b387889d8b0d241804ec3822e0752760c3591d7f02fc75ec7cd1d7720ac3c04eb9809e027275bc0c3018a109a75ac7130e913ace38c87489d630aac73b44218e261cc220fc421019e107a141c5a30e750a0614082830e1d3abe12d8ead86ea111a755c6ff0b793aa60d981e29d4f1c4c3a54ea5869a10b2751c27b005d3a8629985bc9d3f1c6c3a54e9b82823a6a74ec23b085d3a6e1c683cf075d3a6611c842e9d2f143c3754e9587963a4e1c68149075d3a4638f87529d1f04743874e8d86f60da406a4e8b805200ac32b4e8986920bf23adc34705fd14be299853708da00643ed882b0eb5149629280c70a5d3a1e38d840707753a1600e802b09013a0e1f983f704f23a061a482fe9cff104c1f94e7d8afa15d40904e7b8bba099c132821b0881162e22c858a9cf3141c22c84c09cef0f141d64e758302043c0a84e7386b639c63dc882b0f9939be06380d104c9398673085889cdb01a4394849c9cd7018c07a819300f139a60048005000213bc24681611ccf1fac732c8230f39398e1c683ac9cc30874393861084fb0334017427b84f609f43874e5f8a12130272ec7230e6d394603180fd1ca1396e07a8219030e098a72cc7030e12161a72bc7210e79395607a8219030e0992729c0f500c639460cf80789c9f06542d9480f9056203a726c181021e054a136c0c1019209a2133c26d0186099a725c71f0e75392631685050a59391e28a8e458fca390e41587f68b17141c25c45858b161c142c24e41855619c271bc4531c6d38fe281806908a2127271ec21d0c5a14143084e3b80c6140c24e4e3980c603e403c4e3789aa140425c4e358a86151438683ad1c670acc150802e9c631c5c717c5970e6538b625285ba9c5709fc17e4e29894a1702713c11f039d14fe38b87328a7b14f429f802e9c4b1ccc711c6f9073938861c383fd07c1387e13f83470581) (ReplayFast.packedGroup 6 0xee437c83c0a2571a8478551298b6e12a2893c56b0d0d449602a8156a247169c39b51219ea2145a7efc0431fbd447e35086d2a23b0d2406a511b8d5e39e288cc5510b311e3e2a8878f00dd445e08e83eb03aa182420f5115820a042c653478f8f1e04da889c11d03a9444610d80d49db3017476c510f84163ebc3d281b4a21b09cc18682e88f8f0cb41ac87c705d1442e196827306120baa884c4fd0cee1252778cef106b5441e36f835e8913141c244510584420fb41a4841ca2070fb47445101810e134a87fc6a507f60b8c1f850fd8dea1d1a87dc0f1014143e60fc84428beb17d43638746a1ef131430e50f58b621cfa879c63b0cc143c61e9873ea1df05041d750ed85460eb2875c149078e0eba0adc111039905560ad801d02a943a635c8748a1cf0fec22150e586921092244c459093911fe23f80210911438e26c8524a1c303cc05050df80a6137486ec4530901436e39b87030cd543661c0839ca1af1c2c33750d58bda187a869c46909a1434620083e4a19f01ec03f9096a19b0ac41d950cb878e0ed2864c3770dd9431e29d8564a18b164439950c385560ed2860c5950e6542fe1c0840707791156384866b0cd2016422a8480a17b0bdc1fb50bb8d2e1cc2353c6b90d4d42e632386aca16f096422150b58b2242a2859c37f073d42c6325802ea15f01f404090ad8bda16fa855c07d010241d21f3c6ff07cd42a63898732a14f0ddc22350a58692108a851c55521431bdc399509f8476188a84ec6f50cbd3d763258f5c86e70d8c1b9509b8b1e1cca84cc14d0765425e1aa8312a12b04c40f3509385560eb2848c2f70d5d423e323866aa11b0bdc1f8508b9d2e133a844c3710de1421e13c82fea10b020403d907ca1070f147315081810201fc83b507f86d6110283ec513099d41ee03e807b20f308e40f245238a46035283bc63d0d5141d629985c09e470d241f68f22a0e71c9c3ac507180be1fb477c8ecb1df6003c15d506f810213e440d506d81de035280bc0fd202d41ae3bc87e6a0d31254833cf7100e1419610e80fd1ef9418e3cb8776a0c3077c044505f8072038c038505d8c9a1ab282dcf7100dd4166023809ea0af087c08b81cca0ab172c71350538db619dc36850518e4e1d4a827c1690ade06ba826c111042e07ac0e6504b81be00fc265808c9e170c241398f0aa09307e413147658eca0aea821c219087609aa811ceeb03ee410a72dd0231cb5411e01981db01153e5e32a8f969dd710f407d8eeb03ee013c18f809f0bc2403a822c45d08b61c3a79dc07f066e3cea769ced30575410e3198266a0833eac240503f8a061272812c1f720493fa60278fe8a07b1c0c39c503b89e2206a81cc62d04d540de39386030ea940d601984cb00de40ce79b808aa0631dd44008518a05b0864816502f844e05a2816c43d205706241314edf8f2e3b7a814c6470cd1409e21b841c9faf0cd413a807f00be1e243e58fd6a04b0604131502386d61d9a7c5c0651f15408631d8662a03f00cc037501d81a6149a80dc0fb0c66149a80cc5b50375405e3168268a02b08a420e501388220352808c34504523dfa7bbc27305d63ddc14a500f82a6056c08983aca01b186c28a500b88961232804c8190f85401e02c8480a00b19cc24e50038482022c3bc87aaa0033eac2424fff8576005c24a4ffd865e19e436e86d09ff71e443bd4ff98f4206da7fbc4cb01153fd63cb8fbe9fe7186c1204ff182c23fbe73287629fdb140c2934feb87060f827f4c0f303fa139404f4fe788a212027f2c38707c539ce19786790dba39cc15d4fe390363b7a7adc81b1eb53f8609e829b005d3f7e2a881369fbb0f442124fdb860e02827ecc76b1e913f5e1768fd587b610727e9cf8d1e913f461ed81b49f4f038c7d34fcf9d961dcc7a44fcd81c63d227e5c21b087209ac7e4c5df04c53f1e0258f869f8b112c24a4fc38e4e1d427e0c10f02d13efe105810b02c13c2e1968f0b05d53ef63fb85149f77082c0b04fb987f610ba7dbc3db085210727dac45109053ece22884849f631dac3cb88289f5f1e6c0b04fad8ede01c27d5c45708aa1c3a7d4c20f10353e9e36f84f30a2d3e9620f8fa38e4e180c3a84f8d8ed61e5c0b04f8385263dde3da87c89ebf03f42934f5d8c9200ba77bcef7092901d602d80749d8f017c7634f0181b63c02297c5350a5d3d5e0248f869ea703ac7bb4f4381023d723aec0610eb93ba61028ee89e83039428a4f3989e23d0277ac3311e853bce27f8f569cf713dc7794a5b80f63ce2416c5e51cf520ae0348f82905308147a9482780f63d7a412c3351de901c602d807080e7016c039406f80b601ba0dac07d0369023603d808c812301ec04842eb80fe0baa0dbc07d036d06ee03e81ba89230184248408980f60222255c08109551236030848c892b018424a449380c2124a0b0c05d02c112a604084a8895b0204256408b80f6022a047c07b011d208e28984cc85db01fc17644af810212ba0dcc07d037120760c48f8c8ebf20a43af4809905220223dac8290f691e464148790903720ac52d47f1905620723ecc82b0fe114e63ec853890331f6441348178fb2206a40ac7d9102d20363ec880c90031f6440047e38fb21f8a409c8151049202e40a88188f6f20543db48039046204a3eec82310151ebe41187ae8f6720b43ee4769905a1eca29cc8030a71)) (q (ReplayFast.packedGroup 6 0xc0089136a57317842415069871a0fca7edc44b09211f3e18487ce8ebb41a43ae435d8ff61b7c1998efb0a32145c11884c31fb60d7295bc7270a8218242c152b580aa0562959c46922814ac69578bd30d6e2f62957c6bd0d722f32956c97b0d2a25d2613cab9173a04c44fc4bff984e11a45ff52ab8d221a5c5e852a9979245145e14a5b8066296a2e5c11f0b954a9e0c78078a0b303b482c52a58092043c0c18152a54726ec4df846913794a86547846914f5056e111815aa53f1c3c7d5929d8ca200ba94dc5910e5d4a6622684c509514a5e1fb84268eb709fc3ad51ed823e173c0ea419184420fb41a49291022e1074791819103aa15048f692958e4e160a812c21901de4092022c0450cba11ba949c5090b9a1842948c1171e314a3e32984b30d594a363948686a5170894212528984ee0b02943c2f706454a16265803f01be13bc225900b0fce3be43d987fb08da164c28a528387021c028fec67f23f94a060f6809ea4ff07b40e7527d8b9a073a93ac20524e949ee17487cb22c549e606580c107a20df2910c06500d2161406680c9244149de2ef8526a4eb039c76c52738a4e49c62ed8480a4df0814936c10502c149ae1098160a4d3135471b92678baa1202932c3550869498e167866aa4c3152c09b525f83be036c045525d8076077409b525b8f221e926b6c03b01b635b292cc67b065e039c83884950022005c900525780d2019c92ac7290d19494e187808ca4a317e440a879ea49f18bc293524d8f1620542fc524b85ce3882924c06900ca1c24381858ca48f1af42038eb2a48b1e7c40a85fca4871c34920c7070b1948fe071832f247b206c76c876b000a01ba91dc2751d8d48e614883a29e0719e48ff4335866a3c0a91bc5dd090148ae033922aa46b1be41cf4fb19f6201b2919c7eb1df2399477d800d02c148c62f085b2a44348842ea8610a45f1914335423d847a3b1a916c7090e061622915c06305b53c0603e8f008d1f1ca470c468b8d1e1c0c3454ffb802212526b6c1df1ff5339e9158d6d03ba339a915c1df03b2335a914c7130e8d12d625a86aca44f09c4900419b833615842d9520b8e4a482a912c44f09513b6e1058edaa44714cc2a952218e4e38627fdc08b1ff604da90ed2171cba163c90e816b1162483c30f5069802e001c834521f870246fa90ece5d0b5620ca6edc06500c6376a90dc76b0fca123290cd06b0115485e39191d4a42b04b42ac521380da1dac15c881a9c3b1c8c70cc06900ca14ec2c44e17993605d46464ddb9a72376c641806500c637760b68c8c9bb7019469c8063192534e669c817302f234a269ccd3902de35526ebce171bb6375c33b8ddc9c2f387470b86791c31387633d867f1c3948462038e9ea41f22c4419823b112148360828ed8a41701a4033868e9b471794240484588261112417c845105d237e41b88df0476225a6aec71f0e7132666ae8c9902e6368a904c2b121af435c1d652078c8a1a32902c7710fd6480e246800900dd48061978ec68ebb1d7415d51ff84e247f619e82baa3f714547d6cfad0ff547e613e849ca3ef193434351f589ba47ce22984b8a3e3030c0628609084d47be19980dd1df5172e2e581d4a3db104c30481d4a32316dc0dd498d8a86118438749458b9a162a492d1910da12136119842e906320c44268925025a283a426c12902622632418c945139a04ac56b482f905e20dc0988830908b47b4422812d109947b6095812910d947ae0d985bca3d3021c0f451e78e3e1cda8f2c7250ea1478e38a872ea3c318f432f51df8cc2477637a8730a3b7086c88e51d9a39a1bec35151d78df6153c33151d587a61ce28e9c6450cd1474631d865ea1bb19ac334805921b9473e1c8813f076547362f685baa3971adc31f86a2a393101c21751c780a602928e2cdc11b961a846ea51c385460ed28e0c5af0e753b4e7698070a37f1c7431f8700a37b1c943a951bb8e2246e61fd8752a36f0e1c205916899e30c3c67851b58e461ce28d9c71d236318ec38051af8b4e1cfa8d6c7270b0d46ae12f8446a35317a43ab51a788d2197a8d2c4690aa5468e1bb86f2a34304b41cf519f82620e7a8cec1232319466e38b8730a3330e048cbc129073d46561c0839ea3271b548c8c8130f11463e31e8660a31b1644851518b8b2644fa8c4c5330b26461e0968554a30b17a42de51838b5646061eb873ea2fb0e1c8b44d3b870e45f2698cd3b1a6145b629985ed1c5934ee8b68d3b03ba3392698cd311ad545fe1688446a2fb06cc1f1517b8bda16f28bcc03300de3cdc413517787fa10ba8bac5910a7d45ce2c8913ea2e31c8c8b7c5ab0e7534c669881df19a945b60ec81db196945ae3618eb2a2d30b9c1f05167850a0a1c38751658e1e0a1c1fb516380fe0cb43c4516189ea113c24a8f6d095d457e27c915d889e19fc24a515b8cfe124a8acc4bb0bae13028abc08109ee206a8aac33b042a3bea8a9c6150bf94546078831b0141453e11083ed0399444607d9110a29b03ec8a5c21d01a90c661a0831904f20bf28a4c697179d451e38a8730a28b1a543498bc6a2871a5c332513180ca44c28a0c63d0cc544fe2998554a27b131c2628cb6a2770d5421651238e46448a89cc44f09ea44de82d848ca26b32fc0bb8ca4a26716744068774a26301a42c2512f81fa03bc65e512d89de0f0683384928773) (q (ReplayFast.packedGroup 6 0x17644e585d3262a479496193a913da27944f3859126014ea641885d913964e3c2e992c307f647949d893a9277310b41a68323276f0a2c86c53a9a7522752961c8310bae127c9d8930f276e45d49dc51e38d26478a920c58f2481272e2e985d70bb220c49da89caa48349042c184252585272e9d889caa77b0314069836309760c94010809ea76b0dc49da53bb8e1a173c1fb53b186de4e529d6c6c326b5425611c83f707e206c41fd90790862020c1a68324939720c42eb93990bb2127c9d889cb189a28845fa8af3183b11a497149cb9396313c9d68bf89397425450e89cb275e163c96e8c1d143d42569dc813107460e7c145837f064e0fdc04181b121294ee657793ad158d4ec62eb85d9093e4ec49dc8c6318ea2c1c6018a35170204c423484cd0ab2185490853b98b224ee49d789d0a77316448c690a916114ec641885d70bb2127c8ba93b1145a4eb450553b1a7622dec9d68b5aa76308e49db813125de07a40d8808307ea0c941fd93b0a76f2bfc56793ad88d213449d69140a76b0c8c19286f3054a4ece079809ea7630d3421853af8e661bdc38987351c4a154c32e8a2ea75b0a2c0418326a7570a2c19153a9939a4b744e753a595922b2c3618ec89063175c9d28830a74f45d457953a586de4ccc25d846121b94e8e25d93a18a021baa9cfc3fb08594636098918ca73b0a2c1ce539ba0b20ca29cbd33b09754cce28086f0a633163c60e531588261d542e38e7f8e0e39fa418ca3710614c0e28084ba983b15049ab4b038a1e1bca51bc3710dd920c617185d72732176424f88312636479451b8b0320ee307461592dd1845307683b934523ca306c83b90a325ba4cca60dc58f256d2c0e8f28a37160630742a08727262a4e72581cb03258a306a581d2c5261e28a251bd397146e41dc96e8b02946f2bf49628afa90630b8c2eb9399093e15044188a3720ee2e8251bcc1d258a306c35487290c721bd42c193290b1e1ccc60f48318a824c6417782e30bae4e642ec849f10624c0c51b52e382623cc69718556946f41dc51b87230b0616ac7988b9108d2156251bd077273611a42ac8131146e28d29cdcc0327362822418c54126320bbc17185d72732176424f88312607163c2c185850e0e4a2c2e383f290634e7439185830b5620c49818bc4a73b4e74631939b14554e7635486fb184e15529cdc13121454c66171849f26314e6622c850709754e5e57f9077160d4e561538322a71f4b0c3aa5241a4824e3a9c9c5ed2723101c75352418442089492083f6a71f0fc41fa8707043e16329c6c3f10442073a9c5c42507e14e261b78324a70f020c83c5385a58e220247cc07d00f64252473c8f920ea239a9c1c8f12156240a9c0ced70b094dfe393870ea69f0314063934ea6fb06cc4fc5177847245da9bdc697157d253e718894ea6f317b47535377976e165c4b9537581a21092494c23912514dce34b8bd6a6334c6455e53718b1e14fc463536f81a205a29b6c02900560c1406984c0a6d7033c068934ea6d30d249b3c22108454d9637a86a8a6c700a40ea53618a8600ba9afc12d1e594d761b78328a6b71c6c9acc4070e91091e12380d4a6af1ca42c153558e46160a9a9c1311e514b2696486a8a677118499d535186821bb213cc28704f219aa9a7c305005a13029a6c69508414cd61bf9334a69716445dd53498d2a478a9a3c59117794d169878a34a6871c243818582a6830fec3a4533f843e045c0e7533d8b1e155299dc4530cd14ce691a8730a66f2634260533583620fca999c13114614cc631d86910cbd4cbe1b592f2a65b0e047cf532b9c3e0b62994c7210d0d4c9e16a8328a64b1c8c38753238d721b0c5e7532188be00ac39181690b194c7e0178395263b1514387531b8e3e1d4298cd07715714c5e2f69210a62b163c2c14f5b81d63d6a8bdc53322f54c4e067826aa4531ae4914531186d60ca2957d2af17a94c3e0989194a61b04c42aa530b8d7a3aca984c21701a91bf683b86a9181e287437e919ea60f0a9c3375305847210042175303a5ea1552980c7150e654bfe1538670a5fb280434b89fea5f716445e452f98b222f5a97bc2a70cd54bd637d86a8a5e70a9c19452f182621562977c23903c54bb638f8754a5d708e45c152e9842e09a2973c36d06514b962aa92e38dfe0e7a51bd0a9146d4b862c88ac0a5bf08e431151fb81ca47ea827c227209d3f861548fe09e77083479d407581ca01d296ec693228d48160729204a3df01ec8f7510781d6441a8aac05f22a93e760708f9ca2a713c48a9512d81ca44b288bc229222d414e27e9052a5b703e47ab52d989e63d4a821c0fb20854976083925ca4a700f492951d98d7247628c8c20f2321456e27e915aa2931a4c8a44ff781be3fda888c3452221443e085910ea0c300ec830503581be40d279cc0e91e713bd60738ef49de708547794e7b80c239ea94cc4ed25314a4e1119292a5af088c93e52218bb6488292fc03b24bd47061ea91c0a1e71a448795017843a405a96ac3c5218540b607d902c904f036441352d38cfe22f2968c38d07e1172e11185ca9c3b168c70e52cf87aa45c282ac22320a938ae1a38e2aa59b0b5437752cb8cfe1d72964c6fb0b814b1e03e807f1e4d4b1631f86a8a5871c1c1f85127a24e1cda960c22b069a111a95fc6970e694af61e98d5ca5771c848ea47858f0a) (ReplayFast.packedGroup 6 0xadc924c3810e2e0eea13ec1c1037a0714325864904fa492470153fb8e16192c53e53f9987a14cc60b52e1956e4b8455953f780c6019c16f53f5a7be0fc29f2d3e51c054fce0e08e82a7e3144c55853ef897a4fb6284931aa7d70aac1d94e09836238229f4c63f0d6e1a929f3c6b90e361d1a924c61124914f9606582fea7c7168c8f353e1a7be0fca704c5e927b9381629d937e9c074f7c01781c114f936b66d68e050c3636c26d6c6170c2a36b26d7cdaf1c06186470453df87260e54017536f9cf212f49b7858ca7bb39fc9e953db8826110a9eccc7306aa2a6a9ebc4130ea54f5609b8ed104814f4e2098754a7a3114c25d53cf894a1bea9e6c3930c961c3a9e5c4a523b14c662898bb0a1ff18fc36190ff1d65306e1718c1aa3f3129492051cd8c9619148fc4b57a6b62d5a4e5c669139619c274bce9707391bee2f690ad239a06c437d86f70d521d2c1719318a79316ac72b53c787e60fdc1a4928aa78b42cc548427984f20bfa4f1c35513c5308e2898087099d1b9e1aa86e697cf29fc5af8be718460d5428986950dd14f0e322866ca783144c96f53bf88a612fa9aac53b26a94ef65ea869717894eee2c79234a77307ac0e753b58bda1d2a54ed0b315394e5e2809396a53f1ca494f53558b464d529d7c2cb0d153a0602780f1013929f61fb8e8107e502169d78a7d0bc202129d8c70b07e14ebe2ea8084a75704a40f3429d8c960a743355235a46a1cca14fc64b053e19aa9d2c7290e1d4e8e3888732a74342a4712829115294e3e0739226a71342cc53f532187a60ddc16c531987f60fd298acf99085d4b0e203874aa3af117c8eb52a388d2488a90fc8130fd9300690f8c00a3af4c842d58582a21b11a45c8465b8cb61c02858c1b105c60fda810c59117813dee2f28bf09d7b475c3804ea58aa20e6c8a04e9786fe0fc260dc1b107e92fae17f83f095f744fc6204acf810e342a042c08514fa2b2e26b86ea94fb4e8425e4a318e0e1c2c3434a2d839e10941fa40858bae0212515c58f23cd28a62c88af0943319c4335847b2161284e1fd8ea49377143c4dd4a0986ee11024f1c2390869275e2c889f693971c2c74149c9851619aa4e3c0cf04c526fe2c78736937b04b449049bb937e10d24dbc3a3073e1bfc37c85570cba1cc237ec3791ef5021637e85d9258602144db89bd141e42cc4e449b78dfa26dc9618085262a127c4dd8a5714fa2d524e0d0b3150526ee3ab83fb11c3238421640858dfa26dc2ec91e5010a271c4dd8a09138228c45158469052240824ddc49f0bb247944e589d7221a42cc4dd49d7a63628b24e5c9cb221a4e244dd49cb945218fc38e838125061ccc2a6839e938f176424f89c7221a2732042c6fd136e4c3c24f89cb23ca0f6c24f808513ae443498d8afe93af4c6c567408593ae021455c49d795964b7456449b78bb226dc4eb8a191392127c509924114224e6434582b72192281c4f149d7936e2e8496189b70dfa127c9cc89d694fb021c84549d79566275c53e8afb010e133c2878b9d052226fc18b4afba1662f9253ed24114fa1a2c57d90c914ad2bee15b8a0787023a1a4ebcbeb150a30840438291099e306c18b49bf869a1bba4dbc5d927321bf457d89b7137e28244e089d7258628aa4ebc29108d2275c51a86630df618ec2a98a310b1e3e824ebc6650d26198c51886fb2632154a4dfd2c30dfa176457d89b72732127c4df8a0713ad28361c08ebc940f4e6424f8a0726a228bc5169241274228a474b84ba940f4e6424f8a0b141a4e8492084bb140e3a5e230932893af127c4dd92a31d2d26fe2ec89d7137d4e2650290b3852243624ebc9d726a228bc92093af263228a24ebca05052248e49d789d18aa245024dfc5d9137644344df49b7a732127c4eb89b713a24e2499d84bb0a0242cc92089cea713127c4e889c7139a4d46234907709a20c349594afb8dfa2bec987849f2586272a859d22f0d160b0c3774b5d851648ba57dcafb16ba04c42e390b307ed2bee57d92c3a6764e8a920c63f0d861a8a886c4691d2f3a5c2664f838e7230b616486ec95f72d749cc83db093e171c1fa83f707f61c1c3858afb185a0216042907695f72c048b5868715f530b65688687274902162348ec9067213449598087010a09cc7c1910c98370d345814b5d8dfa4e8425d802d15fb4d4417f4a49810e0c524e5ca4915fa2b3423488dd810e1342418c051013d1bf62eb85d910621bf42e383f511ba4c6c9de93b50849237606180d10976008404f93888dfb272c2eb85d910624e6437e91e5271e4c541fd85d316ba2b7c50b8b6111ba305a5aecc2d27722d7438a8c1b0e6530b655489c91d322b5237ec9cb0bae176441893bd27764e649da86fd185a490461546fd8bae17644e58831276a4ef49dd93990dfa28649208a168dfb175c2ec89cb10624ed496186fd16c223742e98c168dfb17649de93bb27321bf45b192418e26490439946fd8ba61bf2470c34d0dd91bf62ec86d9093e4ec437e48dd8472425421a837f069a4eac1ce46fd8dfa0dfc1ce828b06460d3421684350472101c60c46fd860e0fc41fd842d212a10bc60c88dd11c21bf46078ea7045a08dc1968ec909fe3afa961caa915c227942e98ad493cb08e48e449cb8bae17649cc89cb0ba627949619195026228d460d853ea7530a2c9d3c34d06454b0e9d38b0693cb)))) (q (q (ReplayFast.packedGroup 6 0x2dd41aa940d28310a861c6891b0542300462242a1871a3ac448d838d106a178c09391a117e22a2c60688ff188e2dac2899403283a1b9c4ce86b70282310c1d987250d0e0a843878c0388b6380a48dc38d12363ac41c685e3234231cc6158a9b18062e0428993d9283a26c40a083b3051610b4a0d8310a83b164c84f491b871a3ac448d54158792357248dc38d0bc6505448d8c011505246ea0a891b071a178ca0e91a116c226545f48355028212941d98e8303624b24171939f25a15076a0a891b071a178c6008b6106aa17baa0dc3fb05c64b42a0ad41523420e349f2897aa82b0e3415583b30246462a48dc38d0bc6049c48d8c01185d246e1c68835282a050474d83b312360a84a018e03282f150c9bf5415871a20d48d0891b1366500c2c98be1244550360d8939f20d1501e399859527ca268a9fdc1231e594f961e590ee930310b41fd898128254c661c68eb0a4af0f1c87751a1871a3002873c509097930061e6909297c311944cdc2ab0cd90da61b4917a930306c483441278bca049a1b4c1b104fb0fec834412784fa049c1c688350bc60da44cd8c13183243fca0b8c11038226024cdc36917522eec2f1827d024e0e341b48b8b282e06c4a0949879d9e1f9a1b4c5e3280e0da45da827d06d242d45d943698bc609f4093838d282e06c48bd83689303191439492570e1e150c4c3436986d22e5a13ec5e504f9256e2f681b11d4109f64ad9217047a260413e8ac69303256c90b823d130209f4562498192b6485c11e898115a24c5c5534981a42e09f24add217047a130c1ea827d871a20d42f19417037a070413e895b130e00944c04987890238cc336495b8a86256a4c0c02f27ca032c21292d086d3504c1b4495b8e4609f4387483582960acc1d94743879a1ce21eacab7156a2af425286fb15850da68bd8bd8847b0e6497c92170bb24be411e85e506d2178c6ae91e70e860f5441a49378bd20fec97648358b1e2d1441a93190c46187411d85e925da0fec21683d713360d5449b43d5930217946ae91e707aa06c4872895b0b1e2e1c2998ea10aaa17a409692ed07f610b41eb893306aa261a1ead3fb07aa505a4c0d1e70b1e2e842998555025a16ac4bb474398024be411e85e30e86479c2c78d5d07ae2e644c08559025a25ba4c0c465276e19c241acbe107020e7c09683d713011d0e3a181b121ca20d24adcb550b560e048d0895aa1cb12942df90078bd24c6a41ad1e70b1e35742f283d7170e14cc911855508ca04b4a028669106a500a600c23d25f20da45a68d5d23ce163c1eb86eb0a1e188c11d8976847b176411e4a8987ae1ce2459c6b926b508f697c85e30bca401c2f290e506d2178c3a181b1047a2ed45d385332826300211ed0e717f61c2c459823d275a2a2211ed0ff117a0e0486c935b24223a1c8e4828d0d921b1c2f9823ca2db1c1c39c50e78df645ec2f684a524222d52872c3690bc61d0c0d88bd9181645ec5d74c0b98164c5c5af4c3b87ee43941f94c3786aa1b921b4c36925f2479c2c78d5d0bca178c2ec8743036230ec61b8381073e0e74145867108ca439c096922307ae2662873ca7b1812503425284d1861a134261bcbe3186e2fb261dcc13187230de86c9223051645b25fdc9c921b10da61b4874296af0d4c1a787868e874feca0483d58cd60dfc9ce4369a5f2178c0e281bd0e8617945fd941b03622d5ca0a83810e360f541b48c3b0d721d241fd844304a630da1b4c36903de439c3a443d587aa30de1cf812d13310da636186eb0dda30dc1b4864510564ca2a0ac723259e26fca0e4bfb98260e0496791a113451d0e0e281b125f2178c2f28bbb28361d0c5abcbfb282630fa3a1c74311ea2d941c0840726b6436490891c91d0e45ac21686c704124e3a3a1c53320ea38a42de8b570e865052a0ec5331c5215540968982a83730245f18c19094a490460890078c8a4ca48e9922f0932401aa0ac69f25054be62ec81269cff142425d4e0985c61a92233c4671d412da62f4861c939741d40d889cb08ca488a5aece7f27ad22ce87f8b688c8717a43aa45b9a1b201041c092830c8616e2320c97f0bdf08ec21a45b99c5a1c04714820f0c82041ca0e4127824e2b0409385e325c214fa233c5e9036b1c9c9e941338b7638242e041278bca0f6c0eb85b916ba22cc8ba8bb303ae14cc5ca812725f20e0471691bf0bd247945e841278a660f6c2aa9223024e04cc23388c9118a29b45eb8e2d1c5217bc0da87a50ebe0a3486c48b391662efa97ac5e923c922ce29f934b17162ea453188af116612941c087170a6641d41cf839d1c5a1c040838133051a083c320941c96bb178c5cd8ba5170e2e6429f8a5f17420e041ce828b16ba45b6232867096bb129426684d10c2a0c3497a85ba8b73178ca0d8b5d22ea2ecca0a85b917be45b45eb45b99806301c37d871b0bda0e042dc869f0e8d2d762f1941b16ba2efaa0ec1b50f4e1d8a5aecbc10a7e4d2c5c58ba9094a0e04920839d16ba2ee2a0dcb9b280f501c5d3541997f24fe461e8e2918a9505e9fd8e8314fa007c01684810cd950568bd9075180e129463a54138a6638a2a08c01f005a1202a07c04d05b550365f18c0918261294964540b8e661bdc2a95409a7f63a0c3355407970e2e649e78ba0a80b0ab433854038c96192470153ffa7fe25eaa00c59512e14ffe2c98bbea7fb) (ReplayFast.packedGroup 6 0x28ae4d98a2b21dd2b162f28988953b0e3417183f7036210b4217830904764acc7bd85330b7a185c2aa8123075e17941e5898894570f2c4d9499f96d6179460d8b5a8a6f0fec89d8b50846308bc4cf823114be14fc85992e08463237c4cf9051071a08c438b93e51c5e24d2253c32d24f508c61c682310a7e165c9f28990846317641c683fb13161c9c1ed87171c62420439982310a621bfc29b895d15ce0ef41dd842d085e06c4197861724ea129c2df42318c7a1c5c3808389210238c40eb873325ba2574216842f06a608c430b85bd0b76443c2539201077125769f2895c931714fc2cb93e51315267e1178a83133e26fe8598ade933f1c9c9eb838d237226065b0842f04764f944ca43a3a28215441d1490585c60c422dccc55187a2a4c60d8bf8894311a45c943c388d22e2a117c22f0786049c25085b91556303a2dcc5d9045e0f0c09384a1189a30d429985b915de0e048df92bb189516e61e484a1845e0f0c09384a10bc6303a250c22f0786049c2f28bf3151e2db46268907120a075c1ed85d9186a12942508533282606c44c08aef070243641cf830926ca16e2250c53309422bbc1c0839f025a460c4cf44a1885a0fec203906918a206c48c292ec845f0f0c1178a910942155e8598af289430f2411783c31d36268c5b88a4118ae17945fa85d9187212842f18c12894314cc23492230aae05ec8e4422f845e17942ec83c3024e30a439184a1150e29d49508a7b137e488a479ca2b2445128625088f32566306c1488ae291e742cc56344a1948a2b52117c5e50bb20f0c74d85e307922904531822f1736306c5c5422f96ca23d44798bed187e2a744cc8c0926a21c6c3a584a1239210b4073822f069e4932553d0b315c52a762038c3e948b42cc53d43c3a42e0f0a39bc53314190f5614890f287931c8c1e4873887870f0c09385d90bca0f5439b8bab262e2f2a39bcb7916fa2d649e78b6687ab17942ec8bf707aa291454e8737279e1c8c5538ac518151cde2f687230e6e163c2d5861f047625aa54ec3c317ee2ba454e8b0895d30f0c53783d5078617945cb84a526a230a45d34a45878617941ea8ae916aa4f3c52285e316bd2d566148a4516a92ba66148a4516c529ce1fd933487ab176453085d917ee2ba42ec83c30bca2fdc53983d518531c8c562c5a30e6d0f565cc92b305220f52539ca7321662b1260dc4a526a1300e0a683ae980308ec8e44bf78e461d0a311c5130c452f9e2c992a28e9b17b487e874c96d3163c39e4b058b2604b49724ae9a1662ba23a6c5ed0e9a45ec35283fb18352bae8598ae095cf459453e43c38bca0f0a555c3d3050529fe89d8a7187f63a42499c63d0d490f0e46f83c28a230a441ce43c3878624cc0938b9d1692479c2c785af0a2225ca1e1ca4107862aaa49fc5e314fd0f0e52089330786178c37bc5d91731144611d83f58c3e17a47dc92ec87872b342da93ef0e56075c1ed908114e2129449f90e520ee3b241bf839503620b8c19c83f526360fec20d85e91c5a1bdc29b8ae715d605ac88783c30a22166c40387a3262a0e7a288c61d0c3e03a428882311dc10f0e02f83c295d73b2498d85e920ee0ce484081691456187430f80e90a2208ec76d896d0b463592573d3e315652b362f18b42926729048c18932954f2a9c555ca6921662af2553c53314e211a42528e2d244618542664a7194ba42cc5584a45969a29145a04933824e17644998bab157246244b9493392662ad44b78985825a4652499c533126611a453889850aa529c623484a526a2488c2c98930926724cc8c5812d15612916252935114a926162c98976927f129483b90b121c924ce4c2893f216624ca520c3cd1ab9272e23491e093030e3474183cd1cc521ae091933c8543161c2c4850b0c2108f60278156824f17642f2812713024be411e84131d2108f6093898125f2479c2c7823d0bc60a845798ae3158e272c56a42a1930208f455e898125f2049c150823d0bc621ac559494381a2149a435d1e70b1e21ac55585ab1286427c11d89ba90d7479c520858f10d6488c2328669280a500a520d1e70b1e272e25289ca93030e34a0481f327d5237e20990508543178c093823d05424be455b921711be2b34582895f8a26479c98d858f16d1237e559871f11be2b145228aeb1556144c37386b726362b9c48dc645224d237e55f8641154e29041aa8d5d07ae10d411d893e8c8314cc8038e2c85430e34758864105420e342f188df182623fe38b940691bf19042f18b9b0c820a8446f82ab1cc60f2c4cc88e58b2a14fa46fc64105420e3429988df0556398c1d983cb02463cac4c148df8542190446f838d0556398c1d983cb024623fc4728f2d127123fe796895e91cb0d544c048df871a2fdca0981b11d060ecc09181411e5a2692320c38d1d620a841c688350bc6049c32088df11fe2394a018be70e4a1a24343870f057a300a46fc5e322ea30a2320c2a10bc6190447f8b988c83300415085e31236237c5388b5506aa0aac73183cb0c81237e1c688350bc612941558e630796310c46f8e311269310e718895c91bf178c1aa882308ca10d433688df28053006150838d106a178c093891b11d2500c9bf85450a8638cc1d981411c62264a48dc2a111ff0e34155919d07650a8609385e3054223fc5ae94150362506247fc2a1071a178c6008c591526)) (q (ReplayFast.packedGroup 6 0x8c62348b88845f10643a94127845e049c1188bb686d318fc35242318bc608c42ab822f024e0da4854859117390da68ba8c20845f0e2c117838d06d24f1457943698bc6119c1b4838b0bb242cc4398a7a88cf0da431e838b045e0e341bf8ad50e2e176478e8ae28717178c1c5822f071a0da4233859127122b6a233c53f06d10e2e2f1838b0bb214442ab82310bea165c2c890b3150a24d453c82530bda4f9c2fb438b8bc614442ab822f071a08c41c585970b22290c570894108ce094c235438b846214442ab822f071a1bec12990a907420e2a37dc557045e0e3411890a9129d1b26873936e8be33a3422345118bc617642ab82310d9214442f886fb0bda42a42c8939114ad1bee46b8a848be317c454645118d9208bc1bf85108d9308bc2ec838d0462155c364853f0b222b849c98aa88d9345d4569469f84a60e822dcc4990d0d08be2f1822e87331ca438783898c9e4a72117c389045e0e649e243a385220e8a1ccc22f071208c41b485d90b721a7c389863d0d920e6429987011d4a26da1ccc399154e2a1a364c22f148a0e2234fcc1913a22a522dcc23106d20e2411793a08713178c1c441c5838a0fca1c4c22f156e4f942ab822f071250045cd4389871242a42ab43898bc617d42ab822f0462306457c859527ca26a2117c5570b7208bc34f85910df60e242f686c9127d1bee2ab869f0b22165c11785b907121c4c2f686c90df61cdc2f18253245217da39bc5e312691bee2f685e32586295a364c71305221d2c1fd83f3073a06c4755469f8aae42a41c445f787422a02235c3a115b9119e35c846a845f178c2fa8467045e4b822fac53f0aad16e62ab83890b7217642f185f1a16642d453c45b98aae119c2ec91750bc62b4a1c4c5e30711155e2f1836888cf178c1b48389216a119a29bc29b055200ba233c36908ce495c29b8e31132114de23383690a6e39dc145918e8a6f1a4c34b8e77078a3a0c14d82a9075e07ac85388e9184a23f470144678bb20da41c490a90b2e25742038713276a262a1c4c36904620e221c5d2bf16190e268ba8a8515d638c49f2899686d3049c1178389183e318c627823118d21764620853306d22bfc37d874d0d3e28321c4c22f0b720e24117846704620e2c54f8a4b153618f42ec873715150e2e233838904620e2c1bf822f0a6e14441178b070c7a1c6c2ec8f1d15d914de1bf8511161d0e861e890a68717119c1c4822f046217641c583a10a6e31121d0c63d045e0e2c2ab829107021c6c75e83a08aaf08bc576853792b617b447f83f2871742cc5874389871a08bc29b83890aae420c74181b10bca50621c4c22f0a6e315431e8a93046231741c6846716ea176461e93f921fe243438d840724224d6c38085f5085a10bc2fb86c907120e2c1a9920107723b640b681750aa914de23385370aae08c411785f1122631141b4c5ed06d23a7a489c22f0462119c29b85570be20e34489908312b63a0a489c22f08ce14dc2ab908305164acc7bd48fd8a86193c9d245f198920e344df83c5075d155e1c685568a6f08c411785d90a6e2a7c545931714b114de117823108ce0e342f88c751702101c29b45f18bb2075c4cc906925a206c41718bdf0e36291c20390770e96244c8bd80810be617c414588fd26b60c54188914125661b244e04a47a2f62daa4e0c0dd007e3bfa4dfc1230282462c4da49998bb20e341fd89131d0606c45ef917b1765244e1c683b302460504489871b133210bc3a5823b0bda26724ccc96723162daa489c9b51d3a2e12233c22f150626fc1178c17046230cc2338c0d1856244c0d885e517d2129485649818e364ed2489c5ed20d223fe1fd8e9e88cf0e342338557838a3a0c73b4467845e08c46198c1708ce270456f446796c2119c98b8c0c88cf0e340e2906907f62602118c23108ce049c5db446788ce049c11891751739119e118822f024e307c2ab8b5d036207142338c408aaf049c117855715fe2a5c63185d9188214cc47f8381237e46f462f48ff96f6244c1fd913b070231948df8a7718bd155e46f8127045e318c6278b7b0bb231042ab90690362504c2f28bfc8aaf0e341fd842f04764f944d5423191be2b1c56285d9046223fc2ab8a91148e21ce543863d0a661c5c9414557846223fc5638ac510e6155c4e892dd237a2bc2439c8ff0462155c1188ac5158e23fc4cc83fb227629d44e892dd10e52746148923913a23892439c87314ee2bc253ad0b315e926668598aac91ff2b1411888ff0bb22a1c1c68ac70bca29d4951859527ca24e247fcac7158a08c447f49839e6a145247fc38d0bb223fc1c685e50a7e16544cc8c1b27ca260a4ccd3e513312b1e1188b9a958b08c411785b9982e176411785e50b71235e2c88e252446197439a446b8d2e235a118c23122ea08bc536822f046211ac54ed0b3158129de8f286ed20221baa235c8df22ea11aa515c7330dea1982235d051071a1764117846b15362a2c2f28a7708d22f9c49d814107660a2c8a0499f8c1a1d42235c22f07f60e3429b846b16a247848c7846905160ecc0a0842f04762b1246bd18f0dca0c244994537970210bc11d93e5136111ae1fd85d9071a1c9c31e8537133e10b42178a9d069a0d3c11d86a9126613e451585e50dde1d4428785e908d60a2c32e830f0766134c0a0898888d74acc8a083151ef6235c2358f011d41) (q (ReplayFast.packedGroup 6 0x487e90f86d0a47f017402f83bea34301e416b4fef877e468402e8feea4730f44504523389da145a8b6c3cd055645b41d643b187960ec2914c2bf01a9484e540802f02720eba902c2ab245d473632784990d1928ae34b8a2a87630aac14e8e410cd60ec422b8057027200ba8d0c3bb077e08440b0519d8e4e1d4430491658a1212e249cc70d0e0e161a49ad1651272164449a518595062a4c2c9893aa2cb165c2ca8a7a9f5f3ebc87451418b1e4afa7d7c3fb1f5d44de3268688a25b4ccc3565127809a3e1a887d2bb07a64caa760c0eb09e23b02222c3710889441e02c8b2ca1fb479c2c783f4a1cb085c07e8eee9eab016c7aa50bf81d60d6c28b88010fad2bae01a810703b203840db8aeb00dd42c6109926ca14f13ec805509f89de402a84dc0f900c608a47be5083868e0352830c4f5089e1232810c107040606da7fbc30105fa0a1c3564d4d8c2e08247ce4a13822e4b5a3c7c0350f1d23b6225855108d9225e079850109b2027c01084b89113284c378464387f6190a43bc28b05b9069e3269090819b1c8c0d3858f019a22c4463859110ee488444b4877834e163c39391310bd221b690888ca834f4e8c0d3484f87fa3c7a41fc4fd04e23a9241bc43b05bd033606681a78e46231a066c1a70e4e033406485d50c2244c40e2c58f0a7d069e39187111162069c43b90c510d9069e7fb88b1034e0714388806500c6213c41f81ad106d213e388806500c6008c00d883704a6056441f81aa906f431441b483f8e2243141e88836838b22c40d387111c5d069e066872701923fdc89886110e461c1c45880c100ca018c4769021034e20fc096859315f222246a68fcb038a09920d3c7230702019403181a704a6467c427502180ca018c011801b02b2055c129901387a206b27fbc7231fee231a444cf2911113fde388909a9f730e1c1fe83ba9f5f0d342204f7ba1220bdc9d84f2b89de4812780c333220d3bfe0b6926e9def03749294ee181b641821aec7d106b93b6e02f92129d7b05c47d74eab80ba48ca48dc72112353a9633f8ef723f938963df877100de001c15d4e0382e648147328829002a001489b4ddf80fa3b6a6eec04b1d4536ee1b782a305c1359602b8e8502a5355e153922e9a9f1c7c6a2c5b10e7534e602b84809a570e441d74cf184c21052218c3550861326e29984178256155220ac417082a035264ac601191f4d2c5d04c879a9a326c0b78d5e8337014c02b81fe804f009c72082ab152219ac1e587090e161c0c32485df106a0ecc0cd813d239a21ca013c5e5004d315e7888b0e98ab1c143838120804f009c153836f0ce219ac194870b0e06014c2f19040989303b40504c478c9211dc3344c458ce219ac324848096ab11f4a0240278bc6009c3764aeb8f461db2013c0270ce20ddc1458c5516aa474c2ef8c450bb2312462b871715d5009e2ef80269317436456042ad8a02149a013c6ed18aa43242ec8e8508aa0ab4240802d0c924cec1cb866b217241041458711188a311c7428481005a0e5c013929f1315315e623898ba1522baa156c3790f720d9c00f82ad009a48bc1608c3f05ba315486483d90cd61c0c22a86eb13163fb40d0858298ab178c2ef8b55024d313607c82de989705940d64c498a7e2f7a623c73317bd311686c92e0948f11f45234c43818a4c4a620c05702ad30fe53a86ea95a72b4c5c24c39843607fa612c02f03824f82554c54308c50ace1598aa8983f229c2c888b097c7165c5f14c1396f21bc2606cd39192637746414c0b861210b257ac72926392bb610d8a9b04d52bae5a88b2715d62bb42008af49813377c6788dba97fb4d8c17e4bf78c224a4c5fac22907e52fb61a0830096f30d043574b6d86820bf24a1c0c312852d9e02c866896cb00fc7fb4b63871a0eba5afc21f022e05a25aac64721ba42e259dc22103a92cde1738f26965b114c0174b0f963a164458c498b8bca176433586710dd61bb43248e8501fe149c24080d100ae262a57ccaf91a8a321c0b98d2a961318646a74b0782c2003440d4affa67612e257ccaf7191e05e46ab4af782da05bc64a4af594da17b4593874b0df21c648b48c6a95e7146c3784af18d420baa576caf71e222cc222fc45f09712bae5768f1116592ba628f90e095c7142c24e4a95952a2a7a56dc71b217d2b4e1fe8b3e958f15140904ac582c6069a556c03722592aa67198a81155129162038a44955304f41d74aa788a22a0254dc0c50186108a54acc7505ce2cfa548c66b0e160eb2546c66b0e16192432583b3150f04f40174a8594c6164452f4a81871e0e440174a4788ee291a53cc0d1093929d6282852694af295c4b685971735295e2ca859112e1292e02f923e948f05345064a4588162c52521d3ff174928368e783b3071e00ba4e8cb3b0d862cda4e0cbdf20422e9a4dfc141076926de5a88b430b222d1a4abc3fd12ad1e160308784933310041f04997822604543874991818e0344135424784a2091a4c5c1d503fd257632392f692b717942ec84b8929f04642c4494185ee24fe32386ae9227103c80948ff87a646ba47eca5f0b2a24c2474c7290d11235e22888738b1240bc2c1474d8bbe049a39bc0c501861092291c51d0a451bee16f8fc705b117de1e290a68beb0d1421245578a6e0eb2288c469172911ae30191e488cf104c81b441984aa3f2a1c5c7f30ff1) (ReplayFast.packedGroup 6 0xd2484d8c7900e21dcc3ea8f170849205e36e8679065e0aec3e188171d4e1a6a881c6dd0cf20cbc744807f00fa003c6578ca71ce60aec1f68349060e1f0c18088190d3a1b42744c32f00be3b1c3c48ebf04de09d44098307195e1b448818e890d3a0fa453e52918cf23b4ca2f4247840202ec123850f28de44bc654820304124a42a37c50700d21b7433c832f223a32bc13a83351ce61f0c772830910321dac65586d10d3a4e6426a8cb720be480e63c8f5385a632ca123c6dd0cf202ec100832f197a1a6465c80690a0e1164901946f196a091c88e8caf066a1f0c40088191ea61b44261869d097551be10a820d252333042e68ca6a407116428386dd0b161304261869d0a2e3ff4840c8130ffd091e65e86991972141c03486dd065e091c653820b041e416e65290538afa3302123c679017617346608213041232946548117048e453c65783350f86200440c85190be61b52123c0c5048e4a42769c003001e3b4a821c08109da1e02816c3b71949402680482ba9f37064465946999f363c0433b83330dbe03ac2778061208612543f68ef91016204c3fd86990d36414c36a8519210240b477d50438dbe0ccc075867709de018400884930fda3be440588130ff63bec34d86d50a3240b620485f31d4d3e6e33b84ef0fa2385e77c8492955b32c419980eb259632b40dcc1b908330b1465941b9998619dc5568caa832308040c88ca91f36062401581030232045c20c8ca71962083c1068cc1196a39f421c8fcb19720314063912f0e6e331420e86df0e82180c30483db04ce075c2f284b9197641843f387ed1df21e8c40987fb03721b4c25292d8832308041018209040e329c6608cb516be05ac0c6857d18f232e40c88ef90ede480a0c8c57d032232bc5af87c91c2e32b41a582c505920f446558cb1083a09cc18483db05d1385e2be8191195e32e45af818d18f205ac6628e1722b6002482d441996be329c101820d195232d407d902d0832410aa18d1fd1971208619f84f3093a15f42b98673198232fc3a282150daa454c4018820a2fb06346594f738db61b7465e8cb1068a20aa78fc67f089613f424a429384e60c241498f1f05d1295e7b9858c9487295c5214d55936245f44aa4b7d86de50c259acb7d07fa2cd2589c40708162c4a529c5710ad21c3a526ca4d080e0ff452949698aea15ec140495792ae25a2649cda7192605dc6aa5185803e0b02569ca4515a5349e0bb817d02fe349a789c0e11e2524d649a9184a8db1604387523382ca06aa6a9d2331aa6132465e52338996131465d4fad81ca3eb49194c5f889644225ffcbff18bd51ae277861b0a3151a60fb9464a8cf0164243517981b245e2a32c04f02b1518e26292330d421fe43f984aaa8c3015c0ac5233898a48caa2fc33d0f01517607285191ea201baa2dcf350a2d447e19c911e8393072483454598e4244daa2bced91d56515600a848c94230fdc11083f0849b093431b49cf8c663d7a493c927142204b44e745c5844617140e8545381e6139453a5451823a0732a27c55112d951365bc86eca62f488c5da50dda1ba11fa90ec4db0b864c5a6f5d1e71bd64c6c37585e90c524872a25c2391d51512629d93a4a88f4e74917544587fa45a2a21c129246934ce1b786ec99cf339c69954419956197465b543f83b609027b7ce7b1ede4642a1ec72523ed50ee391873c872f00b40158396a8730a8c4df5437a86e0bcc9fa5437805e072c9f0543585ee4a1ca19c32701e2027aa18c2a306453f0e3048fc2870b0e14092839ea85f0c6c3b3542d81ea3f1aa15c7e51009487e90f84929ee301cc7b890608a73165449e40198a720062a14c7e50fb5509e2778e4720c1509627187e8a433037c83084c72431508e16082d6a8430844936541f81ca3d12a0cc25f074150560988a00a8272edc97d8b9ca81b16544bc869712e5285e5ce86971745275650b812d13a950261458f10a80f4ba41f948ed808623b205fc0eb017d4e4638d840b0e9137ae37593910dd935866e98d61076e37aa504c3c514114f7610e821727b9500e1e9907ea803044496b53ff87fa388421693a785c64e9a9fcc63d25054f661fe842ca7af265c01753d5882611029e8d16705fd4f3e02780a4a78b0a4478853b181ea099248dc91b26354e8e393860f0ea92fd61118bf4a7431c9434442438c32090a9c9c05b01c60cb43c34f4d9e9a01b29c8d31b20223a429c4c105040a4f529b7c5d30bbe073a624c04718914d96205838707c14d8e35c86a4a6a319343574de79bce19ec6e2533d8cf6289a965c4fd25954cee1738b17094a2c6a99ac0d900e13a9610380e90f1534fe34b91e09a6732e469f81db1a65385e13a84fd1d491f4e3d787d29abf385c0bf81731abd4cce0198088a657459c17e531d8a1217348f953178a1247ca98ac45709054c4e8b38e889e9b3d341ac52f986623b72972c7710fba1662968c44f09ea1252961c0c301a214a2959c50127a14a8603f807d199d02fe19980be8f8f09cc18487c6a53f0edc656529d805a00ac1cb8faaa4f705b4659526f89c6416250fc7e30efd279e50f89270476279a929c0f5043209aa7f9ca0313ee17b44fa4daf81d23fca6d6cdad1b5d2dde33c91ff0f86205c34c4a27a0e2125400889a9802e3b1a497c92f16ee25a411a89ee925f24bc5138233135124be11d8239125d))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc1648cad00be08049618cb50442329c03e94411f76385c77d4fbb859232b41978cb11c7632f47c28ca909de03a47018fbaa8830b24a438caca5870b2494f4f85859252846564ed59f0a14b271dce3b19623b547ddd47d18f138ee06880c31c7614b42ee92c29c773b5463c8f891952039c1648cad065e330c02f820101861b647a98cab04e23eec71c8f87288219c401088b912e652e43e887cd0f7a206c15d94b50ce638ec65c54b99952039c1648cad065e3bd41af8cb5046608840ff89f89f770b246568ed518f23d4c6558271069a0b647c48ca901ce0cbc02f820101a2030c0b5818d194a3eec3e88ef5196a08841148ca7198201f477d810b296a13dc15d8cb9296f32ec33984889f770b24656879b076e32d41108fbaa93f39944144ed599860b246568ed501c232a410c821b1f9945563b880729dab52e41648cad0402455465c867b144e0cec65a94bf296e3b547a45155859232b48aa949f297e32d41db8573194952fe10d8225195205cc6525155a97e32ec04094b9059232b480c8cc11e921dac3b7879722aa52dc65a4fbb994e44547dd54c1867a4a42a5fc45905920344a5ec4891cda44dc8ac54bba2ce0c12a5cd4b9198940661649019195952e61648cad09fe52aaa5ac2c9195a13eca55ccc12033089c1148fcd992a32927a3c30509820f6c80c42c99f9a0b246548f8918f23d1c66242c9a9563f341008173293e03846528cb3044a087c11382c5059232d46538cc1195632c4198807d006e15cc65c84fb1ea93f36a568fcd2963039c07194a799523e2463c4fcd99660b3463c8cc31f9a1dcc3ea94b9196a529c6528219195210aca4c8cc4a94f32cc16694b9198652c466094b50f2e529c6548217222a49aaa5cd4b50f2e52de10082250442329488a8160a96b1dac7e694aaa9330ccca4c4fcd9f9a52b2a59c79f0fde124aa58c229043a529c654538f843232a4659817f18f2087c653807d044e330410084ff19860b3416a82d3195a32c46558679271d528e40187eaa93f32fc89a817f043232a27a3d49f1e8e330aa4fc4ff295e330411391349e8f3d1c656949f194a05cc65494a184363252a4fc33d0402086465480e125213d1e02d806b04023d1ca4f94a1194a32d410f8219194e32a403e80e1103632cc3e694a2a95f13f427f8cb9295315ac6604f479e8e086c65494a902e652ae5bb8c789e8f2ddc63c8f4700fa329c10b8ca902e652aa7a3cc79196a0cfc1008f4702e632cc65482c9058a08746588cab1982038c01b84ff1ea93d1e63c8cb5067e52ac6548217043a329c66084ff295e00dc65582c31e8e038c65854af843a330427f833f00ba080477380e3295b529465854aba94e330aa54cb770452330427f8221194e31e4070949f1bbd529e6628c7901c232d4a528cb10dba3bd43e884190ede01b465554a5859232caa51c2c9196210aca4cc6dd06bd3d1e03e820129323d1aa50c21b044a08846548ca5194e03840b98ddea93f034406180c918f202b419c833f066632bc65a8cb123b608941108ca9194a44540b982c31f6232aa003c06901aa44741a58345195e32b4658807f04ea208407180072401527619e84eb0a16140c28386d5198232f465d80e5208617cc28c549b81ca3d52a4cc0371d1d525e07d8f8aa92b13b422684aaa8f30b2ca3c8cb09f1306745bbc2cd196506765bb819d009a3e225bbccc3195a3314a4a8f5316ed525666186dd28fd2dde655944116ed480e24e8451196d208633c8cc48b87331436f84f301d619cc19580d31042329402e8211076e32b41a38683195e458c40986d10daa1a843a28cbb1982170c88d4e718dbe03ac195834b069232b4657920319560cd4738947690431264410539980fe09d49004f5b86860d146568c95876e32d2363c6df1eb5180666284fd09fe13e465c8cc1197615ac65f93510ad64e6473c85e10c0218247d089c10d8e32545eb496989de13c465c89691981524e0b581731f6f05a46524f4d865a0c247a68fb705d14d3e071876b0fee3d240bf8ca9225e13c430a947a9c8713c4721527382fe3d223dfc0690f7d409e8138cb29d1f32cc1628caa8f7f0fb42e5850b045244743df8cbb0b9a4d3c2bd81d50d563a3a3dfc50b045244743df856b197d47fe34e83048f7f035c02e84ed01021e1c3d781750c36091421491048ed30cf407c92731972140c08591ff052719e4661410b80c61eec3df8f070ed239940b083b7000a042c88a8cb3196a0b4c110911d195603546578345052632c28ffd1ff29233d4c655548f802a005c0b0879d057549ce07c833d0cfe13f43f6915f1e3e125465d8cb70892140426a804d24e51fb63f587ed1cca3b2c0b0948d80260aea583c7fb0fee1e6c5834f7980c63de2a45c07f066e3bea0c4c189196552262b78cbea90f19ec6615485806e5202a41c43d196552060728070833b0674659547f996251f616a8cb2a8f703ac3708518a8f31a64661547786120d6aa3ac4fd092551ce33b86a122c151c60c78e38a47701fc91d546f995e441465352039e2e480aa2fc67f09fa3be43de92b3892a426e00b91fc8347068c6594f1781d60cf4965482589aa4aca40bc3091049091e2e68e78800f02ac33c83350f862064003869d0d4232ec1238e78800f0fec36e8679065e3ff436784f309fe1d0465e8cc10452205c0038275195e) (ReplayFast.packedGroup 6 0x45c653807d10063a2208dccc522b6045c6538203100612bc65d8cc50046067424180d501ae3eec656805f00fa3e14081802b00521e1c3c487a71026046c91d86d7195e1a747a34803998a3eec1498cac8237045c65382031f7632b4662874105263eec656805f022e329c03e8f850046067424180d501ae1e1c3d38769197212bc65d8ef3196a046c08c8103005648ec657842707b606ec2da84c10d5651b23b4ccc50046067424180d501ae3eec6568117194e01f47c2867f09fa1da4654820320e226a2257ccc50046067424180d501ae3eec6568117194e3e1427c84af197219fc3b48ca90406289a3b4c0d70bff3e249658c78895f17fc3a08cc509f2008c0ce848301aa035c7dd8cad00be045c653807d02323e1473e8cc1041e12ba2ffccc509f2008c0ce848301aa035c7798cb51f7632b402f8117194e01f408c8f85020617fc65c8e7d084e33041ed820f1dc646422ffccc51f7632b433f8023033a120c06a80d71f7632b408b8ca71f0a13d4513820319523e243ae8c78895f16dc3c388030bfd120e7dd8cad0ed2120c657827509d6045c653807d1f0a12bc65c850b1982331410782931d8d12be7dd8cad0ed2120c65784af19891f0677c9060895f09d42758117194e3e148fe867f0f8648ec3f7820f095e3304227850919751da67dd8cad022e329c08d845b197a331428185050a0232e466085d1197619fc2db87691759120e2758f851f3613ac7dd8cad00be045c653807d1f0a1e2477d8ecb1df233142418507197219fc84d84af89d61252241c117194e01f47c284eb1f7632b402f87870f4e331477d8ef9020600a465d8483060a0f6c8c884ae890732ec66284eb00fa3e1402f878b0f823bec77c869d2172120c2db84af9982142c8ae8cb8890713ac015801d095e12b422684c3090632da779c117194e3eec6568023033a331489e80d708b6035465e85030a0a140465c8cc1197616dc8af94a31de544f66628117194e08347dd8cad00be01f47c2913d22b61e1c77d88031df245f465c867f135326a424a517d822e329c106802b0afa15cc6608cbf0e8a454c81f8cbca27b1ca43398cc5022e329c10683fb1f7632b408d81191f0a00a4387864d227a32bc91d915b8232045c27f84fd198239f465c513d87e60c127ddc11b023200a41608fbb1972445634186850e1d3eee01482c1198a19cc08b8ca71f0a44547dd84fd020600a422d8cbd0a02141465d8cc11986113c2db849528e61f9c65787a30fe6464425783db23fd3eee5bb8fbb18f144566628023033a035488a8c7928f203e465e51158046067406a80d700520b0408b8ca71f0a3eee66284fd0ce601f47cd87609f0b33147dd8f84a033008c07c8f809f770ccca564f859f9a32b27bcc7510e061ab2781c3331989064605c81909d5708247214e3b8cf20cf415d87c310022064a4e4e1789e613f465e882b1971354e1618caa95e31454261858b0b6a17e23dfccad04e232e48fe87c30fde456a3c0c0e102fe01ba3b4c48b0d150ae619c8af083473aac246410b99860ae422c8cbb08a232dc224810b197a13a46a984ed12d6068c65e845b1f1232a465f861b0a2a1fec3ef804519560b4465886e10de62e4a085c2b9004203e47c3810b22fa3292085c2b9033a15ac031850b01f2035419580211f0e3e240ae81a9198a3e246548205059a0b4c6568cab02163c0a15cc50b1f1232a4031819d15c615ac2be8cbf194a0ae46568cc519861e043b48cbd01f248a23b4c4f30ed11e060ce832b06661efa3b4c20500ba116c30d86db160e146215cc769057232f42858f89195206743c0832b065e1efe7bc8cb08f032b8c339857d194a08141db8cb508b648ec6ef8caf0f7e329a3b4c2b9197a0b262798cc4857315f46628f89195232941028768833b0b246568e3b197a067427894aa833b38ec65e845b059232b410082b9033a32a43c08c791f76385c65a8225044208a46529115198218647c29019197e3b640b0833d0f3e203440a859d1d6a454a80cc78118f2068c3c08c791c7632f422d82b91f760b24656820101863f1c65582711d8e3f3619e8cc49f0b3eec71d8cbd08b60b246568201018605ac93d8fc705aa32ac9138cb09c2f38ec65e845b0f0231e47dd819d1952385c65c82c9195a017c100833b0f0e1ebc9618ca5044e330430c8fcd048a15cc7c24fcd885651fa7c2cf85197d3eee1648fbb19591e061648cad0f023eee03e8ca7043e08847e64781833a32a471d8cbd08b60ae41648cad040240643c08cc106760cbc30c8cb5297e3d243b887af085a09120cece3b197a116c15c82c9195a08040ce8217043631e46538cb500fa0cec3c0445b81ca03a4a5342b98ce60ae463c8e17197238ec65e82c9195a0344061849d09120084228845b197613a47c3913d02ca32941db8cb5044208a465385d1198216dc5c442b98ce6385c65c820101a20ae424e848908a232ec65b80811f750ae616482b919593eee01c8f549c2f0b246568e17194a089465a833b1c7632f410c8ca901d23eec63c84ef290e1d727ddc2c9195a017c71d8cbd1c2e329410c8ca901d213bc10f8ca700fa08041128cb506763bec77c80c31f76063c7c3804d201632da7ddce3b197a385c65282191952089c66086190c6e3eec0b289709f7732fc70b8ca51f0b4e3c6624e179c7632f47c28ca901d2)) (q (ReplayFast.packedGroup 6 0x2ac05682cd19823dfc0338cad0cf6523c3f68494859b120c65294b11962116c65e819d00d60d0c4158cb9015e12bc166849300ce19ec65644af8fd61fbc732877524d60014039448381c232a4a588cb108b632f40ce816b226a520c787434398f20384654834303130624204c10b033a05a21a1cca529623d6c65842cd833a035c22d8cbd296232c4662882b01aa32e42809109089e32ea0e1c05b1c3e4a246578cab00fe0cdc01b8ee6837306740339083195e1dcc3ea876b0fe2016c06a8f67069632c46628cb529621b7427c906f2932102488f411b8412455a085c10b19721a1466281c3095e33040858cb9037232b433f8b39023632947c28a27040a17fc65441c3837232b40858cb9023632940e18cc50cfe0edc65a8345069232c46578e71066a32f43e187ef22be3c7c65d8e37196d070e6628483194e12bc66085cd197616d40dc8cad021632e408d8ca50cfe0edc8b08cb50d420d2465741b983720d1c657807f1f0a0d0c65894b10236329402e834b196a084477d879b0206070c6548ed9105249ec1668c7883873e2463c81b9068632c4a58811b194a0d2c65a8211068e32bc03f8cc5018a12bc6608483194e042c65c8f8502063b640b591351f1e2ab40e18cbd20a238f20dcccc518aa39ec63c810b037232e273dc10b28f232e264ac6130a2931562578cc11672046c6528023033a32f483285051952035410280f918f205cc0858cb91f0a1e1259cc023033a035c22d80d50a0a32f2563d1e51e4512be5638cad02363294109810b19723e14a528cb1196652c416682c518f232ac01b80710eea12bc7aa87ef0ce63fea563cac719522ce4658810b1972331433f811b194a3e146598c9501c2315264ac213144d2b1e59c8cb1192a046c652819d158e0edc8138cb4992b046c64a8ca4958f2ce46588483194e046c65281c1158e32561a28c94958f2ce465880fb021632e4662867f023632941098483194e3e14011819d158e116c65e83b721ca32d46598cbb086e39ec131816b0fd9315616a8c78967352c4563c11b194a084c0858cb91f0a1d86a438a26890733142418cad02363294105810b19723e1433f84fd0ec20edc59c8cb48ec3042c65c8483195a19fc08d8ca50206008c0ce876101ae116ca5880d5197a32c41db85050a0232d46598cc1197610dc7ea8f6e8ec3042c65c84fd090632b433f811b194a082c03e805d1f0a1e243c58ecb0fde4aca241c02909061d84a588cb10f770d0c16047618f76046c652820b00fa042c65c8f85198a32cc1668cc318f219dc3b047bb821632e4342c4fd1989120e0d8811b0216315451886870e120482085c11b194a01747c284830ce6042c3dd8cad198a330c5638ca700fa082c76387890faa204c3428cb5294a32c436e94991d13101c36a46858236329402e810b09061eec6568ac7194e082c7c2807d1986331415f86850d0619cc015801d004600a40ce8f73263e3a22763c4830f7632b415f8023033a035c22d80d50a0632f2744c4270e821d4436a850b1032035406b878a958f047408f91148f771eec63c84830ce6046c65283b7158e32d465980ab040a082c0af8ca9194e10e48828caf1f9e0cd2563c02b0046007408d8ca5076e32d47c284830ce6042c59c819d19663a246588437083a4f7c4158cbd08b648ec6579105158d3a26a58810b023632941db8e7d19692ce61a28349196232bca58923a8f77046c6528b3913520674241810b023632947c48ca9040a1eec80c8cbd08b632cc16a8cb11cfb330c401d10319891eee3398345057e0d246588cad195e52c49cc410b8f7631e408d8ca51006042c59cccb5076e26a65bb8cac82171eec63c84eb0906008c0ce810b0c034474300410b81f2042c65e84f11981200e3dd8c791f1232a408d8ca502ea1f1c65f47bb82361eec89a87c7a95e33123ddc7bb015e3d223ddc0bb023632940818f8c890700ac241849c8ed339948aa46d78072116c7d685171976130c4a244af9f0a387c657807f1ea9120e08d8ca51f0a040c00e802901a6031c275850b0a0e140c1608cc1197632f465682130102116c1db8cb519663b640b58f871f9631e40b98ca8858f3e24085817519510a4ea528cac8237331408d829319620d041a18caf195a0b1c3dd84830ce60cd2241c2c70f76046c1498cb1068632b41a08caf04ea50c408d829319620d0c6568117194e0d1465a8341195e0f7408c83f91cfa41cc6608cc30e8a19e459c42c7822e329c08d829319620d1465a8341195e0f741a18cad04ea120c0698f85020600ac78387a305da06ec34e86a10b6a130465d4293858e32e41498cad0236034c01582bf09390b1e1498cad058e31e402d8117194e046c1a58cb5068e32bca588483018a01f47c28103033a13f43c48f3b0faa075c2578429085632a48158cb2895f52c4a4c8cc2858f045c653811b052632b41a58cb5068e32bc1ee8cb51f1232a421594b10f8e0b1c6554293a962120c08b8ca700fa12bc66084ff0dae31e414994b1244e524236bc4832982330a257d15b2962120c02f8117194e01f47c28efb0afa517c65c44838236045c6538f850156083c101820d198232a465a8f890696331463c8cad0afa4b2c65c411b822e329c3b48cb90236083c829411b8046067424180d5023632a48978cc5292e32c436f84f301ae3bcc65a8fbb195a) (q (ReplayFast.packedGroup 6 0x5a40b58f48817f001c06b876080e7042c0ce81691962001c06b80c50182063463c810b033a01cc65c85730af216042be8cbf050233041608673093233140178cc309fe0ccc018934f0dba1fc436a81890e821d148978cb51fba06ba039c16b000e035c0c68c791fb205ac658800701ae063463c87e519660b14655806d038619cc3428492800f01cca58827f19720d1c05f80070a1606446604007834232d41a3827f1972063463c819d000e33120d0c0bf04fe0ffc65c40bf868e09fc65c8073037232b4197818d18f252c405f8cb700723d547698081296d02fe13f8cb908a202fc65783c1197a09fc65c806900e606740d0849d223a03542e18cb48343063463c805b00e652c40dc8cad065e09fc65c85071976142c66091570f9a0f0465e8cc50dbe0d7c21480d3033a068465a82750e82109213ac073037232b419794b1031a31e402d834704fe32e42838cbb01021e2c40c8815078232f466286df1d7e0c1c2858cc101a602fc65791530da632fc34e85690ae24f420d0c073037232b419794b1031a31e402d834704fe32e42838cbb01021e2c40a850b1982455c3e683c1197a331436f835f08521d1477a91530bfa32cc6548cbf0c2606844c840bf878232f41a3827f197201cc0dc8cad065e063463c94b100b6067403f82752476458c77d86730f96204c3b7845b196e1144244849d1976331406986a10dbe02fc17686d3085210047eb8cb488b700e4a404409840a32a21ffc211042a416a1e0c1b904fe32e40398cc5078232d41a38cad065e063463c94b1076e32942be8cc1042a4a4466143c184fe32e42818347031a31e40ce8007800e330a1a3c27f197201a403981b9195a063463c94b1033a13ac1a387c7205a44d465a911d195e0b2465e83c1198a38fc65b803900de1dac6618ee50cf20cd21e0c19d04fe32e403484eb037232b41a3902d0c0232d21a3c27f197215f4660834389fe33120afc10b033a05ac0af8fb684ff01cc0dc8cad065e063463c94b1259633120dcc073069a063463c8cc5078232f40dc8aad197106e613f8cc500e60d2c65a8347195e0caca58818d18f2330c1a182bf195612240dc434380fe016c01b830904e601c43b587730f8a1f5488582e906860d641ff86bb10350f0613f8347195e331403994b1031a31e466186dd083232ac78583430d3a1a843e88cbb0ede209482f8cb6837309dc039818d18f209fc1a38caf198a0cac0698067021632ec35081b920be32dc02c802f08a2115c65c86b50cee0afc5e6427f80ce067413f8cbd1dde32ec20483c11971102613f8cbd00ce06747c043c184fe32f4033819d07823df466043c1998613d403994b1031a31e4662867706663d0c0c8c191196509fe0338073069a067466180d5081209fc1e08cb88813330c204849b1971102603983c18d3233121a1c32d28ed06460c88213194901ce0398cb0867b1354294407380e6330a166d4931951062630a9031290102f6138803729020a543db877280e70a4c410818d18f201cc032806700d20b346568cb919660b3c6558271006e01c43b587e51dca0aec05e849280e733140c68c79033a01cc65681891ed603546578343068a0cd465a8ee50ed63d240b58409205901ce19e8cc5031a31e4085819d1ece126c65c845b197a140465d844f22121fbc3ba82c3195600dc1e080730f120b3222dc45b0782354a19ec33d05250f060c68c79006e13ac1e0433d998a063463c819d067a06247b580d5195e0d0c19a8ee50ed61efc65c84fd0eb91efe0c68c7900e200e49014189867a063463c819d01a613ac0c4875d197220ac2858507197a330465d86db208638ec107821504ea329c65a8caf07da0c641388caa8313063463c818905991e260b58168858f0ccc77d418da8fe3d4c6628063031a32f407c819d058e140c06a8cab1352330c36e832b29623e24654867904e20aec73987bd06121f446578ef5069232d2163ccc51ea632ac5bb87be831b26a466186e11f1232a41638ca512d21e2465c818d0fae200479c9052831b3e24654810b1dea32d4659818d1e311e2619784ef0cf651ec3fd8ef90f7a3ffa163c32f2962330c7c48ca9040a0b1c65c84ef26790b1e5138f8919520814197805f19861b84a588ac7058e32fc58387890faa3bd44018cb4960f13c4a5442c7958e3e246548205065e017c66186e12962390c1638cc0958f3e246548205065e017ca588cc3016a2b1c65f8175160e51ea563c081197601f4653807f195e15ac24483b7158e32d2513cf891952081466186190c36330465f8a27016a15ac92c8cb8944f3e2465482051ea63e24654861b197e186466094b1198632ac1388a27167315ac65c4a2789de19ec900481d89de08140ba881d0022515a40ec175103925a67c48ca90c32186ca448cc0903b08140d147ed89de3f1213fccb10dc252c42838cc519760b0413b827f195644ac65741c3858a32ac3b987d50ed61f1408587ed196a25a4652881d0386081c65449698ed61f143f68cb5058a32ac3b987d50422070e06b80c503860b0470f8969195e44bc3e78ca88fdb03141628cab01ae06741608e1f04de3d3465747c381ae01c22ffd4b1021606743b78f4902d605a489a44afa8f6330a24ac6470cdd120e8a78ca6831303840c48ca8859b120c65294b11962116c65e819d00d60d0c4158cb9015e) (ReplayFast.packedGroup 6 0x200e01f846d143e022a3f8d18312a51f5e5ce859512e51f5634b8bde894312845d147cf89de380a3e6c20504811f2e0bd8dae8f8f05ec7ef47c382f22baa3c5d2bb0f161a2a3dfc069154d1ede041830b18111e3e00f802902a51e2e1a590148ee703144e3476195722ac42348ab28ebb052c09e83888daf249c36b812b0262251a36bc98f02522b62057c599100a20243f287ad091a02ec05782408da713ec30b848d28561662367c7250ea91aee3f3876d091a02bc03746a187fa102c5a9469b89ee185c2fc469982f636bc7688fde8d0b041c3c7460189ee44a22ffd48109de486a2fec21b04d2031420e45c385ce4fa22dcc11526c115ee1e690ec8a5304440e744f9809e4eca260c111042e073a257c0ef0923013c04f41e783ce0d0a241c92f04ce369a21cca810e1d10de0cc92da88330fb42e54409879626fa1ffcf5d0cd90f0617b8326876f0a949ae435f8296057a1a3c3670dd90d0e336832f8e160eca166c2e307c10b2632785b8858f0b1c095812d13a50b1e50a812915b90abe2808ecc852714248a54281842e4ec213fcc8704fe34a40be8c8c84ff05dc0b88c8284ef1abc2604275a1724c5435642719abe324a0f3c47708fa158c50641c38f2204da0dcc381273a423a0d0c2af029e0eca0cec21717fa2d8c08893b8832313749df418d81ce0b1a085c957080e102c4a840bf844230e2039c4d921c20084981406d81d240ea018d2a922924aac5ed400780da32b4a528031000d01b67e6800680633c0c6584007800e00c403682c9225d01b6018818d021632ec6548685197201cc6528c7900da32b405f876b0f2e3b942448673291a20a2085c4f9198902fe654806d195a01cc652818d18f205cc05f8007020200c43428cb901ae01bc0dc8005196e38fc339949f1c4901b67478073194a063463c8173017e32c400380d7018a0674036876b0ee61f143ea810b195e1f3c0e18cb482171dcc3ea876b0fe202fc658800701ae387c3398cc519861b74a4c835b1dea10a41838cb50e6e1d6c3a0869d0d9d02fe0188007018a067470b8cc4806302fc656819100e6329400380c5031a31e40ce803102d605cc6598ca9058a10e439b841d0216057c98d83d882bf0e341d9410b8062001c0398ca5031a31e40b98ca901f644bc89a8cc5155a2ce2018c073194a00c4204800700620a043b587c500e632941058ca7032202fc656815f034232c406b80c5031a31e4085819d03ce32bc0e18e8e83cf453c12b9104838709cc7a64031832202fc656815f034232c400380d7031a31e402d8ee7006200e401b81c3196d057e085819d00fe020403e8caf1976329c1f685c703a902fe0c88073194a001c06b80c5031a31e4085819d03ce32ac13880bf0ed61dc43e287af1966057c13b8cb11e9a32bc13a8429087232a41028f131dd2075c03e848284eb063463c819d03ce32ac138800701ae03140c880bf0ed63b940af87c504ee32c47a68caf057601cc6528275220a3b6c1058ca682bf01cc65280bf0ed632cc0c8800701ae063463c805b02e6057c654881b087209d205fc1e71956063463c8037017d079e0038073194a063463c81e702e632a407d8cb10322035c0af8e7c83cf06440398ca5000e035c0c68c7900b609fc21482810ed61dc414987af19520814789881b00fa079a149c439196509fe13b8cb1032201cc6528007031a31e413a827f040a32a489782810eea20041498cb91e2e3312149c00700e632941028ca9225e084c660820b194e03040c68c79021615d41498cb70dae1b84661429380b21144017857b04f50a0600380d7031a3d2463c427f84ee32c40398ca5031a292c63c4277832232cc21b81a104eb01fc03e946e834301cc652800701f632a410280d7031a31e402d923c832301cc6528cb5253e52b40398ca5196a4a7c0398ca5196a08440c68c7900b6001c06b81a110361dac0dc8cb7032200c401b81c3995609dc00380c50182063463c810b058219cc0178b2d08a232ec7a18cb8832301cc6528cb50422063463c805b000e035c0d0881b0ed606420dcc18d18f200e40dc41a1996a01cc65281a119560edc20c8cac8373001c06b818d18f2042c0ce845b00de44bc16641a180e6329465a929f000e32d40d08ca9225e063463c807f195e000c0398ca501ae387c33981b902ee330c37080710ee6202c29f869a837319cc0c68c79000e035c036876b0ee61fc43ea8cc519861b747448f008343063463c800d00e6329400380d702e63ec20c8c18d18f202fe3e1800680e7001c0c68c790216067403980fb1952524c05f41898c3217f205fc073052606740858169017e203c003807301f632a407f8cbd018a063463c8189197215cc2be8cbf035e330410491530e820f442128075080e32d20c4c0bf0fca001c03980ff197a13bca438492817f01cc149876b000e01cc07d8ca901fe32f406b818d18f249cc65f85730ade32e466084ef04123e1405f4073800e063463c8cb100e632e42b9857d197e33040c4934f198506260398cb90afa33042b98cbf031a31e465885ff0f5a1fec0c48cbd09e218542574189901e01cc65c857d198215cc65f8cb1031a31e400380d701fa32a40bf82090c2e0914214842b196a1cdc3a083430bf901ce6588073195a0cbc0c4876b0fca3b94a4382bb002e12420c4c18d18f2001c06b810b033a)))) (q (q (ReplayFast.packedGroup 6 0xf644338e1d114e20dc4c2883298170a8c84c48918556423a347c8911816224441b88c7106622ec29f85950d1e229a605cfa11175232e03280631a4e322c0b88c809123224472e88c691231c543998837106622442ca85db114d224641b80c9018201a403388b1241e09ac2cb8d9b1b6619ec6db486d87fa302c7104857825a3cc241bc0cb106e0f5c46348378196224441b80cb10da215c0348065059e19ac29f858f2459215e45b806700c64364145829105b60dbc42b48918796219a436c717118221b485d88b690db032c1e58867276e032c38b87311182019c031869505b622ec6ab9278906f4edc915468d81360ca2343c0ab00dd196e32d8552884b0aac16e426d8e1a0eba065c06500c6109406581ad04e220ca065c0cb118e0324060806500c609b4419826304fe048c346814d0d0d1a3641987172182229a136c0cb118e019403181ab02461a34453826d04aa307c851426d912209b489885e90c0621b2346c12302921a1e8ca8866884b4dc4065c0cb0192357421288911aba01a403388cb080e1a1c39c87211bce22ea343c06700ca3582332c70f07de4caa286c5a504950e8620a875285870f44757424b82920f1c125806300ca06aa125c149219643ac386856500b21efc2f083c70bc60e442ed870723823c7c01784770742092c232828b0e161c1c286844105861a345db80310cc9143638587070e1a1432125c3c721961c34383839100b21efc1d08525220e1194385824b0a1b1a1c4c7850d05a2111c72a85888a1b20dc0d7424b85161104221836506ea08ac125868701aa00c428685e90cca18845c68513178d160e5e2916914c90cd61a4833487430e8412d8c3f0b053c7e1c790ea8a37146c7ac4ecd8d6e3b343714f17a79a4c7a789c727045e414437586ed0ea2106c7bf4f0f882a4142785c4c7104d3c0e2ee905899b33ccc1914c73a77a318c9b98c72834748bc2424011a8ae00440d145c980f6020466c445f8b92142422f4f01a9660582768c6191da11b56774908109e60ccc36f86d486bb13cc1ae4ef580fe01ec0408cf49de71f9c3d98470891f018427e848e9de304ec2b245498aa2010c23845478e1e15242a3802e967b2e0c1fe8b3c9dd313cc36f85189dcf03ec21d837c98634ad4a30866e961b2c348c68c308cab2d3c4ff823917790bd632a82f50d5d3b960bb8fd29dc70bdc1924edb839615240904ed99cb223a2769c07d1f513b4627680e902363ef24efc22107d651424eac0c301a214b2152c2a513aa277a766c4c50d453b2e20983f093df27bc72c4ec780c601249eb4df98a82161a4a5c0311bf124ae163892b0262252a363c4f30d8d31a66388c770d2231a2761c41f27be30ea75ecebd03fd390e0378e430ed53afe01a80e102f201ba75ec5d919710cb603f832d1df52bae07f852c95bb2bac56e4ea39bba3db48304e8f8b26326a744c22303a1267e3938451133e127237cd2bf0b1e1be273ec407165139ee39389270ea939ce4f0812912b1190e11d8e9d0c86187a738c3fb20a1390e3cb8efe9c7b06cc7904e3b854e0dbc33886f3196e0ca263ec17518f9386682c832095bf00ac010815893df2b8c91649d993de1eb23e9c58b08be1622152c9d513b10a6614c82a5005d0d6607383590fa609124f7c79b1f7d27561fe840b13dd26567429460929b25344ea812b02522b7a4a6c995125a04c44a64be387fa3f925b8d37b15812abe2ca8be294432bbc4e68239155d2696355870e866f0cec19b8dc09347033470c492992522dc45108233134525964d28965047224aa59acc5925d628e2589c92113c208ec4fb479d96262cd219ac7070e1a52ea0a3cfe507c23efc3ce8334827704ec0a3802e994b080c65247c384061f0a40ec0e910393896074946a9c2f01fc9c94e03843a40e253bca772379377627a92249b531314a4a4da787ae4f22164c7290591358e0cc8f569abf1894a294d53879650e26a7c64d274134ee06c901e9a5300cc99a4cc5830e494a661c729239933060b890b0997f076481044af83ee12ba260c1eb098132f6393899e997701ec9504cb9843e3b0a65bc0f328490d76073835c996b018c6ee4cb3820a3af25fbc50917ed32c622c91d694ef482c53b407582fe01d257bc17115ed32be2818a26995b49449364cab81de1fa2654c0ef2501329e02a8ea2994b036ca1f4197832e4b6a649c30b26650cf6280833c991b49bc2718eed054e178c23f4c8784424472641c5cd1cbd27a62c585d31fd9037606e8ef10111258e10a8745232524a64948235047627a2494c92912c51be639886f50df2197c1cf846502461592635c59118d531e63498bcc98d714cc91190f70b75315637f83e296d31c8c5b44c3987f634ea604c3d71a9d16c62d8918096ef11e48e94b3986d64e52583c98f1c3e0fc2575caeb18da1b0c6394aeb8d721af46354add98e231dc35b8c7482e736a46b18173193d2b1e3948588862f021c18b4aad8c9a19441824aa785460ed47f4832894970f3439c8707075d289e31a8f5e943f03ec1354a158b12043c43949d385f60a224e3cd971ab205cc64b43dd9b820f746e249a985ae263e1a582c092d30884212495784663aa24a8c3ad0e0e1cea4a3c2c30dd924be31d91a6924f0fec7f248218a261ba2219c43307f61d62166d0510d5e0fec16648198c2e10ba405c4ef0a2d) (ReplayFast.packedGroup 6 0x18ec1c38f9e8b772c945938951257d155e5e486410a7d10961a48ff70f164c4a1efc3df1bd61092033c6b100ce1aba1efc3df170e2e242998b8d162e2e542ab88331722154e31e85528aaf2e545c68b8f0e2a1a4c46043df884a43241ef4553870e1c5c380446ba5ba2e7a1f0d089078a2a9a1efc3df17562e645d9823107c22ebc8f08693175a11ac5d4859128150f867d18ba90b22478c4198bac87bf155c212870507c20f7c5d292dd14ee2e7a1efc3df23ca17a42998e2d23ca17a45eb8c6b08d62eea1efc5330b76154c5eb8bd10c7a12943548ec91c520f7c33a87008aa7154c63c45bb88d2272c8e88bcc87c31c142ab88a7174a4b745cf91e520ba46f49a885e9093e0fec17185bb0dfe0f82453c70508d21094375850f10d6127c266486b80361bac3768f790d5a404438187528e0b155c21287051691190697d86408e0b1bb41a693d88c833e8c5db4557963e2c9c58d8b1908d2254491144258aae10945c48b870a66479c6ae91830b1e25ac1e69187156110962ab84250c822e6411891e71aba163c8c183cd0ab225bc0968ab48c8310942ab88b7174622dc7d1895e884b10942ab8b9d178a19045d545578aae2e545c98b87171a1a5c38b88c08aaf10942ab8b99174212943828b9f0e4a2e8c5ce8ba50d2e2e645d084a50ea23e8c87385251736144c70d4705a3962e8a2abc4250aae1c144358bb117aa2f6c2a9c63d094a14cc234855323c238a483b872d1e9d21ae21285570e0a11a44358bb31a7e2eba435c4250aae1c1423488a718e612944358ec8914f11a48f089a317ad219e43391c290d71b6c2664705978a1c145e4486785c220be73584468e0b2f1c5d584a50a6638a40d881b313f2177c5db859122e6188c83e81230456020c0ff455796462c7c5928b270d2e272a212c4250aae1c145c3882f10d51c162ab8425105e219c45388cb16862e745cf8ba30e3e06c41e990f305161c148dc83e29197109443381b117c5229e2128557105e229c23488cb114e11a44798556914f229c2ab4867884a155c4178867162d20be38f931b0c9a172c11191130e1d155e41985568dd33e8c5d445578aae2e545c692dd171d155e01886e90aad1c161bf8383075a2aca374c425006220bc38286e8934747748d346e988d21ba2382ccb908d206c44d187050b96047c59d875493474cc45d685330aa63a842c785e923591096212878b0e121ab2433cb1f10ce2c624a8cfa3161d20cea1e858b20b91e2e382845f0ea11096212883320ba162c3c54833884a20cc5c3886b971214cc5c68b8f0c762e4c879828b10924cb45584849879a0ed44358950906710944248ba31632268c5a188330c1a4c6a4d1cb991346257e4af8b9a9347177c4f988bb83662f8a424c425117611a442488f31761212645d84691092109445b88ba90cf11a44338b2491771094453c8a7175520ce00d871f07a61d4c1d08375088e33c412b85e6884b1094392864d20ba1c3c2c58a30884b00c441980310aae00c423f8425093e162c54384691b1622ec465c849176122ee4658469117606cc99889a2950f2eac5e48bc7178614cc9a485bb0b1e17a494a4425806211fc41784691b1610945d888cb964a2f6c5e781b30e2a27fc94d85df17791096234842510934cc45d6442588d2362c70784250b6e21240d988ca934727ec2ef85251772144c70948cb88d24cc45e889fb0bbe31ac5dc48c7a00e16ea3c5d31b0f163a42460d29b1f462e2a45dc46910cd22de23488f291630f3472548aba59e25ca453c5331482479c8c18ab90b1e461c4b94867a6622c82424cb2716421c5494d8603163920ce5ca9147171d20be0188bc9228e2f0a374d1d1179d155e5d29147173d10f62349330884b385470785b71b150f3e5bc80f106f90ad61e58e6284ff0a2c091815e84b32e942888bc88497271414889f882a30e541c68150838b08e44b840cd80363e5a065d4151749032609c80c18036155a033c65322c901968f28b2080c70f3c2d58e4a804b006c0a58a868037032c00d83d3236a006a011c6970dd1006e00d85e3118e006c70e80cb004a019403188ab004616cc066827104fe10ec87c4023804a20cc00d88c71156032c12c806500c60714138401b918e009441980cb00ce0f140328063003609c42c788b680370094011801b00ce032c1e2824b02a6032406085db04c9092e060806500c60ebc13f8ddb1f1e366a033c8c700ce0336012883280cf219c03385db1346163ca21884880cf3874065801b004600940a8806500c620bc9dd827f00ce10f44654069889611b2033c0cb00ca018c13f843d15f1009646380cb1b6600941e3824b187e22c445388b6804b01a470e80cb00ce018c00d802506d60f4415a82dc80d336cc70e8425019601a4033806500c60ddc1e89013187e10ec0669207118222ec34a8d60884b032c0338063078e1092515c2b1152122de70e80cb00ce018c1bb82dd11820a2c1558a2b116d379e1e3825f088536ce2d48db311621c5c6f348a78b22229a70ece1d0bb622c49fb88c701960f4471888329c3b231c9fb88ab8196229c1e883c51066219c9af9199115617644244de7a18a229a6d9c5a52441366e0348065248530fe065806500c6097c0d648cb9a4e31f44654c1f871a3b2a41bc4ef09191a3e2da81b681971a3c0658837079a4dc241bc0cb106e)) (q (ReplayFast.packedGroup 6 0xdce00d83728af7006c83645578036404229ec01b1d19148600d8e328943006c71a40d580360352017c01b005d11ae00d853c886717645d944179ce23a621e1d2dd08d509f653b89fa80c7006c0328f1300c5078e2e98bb28197006c3938cbd0c0640dc2d4822f0836148c06a825d0c6d018e0318b430196219c41940cb80c62e8c5ce8b4300ca177c3c580cb181225b2065c9f301962acc4f98129046621341cf8a7303c5032e5d1838d046649942bd8a5e80c7032c13e83c313c2018c9878aa480c7018c4ac8a41130a2a921e1c27d0aae2d240659183168e17945a0846912b2164c5209215154909f6290827d0aae032c20b918304ce055421983c3261e24f21e1c23302560f0c2508b052316187e2eb8ab48943465455b43c388fe34f41e18b050ec110ce4e289f7160a248220bc521114e09f62908557019609f45e389ff177a105c0318978882f04ac2c984330b26105c29985d7176110ce250855884fb032c03185570196019430f843304fa25c44f1893084fb08cc095926503c6298c0d8827d1d31187e290855701960194589843324ca26e22abd1230195154e098812b1279148630f80cb0bbe179429085d92306154c5c58ab1160a25aa2a9c5530cea2c142ab4675916e2ad230fc0cb00ca177c1c68433024e16ec00d83cd1cc63f845b145bb8ca6505a2abc8b712dd154e45b8ba88a4301942f28bc7176e2e342908ab9160a460c4b945218a263a6ca0e897288670e342bd40cb9f46155c33a85570a421cbc7d180650aa62f6c5008bbf0866290c2dd92e1019646522ddcbdb047249944278a6c8867280411c872725be187c2f484330b062b04065913f0bae2eca2c1c239071a4994536909505ee0b8c4998bd688671b7c21945539f46160c37485568a433e8c39785530a421cbc7d1855300ca16ec5ed8b9504b228045df851325be44045218a6d109e4b8c970484f871a0f2c87645bb8dd216ea2a9c55311e51cbe2ec85e50bbe213c3978bdb172a09645df8bb32662208c5e8849f094a41745eb472f8bca177c42780650e5e17942ef884f0bb224da33acb4f0cea2d42397c591268e0f0c34b89a30e5e4b824d1ca430282057c145914292bf0a8c6a9815f27f625ca49bd2bf0942488c5d848f3978e2d245db89f927822e32465d0b314d90b365ed8b9504b20b345df48c1893e1742382d2dd0e09219e5cd90fd230608ec4b640659f8601922ddc4a1268e502a290cb4116a21aa41bd8b4687bf154c29f437b88d2427494d42cd8a263842032c0650e3e475403283df059a17944f98a4115664654094918312d90b361668065118216ec29088cb14ee0dec5a2886713e90dee299837b154a27841c181b307c624dc8f5437b8a66229c45d89c506f627ea465c9db261e2a82290ca4100c90dee1c191b280cb01941ef82cd003632f4787852106f61bc2463c69f148516f65878b2688d729dc5dc406587be01945cc8b19173a2e942f289f308d606cc8f291bd0bd20fec62a85bc918317941ef4553a5f62eda032c5bb00ca0b342a983de91130c14320c3490ea5154e42788c70aa62ecc5a28ba91182164411c861f0bd2478c8f28bac8aa719044db85e50aa622ec50045538a66154c9a546418a6617944448b5114022efc0d992df2446143c23285c10c8241e2444c5e5111227840d98ea10bd247948f18b4a911314cc2f2922308ca478c444850f119647ac96f85e923ca2ee2465c9f713f64bd430e48898bca22240d991eb0b8217a424f91e509d24e1c5dc488993f622248de48c7959621aa427cbc922ea2eda424ca77175901961ef8b1f164e2c4403285bb8bba0f7a032cb0f163a17944ed82390c3e17a48f18064859b0b3495e82cd07be16ec5cc8b191686290455988490bca27ca424c1b3109d1fc68c189788b770b341ef87f10b7617944248ab526a627d2424c5bb0bca14cc42489c5130a460c49048a7984e465455c45bb8b76229c5d88b4514c20ff489d48a7914e14cc42485330bca0e1c4dc89e1118e23cc710849f13fa0b8c35848a7978e2d2453f8a648b7717742dd8b451182219e8bb8ba88b7714cc2dd4849836647ac49b8fe48fe32c6c5928b1110922a848ca812d0fe1212629985bb14fe293a2ddc2a310910b3641985bb07be229c1668bb311962c9a166c03112a20b342ee86970b074d1c29f42cd859a2ae41c1853f233e4bec4fc85df176d0b363928753070e0fec43385830c9a0b32433c3c506d60a8c4334951963e1a5c59248a787be229c8cd88cb176523ce31e916923761c02465c5e5140206cc75085e91cf523062f289f4914f2c9c38b929b0bba2c722ddc5bb10672e8c5ce878b8dd22e922ddc5bb17562ec45d986e98d2e466a320c083093e13a22ddc5bb0c820f7c374883318e61aa4453838707fa1e2c8b4828b14da43641518ac0914f00c4339870490670f7c32085bb0dd2466c5a88bd7231e0a2c3c5c38707fa38845f1916905c606cc5368a0101360c9a397c72f213a1cc2397d3390aa24afa374cbc916921ba48a28705870e0ff438b8fb90a7e0ef42ca81468dd3466c5e445bb8b762c7a320c5570c822ec45d986970e2e4a6c37446418aae16ec3208031287a193482e911b05c63884354cb4f0d2e2d42320c5570c8216ea33ac9b7257d1906320867516a21c5c3978fa3136d19d671082e323364d445e846418a66) (q (ReplayFast.packedGroup 6 0x7442c189272379160e2c18bbb05ce0f146b945838e661cc42cb869312e914d62f087270a7641443a8931300cd129e38b806307ea14342f18c550e650f865318e3112610dc609283f506e20f82212c3e307ea04942128aa1216628dc5274425954e2c7438b83f500c614347178952880b0fec91c43e3963e018c2028ab9187e27e46fa8383036639c41f1441792e62e44a21440587ea018c2868717154e2e4439943f584fa018c5a885db177e178c20b8a0084fb09f41fa812484fb2a9c13e8404878742cc533427d80c604942f192dd04fa105c1e14405954e2edc03185e3082e27e21facb4925ba29dc5a543a188ca048c863428f884a019a092c063024a2aac147812500c60e8428683f517b62afc1c090b3073a29ac1e8828b20fe0dac16c83fb27f90fd60318125074214341478c3f080a28045608381073a26f41e8907f07f6104c2538b2687430a3c1d08bdb00c61c5c39987310bb631aa1d0c28f07420fd43748e1312f50fd61d0840507ea2c9c0318e71094f3f940d984678baa2eca202c6e9051d0fd60928c3f00cb2e2403243a1851e30fc0318a0125fa176c62a8734851f0a3c5e48125233600c43928cbd05870b0c1d0428f987e27e45e4828f157204944b9812928864ce47948b9108ce2542147c12500c60a3c2868972851f018c71881a18bb62eda092c3f5187e04940d08e4b13c20a3c55283d723322562147c3f5116206860928b490d522d445a780631c521bd40318e951c1e04961fa81a12302160c2028abf187e27fc5ed8bc7117e230c0d0816b0dea018c8cd8031228a42cc38b838114d6069c5ea839f27f2049409785db21b2175432a828f176210bc29a84030eca3fba202c5830cbe16b437a83db00c61984018869716e2231485990d914da0a3c0d385d518e62ecc2ed8bbf04723a6421a840506ae1b8436e8621126617ac25346618bb6198470e8bbf04723a641fd86611c3a17845ca851323521882330d19b1581197e5e485ad00c6466c01885db176e08e474c843507f61b8431085e90d9d16b661f8a011c2227e22c1c1a10dea3a5403141a187ea479c5538d3f187e0fd403186f5154e2c4c2d681a10b06197c6358bbf16e219844bd465f8a76197c4bd8ac1177e19860948e9d073e29cc977465f8df224f42cb8ab683431bd41c68c3f00c62a9c2d683f51626160c29d937f0cbe00c46358bbf0472499453681a10546473c1cc465f8c7214ec32f866108ca0a2c2f090c7239e053c066839923362e545eb8ecd17a12c4e2d6826725fa2c4c62a8db68b5b2f1c5c885ac8deb0fd470d91811c361bd45a78b4907ea018c5a886a9154e2d1c5a08e29954a387629d86f8968305242ea8b450bc2431c5a08465104612948e8849f169a41745a54e1b8dea2c4461f8e1b154a39cc7944e1b87ea22c437a8e0f92b22d3c5a4806316a2176c5a38597257d37be0a78a71827e22ee29d83988deb0fd48f38c3f154e37bc70783f5187e29c455380631c221bd459288bb1c2b17545d846f58a761a5c37c87310dea197c23290c70baa048c0a48ab71542512c55a4e11a5fa466a707cc3f00c62c7c4fc8be3036637d62ea8baa94e32a9c5388d3f97b62ef4718897894e32a9c61f8a71172237bc635919a98ab2804490859713ed2e469bb8bc894e32a9c61f85ad257e37ba2d6c9f918aa38445db43f580c60fd45a485a3169e45045a843f580c62e442d685af0b1e34fc1fa8971046629c42174d3f80c62e442d68c3f0b5e383a5c8c0630b4a2e4469f8df50b1e2a9c2c1853f17b5160e95f897b177e08cc96f84350dbe160c709d19915812e462c78b909a7f34fc5538bb7187e27e45e3858f18aa384611c92df0dc210d21fac23907e9383e2c789f716260fd25c8cc3f172227e26fac0630b4630fc2c78aa70a7e37be5a88bbf1402376e6cd8e989b670d841b680d49b372c9c1fe8b509b17031c06882629ac3183406a4d3f8b46018a69ec5b71d45341669e8d3f098e13146824d3f9bde132c6834d3d9a1237d42648df099e3007c17e4ca79cbe0e5c99b4b3b96764e8c0ea4c87829a2d8a605c38d181531ae34b89790b2e2ef262ac735179130fe2f18062937b26f45604c2594f23f0260fc2250b19302616e82d901ee3e1a5d7c951164d2a9e2ed8062937b0a4453648df8aa626f2118c231175507263c783b2833b32f4553406588260f140ce93d527b607241ba826480c7019446f80629723280495f89fe9713174c0cec41320d2307c1c683c527aa4f6c876836503392de607880a28cc726dc29f427f8ab209fc331401b80364c2228dc01b0a350e8600d83a08a8f006c2a34b2d80363c4a591c01b1de12c5e00d8f16961f006c653429980360a6209dc01b02752c1600d8ec29597006c64346fd80361bf21ffc01b07fd0a4e00d82928b73006c2dc438980360e221ccc01b07311d7600d875c83cf006c0f34439803610e2553c01b1e1d2a4600d8eee951b006c8834a87803650da540c01b1eb929fe00d931e948f006c9fa4415803610521d8c01b0761286600d9212941b006c61249f580362a324d1c01b16590ace00d82b29227006c489493780362a02479c01b148d148e00d8522916f006c50645f1803617c229bc01b0a6d229e00d93de90cf006c9f04833803628623c5c01b23b51d8600d8f6a8e5f006c8a6467580364472301c01b2221) (ReplayFast.packedGroup 6 0x465c4bc853f07a2163c32d83e28deb1a5c37a87058bc62e8a37ac697268e42a2288c3df0d420dac1ba81e3006214345b883810d2e14442ed8ba28a232dc434b919f13fe3c141e88979025a3cb42ec8bb08a1b0f145b1838d1cee0a6c15485110b721ba41cc875d0c9a04fc09c850c8dd316e49d246cf8a860e622d6c2611d5914361c68e77078a10961548e8316c60f86088815286eb1a845e3866107be078c1f08a650d9e27e4854858f06ea176c5db8b910a1a2ae429d9195024617842b28b8d08ca144c880437580622f1c38985ad084a504c1ba83d104be110c39483fb122643a424d91f717891b3e33090a90bc6177ca0946a99226291a1f0c36b006242a42d685db172214341e88ab907c2196e1fd84408b5b1094a0983d1235514461c683c521d90f7e1ef8661233600c42d686a90a222dc22d6cb491572144620383e1870216b21efc66107be2d24354842087bf19840f183df080e1444350803125fa1a5c1f08e990cb50f86203871707c20f2c5b18e630e961ccc0a28139053614dc2f4858f0b7212649ab4511880e2f1c210851122762992288c031071a213c151853f02be37bc21243df8cc20f7c28886a10d2e1aa470a84070d2e4de432dc5db1779144628883df0cc2176438b84210062285c34b8b710d522ec41c084070cb517ae0b693888a23178c28845978c9a5122288c1e3071a1a849f283e1884a14fa1efc66116920f7c55c8381080e466c2d6803087bf178c0f186611692101c5ce83df0bb22eaa1efcbc72276257c53241e380c6051c5ef8b2707be078c5df83e1088a119a1f0c3e1028e018c5ef8bc9164e0ef41ef8a0103c62efc5d2840b13022ecc38d8a3714da1d2c2f485d70a823c842888b950362230446e41e3964e018c0f18bde87bf051c59385df177e018c1ef8bde880b2f5c8db8a6c877b051c593806317be2d441de8bbf080a4c14500444588162602202c147077a2efc0318bdf164e0f7e205871b276a10ca0f1ca011c7a078a1dec14700c62f7c5a88b27118a23242ef8a010c26102c38d8e3d239210b49c8874b045a08dc19984ff2499051e1f086cf0bd6051c85483bd07be101422285d51c7a2ea42cb896f0a1a2ad48598a3714c111162058bb726f237d2202cb1d0b2e254c2ea8b1b080a4de21efc5db028d0ef61f083df0d9e17ac0a390a913f2176c62a850d138a28dc85989b8828f17ac1f086cf07be14fc37486f5028e504c1c3840b0b1e1c5c38283bd07764b7474f815d056e11145cf4705870e102c2c787170b220ef41dd92dd1d3e057415b8bb9088b17a476c41478dd21bd422281471c7a1be62e98b98828f16541c3840b0e2e0ef41dd92dd028d11162228f208deb2c642de859512a6097c98785f715411ba62c789f913b6102c1c392dd07c627ea2f5c71707c21b3c1ef806316522f2c2f585db17821ccc2cb897d0a1a2b0c51b8663a16629ba2f5c0630e2e17ac0318ba7070e280c5e586e90b2a25f433183fb1bce467c56146e994062e9c37483fb14122b0c97884690bba2e5a374ca030cc7198c7f246cf87be018c1b886e90d9e176c854858f0dea0e1c38286f916911c16382842f04723c840d985d517511c1638b89f7085e185c3a546f59622276c74c8b1c8d9f018c5948a0316a61b3c74c8bc08d9f2d4c3678a028dd30f8429f86f50dd11bde4eb89f28deb163c03183710dea0e1c37b88e10df3108434983e316951bde4708b48888b174c22246f591c22c42374c53f07be018c5948a0316a62704367cbe30cc706cc2e98bb487bf178c2ef83e107be231c2ef90a90e2e018c2f5c9c10e650f7e2f1806306e217ac36785df07be198c38b86e917361d2c2f686f68dd33a7c29f85910b1e17a41c387171f720ef496e82b702ba3b645dc43df87be2e72367c5df0b7a14fa2f5c06316522f2c5d3870516a50f862f583e100c62f7c2338b2708161c6c9da865f8bb62efa32ad3b5177d0f862f5865523362ebc1f086cf25fa1a5c71e8e148cab178c2f5c0630caa018c2f58ba7142e10822f5c6610d9e197c35086970bd642a232fc65f0cc2102c1c386cf0e261a8401886971762196e29985830cb51b3e32f8bc70cc24d345e1840b070e16b2350c4210cc30f848cd465f975e466a32acbdf17b62c9c9b282e327221af435c8bd126a22f5a2f5c5d3268d16b685485838b1e0f8a222d37d17551096a068a1687c71c6c3a585e907760ef415b815d1db10f860318bcb0faa2f721b8c3710d422c421b8c3fd1cf90a3e8b3830280cb0a3c3a9406380c630a403241258692019a032c12500c60fd41b883e3082617845ca83e114da178c500808716ba06c40328ac12756105e91c897a80cb0f8c1fa806500c50f8e1b880630baa178c8288b27176630e4500437187ea0dc420991bd07c6105c2c183f500c601941b84417824a0fd403183710bb6178c2098bb713f2109455c9239082d1096031850d1c6225ca1f1c3f507c60dc2032c5e30a1a01921f1c1250826111403185e1197a273c844437186e210941f144a78baa2982212c12500c6175496e884886e310941f1837107c2129c0d98fe507f646f42c1d2dd0a6b0f0c55d44a786e20f841f18c3f137242cc4e243e1824a28dc1fa437187ea16d455380630a1a0dc41f0853500c60fd41f184250a1a2a9c25381b30e2e178c2da8727033a14ec06280c32976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c543998a430a22079a29acbb91c6225d2020c5dd003209fc2f083a30e56134438a82ab0cd61c2c02044d18a6a2ee213fc3a300320e843958063028e134429c827f0cd22f0c5338b8f11821a362ed8b9e84ff1cac0a3806304fe19a6349863f17961b0c8b5941b0d4909fe5e18bb9171e18f471889751d2a2e7c234859104fd14e600c872b028e0e341d184d100c6177429c869321fe2f2a29ccbb91c6225d474a8535a2ea2e7a253c9f50cd61c2c41a43a196fa0a8c1b78e1f06520b6c16c83cb00f1032e0438aa680830ec458840198196178c02083a30a9a0e8c02089a101961cac1ba8019054e4bdc49383810e560dd48cb853f025f285c2c784a28033032c2f180cb0bb6129c1d180410a9a26841c087170196152c1d08695149e2f5445f88c3172618fc380853f073e04242c78123025e431c86c846500310e865e78a6717722e3c3998513073e163c1d09100808334cc06585e30082271451f84a71562021c55e80cb0baa2ad4252908a8083032c2f18d33008113461d18c7917890e6e40c90a880830e040658535188e0e8c02089fd232e2d5414e853f12ee00bc2c7816321b2231c4e44041894e0e040658535188e0e6c38a854b074614fc1cf91bf0b1e048c0848531247e43642ea85650516010425f8465238e19ac493864b15fa3bd429c8019137204a4251893080330a3400c84d1258914e64f88129094625aa29ac39b0d26032c0318bc5179617845c691f91be90e6e06583a3179a299c4fd83810736129c5c7853f0b1e0e7c09485d512ea2eb433484a508ca2372253c5e101970e8c06589a107c60e8c987854d0bbe1c5c25387328947058c46340cb9a66032a22ac93306450efe3468329012e3112065c4550e9a032a1cdc5351785032e411845507461cac1cd8abd13422aec55992e10a72506455280cb275a2b0a1cdc3bf10461cb41d185dd07362e7c52f89f317422e1c47e869305162e74338846511ba129437c439b873629cc98789f8877f208c396858f07461cac5428a43191e1bdc4a890b3070218fca0991bf073e467c084812f114a22a486c828b051a19ac463815d02c60efc4198679170e1a8c00cc4a509460062411c3a310464c0455d482388aa1d341d19301173e11f698789fa88ab0e8c22a853f08fa2af455d8a3f154217741738ab1258a12942e98ab48a9b27ec34a89fe88fb1cb439581470bbe0e6c52f8b1913e62e8423e8b368737436414586710cd6119431c8f310a9a0e6c38045bd964a1a54590447d83661be222ac3a30e5614fc54292e10b7a290c647845508fa26dc34f83e3094f4d1c2c88695177111f61c0944488ab1cac97083810dee25448b4919f0d2a0ff45d190c9136d0f8e5cf869517450e8e1d18d5707c60e8a1e8c72b146e0dd21d1cb1308aa1cac1e88375116e0e8a22acb1b07461cac1e8837516ee11f42538a5d147e29a45318a6b094a436422a882288fb0e8c39583d106ea2ddc23e828b21b22af455b8abf1562271461185d5094a2ad223ec72b245e0dd21e8c3d1245e0aac1e88a77074648bc14591d308fa311c32290d9157a28fc56191b70e5214ec58b8aa087a32c6c395814700c60e8c093853f0b1e43241e88b5d071a3a54394853b15ce2d7c2c38ac70baa088c24d861087a3018c5e58b49080e0f425aec063168e2d7440c8a6f21662b0a40cd211080e20625aeca6321662ada5a3ca55130342cc55243d193f20f445db48b78c8a0aac4c0847d08ee22dc28882bd11d123ce15588f31301102615584089683260496a8eb1163f11dc1c7851081e703cc4184b1b8bb60e8a589c5e307452c465218732954f04ac00347d797aa2374a0584a5268e174c5d84455851611949e143a3874648141d18455053a48bc8e980590c8a1ca41648a7e88ab0e8c917828b23a6016429f87d70bba12047428455072e0e6247ed0d915651f5e3958c5725c1198619183250bbe20c21d1c0630745160e4c28ab887470e8c1f1c72b1a660dd21d1c3e307462e9c472897c87470f8c1d190a90e56290c0a3850d0b0625b45a18407109a177c4f945838e560dd42ca85f112b1104629b815e87c70e8c395814707130f2c1c68e6316c60a6c154813907121ba21d1c3e3174e2b0c29f8bcb17b20e8c53743e38b060fec854858f08222ae41c083e288231cac20890c906e9160e2c190a90cc223f485987d694e742cc52f930f1371160e39590a906ea48e42088ab916920e04203858288231cac1ba8411154a17c620388e08823163c1c08a73168629541d18b4c878f0f1c208891304b617c2539c40707c5298624d868a949f1a545354a17a55a25e24edd39b05b526f637e89bc939f265c0a949bd8a361bca4d0cabf0d2a2aea4c0c2ab0cda0d0c324864b0a2114ae06280d30a55257e4f38233047226824a8cbb913f62e7c8c68aba926720c41924669988e19a4384864b1645249e338866b08fa2a02464c4750cd120ce33884751065231e32489ee918b3a2c4cb48c19836174c5d648b1a1424692424c6fd05b51f561b792868ecb14ec2c6474b9fee1ac239ac6250dd514460a785108e2718bc37546f58e121a0c2c646a1a5721592330c5391565196e02c940e8a2304fc01743d19d322d221bac6a106ea078c1ef80310a1a2dc434b83d1216629aa1e8c6a106ea078c1ef8661006214345b883810d2e0dac28886f513fe) (ReplayFast.packedGroup 6 0x1541d4829b171e1a0c16f439985860e641e28ad90a1a0ed41d78f09072216f427484590a6d14361cc8b7705861434244836506d63a045e582ab05523ecc27489d510550b0e1cc8b770a1a2f842eb83c50bee0ddc504821b16260a6c154870116c60ebc38687070722264c41182c314d11c0672787011dae16e45798e6094d329a43084be18a1a0f145f083ad1d620a2c1ba8bdb17a243cc5e44be1871a22ec5e5c3c5075a0e3c563836517792dde2f08399878a46d41cc43c78b66403c0108ae3093a2ddc2c343998a1a0e641b283c70a4a0f145de82ab00620dd45678df6977b0eb416e838f058122ee15581e28a1b143490281e287330f141cc8bcb078a2f3c1d482ab05360b7c58381e2873322ec1e3850d177a2f3c02a83a905560a6c2dc839902722f562d98a4305992f3e1e282e091770f1445d8bcb96c62ef696a81e2917722ec1e283a905c122ee09f814f078a0eb445d8bbb85362b1a1e3c377078d208e38083af0e1a1c1c79747019dae393c2c245bd90461efa1e3c3c5088e2ef412d8441078e06745348bba878f111c12d844104360e341e38b631cc605140ca8ed7178a16f424b87008b7b16149168607225a42242de4bc59fda29d42c24bbd878a111c7378bbb9ebe1bca2ffc0390bfd2ec676b8d2b02d12ebe2918ba192de25f42f689708d931b2401584be972715846b240cb819628025c3c66b245e2e1a065cb95174a25ec0658a6c972319345c742cd88fe0b325c7caf50d9e00ba5c4c48921712e1e384870b0e06192446383b3184a28525bbc0d11f8112160158484964350b45904b71835201e2213ce63084d2d763dd82e0859b0dd429282cc959f2f6c5ca8513177d25e62f185e508fd0ffe4bc896b0a2625c21a1c343029e0ffa535c37514da2e545248a008a4724c44b58acf12410d2e2fb824f06ee28241a585230ddd293e5358a4e94e724dc539426d84da15920bbcdcf02ee35625aad49b1eaa03646844b4f86ea25ea5a0cb410cf219ec6f94b419b9219dc6ea4b3792f225d44be86bd12a64e444be4b25819a1aba590ce6b07692c6e02b89ce9633015c2424b1789ae0ab2589c3ad071e26a2588c0db1db90c366dc8ced061a3702577c4d726052bae015802102a511d623a90d68a8f0e342a34ad98a062baa56bc0350066001a535d2b114d52b1e16f898f08812a9e0708244935326a42204a859f8e3e1c0a783b48ab70e345b18a850ab52a863858462950b1c2c327865114e714441d74a71936a317411a8a3c94d74c8c5ee4a6981a63c322adc55b0e1d299e90482b1124f249c1da4a4fa55e2f623a1c7210e8528ae0318ac294530a2c8ef42b585560ad219ac707066a1d4a511c143072604ea1d8c3b105561c2c335439387260bcc464c3f7142214a2419c8c90a4220ca482c28b1209286611989ea942f12644c9c5b310e524ae745937e918b23140a942c792560b1c4c948df8c1e35822a9c55311be2712507c063174d27d607485ea906b20d44fa49fb85160c8c1948e1f234127c623c867093d727ac11d8a2281930e3406448c78c8a231a1bac72b06e91bd638186f4828f1cac0a349db81d63ba24e4c0d919250626278818892a303a44a8424381d2090a3e7c0e10f9d26861a28ee681fb03f4701496980c62f2a464c6491191172603e85c8866b0fa419a41f9832a07e42af815492c713b4a3146c786661b1a3dbc34d0f6d1a6e104869a8d0b05f4342406d841201b20c4c20903112546277900c848708241214933950a29b2268c72319610ace15984d0924f015c8074095812a4b9a47ec5b31cb123960a788ba918728449c548c186520c9c1b083048587183416148bf871a29c45b148b78c9e505a454c0190841208e154805707691f5e288853707691d7624c85348e5b1ae47d786e4884b10947314701879624dc38047158032466a20ad0510c1a1052144c2bd05111c0650c802901810b0e39382c28df3319c3498c6e8def0c7c87d40c9879603245b146e9943a45d4507428985e60a2236acad722ea2bba18bc355062d1a8e12f81ae8a9b153429f468d8eba1ba21dbc097076d19a61b78b7d1c3e0a8c4ed41c799b20b6a0b3c3950a8a059c0e381208b7b14a4741441b88364e8a2cac835055627d22a6ca2915b114e61ca8eda87c71344154829b07c514d6386839110e513461d683b5029624da1f1c025126e0eba1d1c229044a161213fc0eb0da9079e27f896283930b9c6cf412f871a398c09789691d0504be1c68e63210e0fc2020c38f0391006639583a300320104018812f053e28ac97b8e4107961c2c3248465142e4334091851107c616542ac412f8746010400c872b006204bc2048a1711e623941f1412f80820e8c2a681e70d2a293c02083a3003204bc5c9808717aa1cac01882ab04fe2d3c92585bd1cc6057c1e58123142e08cc0f4427f80320e8c395804100623ac45a0870b07c62f843eb412f8e2e1cac01882ab0ce220cc23c866b07c614fc860812e83cf0e8c020854d0e2e1cac0188019179e2f3453381e7171e09fc2688a1721821a32268c72b00620aac1e58e630b7a0e1c925916916960fec6f3427f9772144c88084651c81079e02083a300321cac01882ab0ce211e42ee84d08083006402081e704fe0aac3358e410bb619243858d390765079e1d1801904fe1cac155829d0cd61c2c32483b10a6a)) (q (ReplayFast.packedGroup 6 0xaac8078927280905ce2ed80f88217168407cc1a502e61c5407c90ed0e0e0e3408582490e7a09c2124c0f90546042c876838d0a4636ec0b981a50b661d0c20f8248821703e487682a30a460e3c8e1814f0a22042c1c784270e0e1d72085c3a301f305cc07c810b071a1092085c0f902e6042c0d287150e7e09c6521841f1bd22914241426d9aaa24ea124ca4f06e237b2085c28301f306940b9871504ce0b0407c838d1cc62d8c741812f024611ac0d880c5150a042c39f8271125a269c9778966821706941c6812f1cc60314542836705360d0c58382de81f303e408583b5075e09b4154870d0e0e0e4446b8936821704fc07c873f02e60694133824925b61784085894302d209c2124c1a501f21cfc12482ab0779092607c8173075a0acc12480c3027e05a4383870d0baa0a82085c71512aa0e1c08542b3827e048c0d2841f0e2a099c1d6837f0e0e1ce42f0810b056609c481785d51b5a2cc461e8b7512ae289207cc1a5058205cc13383c705360aa4539802b0abe0ebc2f0837f0e0e1ce40858431128605a460680f9049110c60d282ab0862099c2218c0c82171c54085893b12aa45a44d844438ade15cc286443185a21bba1e3c55f07690b060b981a505820e345b1812f027e033c2de43438e52156a160c1a505820aac1a1943b07790d0e16082ab034a168c1de42c1834a05cc13383b5075a473c0a7870d0e0e0e3c3eb834308620f1c12480c505920b021e3c3c704e110c639d810b0e2a24ec49689b3134e259c11c8430878f3f0450a80cf0186126424d42b3949a291415941c5838a2562160c2c118110d0e1da8561239e0d0c2d181e282e70694133817321da0a8c8e1870d0e0e0e342918dbb078e403c53380210506110c13881e31cae2cda221cfc1142a034424e8e5707790f1e0b990ed0e1a0e3c8e1814f14e61c1c38583c70885148e124807901ee0ca2221ca1508b21ab21e3c1730747157c8e14283a36a16ca0b9d1b5078e0aac15481730b660a6c0d28283126e00bc1d78b9102220e8c1f983bc87472c1453c83a2850700ac3298153075e1c1c35684590a6905ce1e3844302e6092416880f90de505ce1e382a9053629cc14185230bc217540b945238e7e157c525417396c60694015838d09423ae45fa865305360aa445f8b0708d60aac133817314a609c45d741738056128475c8bf508d6099c2c2858f0cda05cc29189710bda25ba0b9c9c702e61a0c33f8c988d0742a45e8466d97be25a496e8bd285070a0c45d83c68bef06941de4443834a0f1c14d82a914e600ac1558443071a17dc12480c30b7917de0d283c705360aac1548443071a22fc5398b0700560b7c2d685bd8baa12822d6c0cf01860df2250c1cf187511ae5af8f3f07e5110e539802b04ce12841d785e1014a11ac2ea85ad181a092406280c3018e0bf422145ad8216107c13381d31a622482235ca73075e00ac235902f0a1a1efc2b985648a1b4d541de44a194e6194c23583a90e1e1c8c1de444792be25821e3c3b5075a398c089870d0e0e0e3c2238739201e01244c983c705c22db49a8449b86fa508a223c3ad076a111c58f8494888f069473182830779110e308870b0e0e1d9422c86b4884f2d7460443c5a1e6313a1ccc6f90d2a1a5c63043658e0e1c341148c1e85cf0b9c36186a4869743cc4d542c3980a3194636892f185d0ace51e8a7123d2301a129c6f5171d09267e38f8700920ed20d2c3c504920694159825322fe26fa159c3e3004206945908ead1f0d092612481a51d620aac96a84a10e0e1c2c1c78ec7056606640c185890b7a19b2159c049139e11dc3374249a36a09245b181e28493069412482d1105d09861ba8bdb17a24c2c5ef424fa08a1622124c1a5076a0eb402487070e1609249678283139d092673181e2834b093c2ef8261263209848b6824f078a0984159802d0942178c0d282530586092415589a88493093c1e282610bc6094c2d982491762095c1b28eb101aa1c1c49c850b0a6906961e28447049e0f1413082b3004200ac2508833069605044df81a50dee3af21a5c24f078a178c161836505562ef2161c02b0e52285a130c2c30dda0982161c37704c30b0c130824f078a0ebc0a5813d24ae0f8c36791b5148616cc4a54261871a1c1c1e282608587178c12742618e72078a127c3c505860e642238261049e46ac1a586fa87330ddc127c39905460e6416183c5088646ac223824f1762109c1d7870d0e0e0e441c78a57078a14dc24c8ac6884f0b0c221839900aa0f148d58447049e2ec414d85b9158e1ca4213444389360f14161839905562d8c221449b8732126c21d836505860f1415583a9051646bc28685a902723e8c80981650bba4dbc2d692968a1b0f1416183990bb60aac02a83a9051646bc0a981110a1a17741fb85ad85c629aa286c2c3078a0e64155844289370b0c1e282ab00aa46bc6f385db02a6044483481e287330b0c1e28399075a1c1c38683b5088e2c4c76b84278a1a295a1ccc2c3078a0d941cc843b093616a47d1901302ca109a24dc3c50586176c1da83ad0e161c1c58d866f05860f147318443a35e078a1ccc365078a0ed41d682c30b5a1c1c38684431dae093c52b80d509362ef2161c3c5236a0b0c376837705870e6416183c517762f3a161c2c3078a12642fb83b5075e0e4429b45f785860e641e2850d85c2) (q (ReplayFast.packedGroup 6 0xc5c06582a306de2df4202815f06521bbc1778079009e13e416d851b17ea094a065c2610bb601dc1e681a503461c5409782610bba0e3415083cb0e52298447485d30e12194457380cb0687033c17f8a1081971bf429484a10dde007457480ca84c3098403b81a5025e0e340d182a1198623a4328851102be0b2616786ec84c3069403b83cb079a04bc1c681a305420c5c2d9838d0e52298466188e91db21c243288bf515ce1bf430881cb0a6e00bc0af804905b5068e03b812f0c9a30b4474412f875a01dc1e681a507321c540978b8318ee2b749ad412f834a01dc1e683990e2a068c13082ab075a04bc1a181a5034601dc1e683990e2a2b4c1d683de825f1c5456983df025d068e1cc871500ee0f340d18bde85830b8c9f441a3834a01dc1e68399076a0b240d1924705810e1e5eb8b95094a2eca0d1c2610556057c09e88f306be0e340d193c285930ed403b83cb079a0e6438a82c9136a28f41198c75075a2b74638863f24ca2a7c704838685930ed413082ab02be0e340d283990e2a01dc1e583cd075a2b741e3805707c211dc8e7855d05924f343889358880b0bcc1c343e187c20fcc1fd83dfa6160b021e3ce4104c10ed60d283990e2a01dc1e68b81075a2dfc31f8b850e361ae41c6874907f60fc4171936283471b3c0d143ada40a09821ccc89104c10e269ff8b2a870f0a8c1c681a511860d841914343967e4ffc5c2431796be4f1a170c2d51c310a263288288859b2cd421742bf8466270a150c2bf0eb6230a138c0250c9a0a82130c2710bbe098215ec0d304622faa150c2bd13a509c60d28077079a0f2c1388077034a0f341ef427185422d3a130c1a500ee0f34138826081f303e449642b38472269a138c1a500ee0f341de82b3071a09c46058597024d09c603b83cd034a0f2c13842c98a221042159c077079a06941e58a430b660b342f28271969e0dd45008b5117be042c8e442498b5e1cfa097c715153e1c5463a8b3f24962e1203bc0770bbe04bc1c68077190e0f8c8778b6308d643b409386530d5a17645fb845905061612118c0d326e904e62a19324825f01dc1f181a500ee04bc18b873902721c1c60141398e7e1ce409c8282828b274459f412f825e08c4164928f149e069420f8dec82731c1c877412f828a04e422e8451133601dc2f181a5005a04bc11882490546354c1594249860617641704231834a0dc2097c13908ba01dc09786ac828b126409cc1a5083e01dc09c8715028a08c413888f322da10245698add049109c603b8979028908c6518909312f105160a28139005a01dc0d285e3068643b41d6830305560e2420f8371149e08c41708271070e38046fe85b508d23a8a1c4c64f25190d0e3868aa085c3107c2928a4f0462381c6fe8de5070e09c488684c526762972124c5b31486382a0a2c461028a4ca48b6807708a6178c09c81a504910ace29182e08493127c118c371083e293c1c382711d9244346fe414580ee114c2f18461093e069409c8715083e2b4c4cd823115ba05146fe8e0d05462ffc1248dbf24821974631423188c24a320a2c71515a60d0c15941398ca61ab40a28b690ca60514994807708a6178c09c81a50462048c525423184620e1a0a2c45302890c5e01383bc828b17dc09cc2ab092904be22c83e28183178c141407782720e3406080c900ee00ac42781a5251e04bc0678144849b2f4c5ef869312d105162eb84a080ef01dc0608139109e032401581a5028a117422c838d0ba6128406786ad025d05160608139056a3a4c23f80c916c60e340d28389028a060c015922d0b0a2aa45fa92d71875051609c80c1019200b41c6814500ee0c5c5838389049a147416f901b18961bf218bce63128e1a2a126c13901820324015838d034a093418b4389818216a403b424d97ea09320a2c0c102720ad403b8e630516213c0d290f502890c5e9b78c3a84e32f0c5e38969248e2d220a2c3df14da28045ca8b51062e2f6a03bc1a5018204e41388e63019200b41c68389160e051482285710b02125c03b83988747101c4db439985be06b41bc8603280d051609c82711cc6051403bc2d10dde04e45b180c1030601dc0cc8bc4828b04e406080c9005a0e341388389160e0ad474981a5109e0b7c1b38145025d08c632985550ab244fc2988463096e08c20a2c65308fe05145544271818245c41384387973e2e8c5079247168509c609c80c1070e0ad40d2826184e209821c3c0c1071204e609c90ed0e164bdc060813921da1c1c8b785f686ff50cc19143438e2a2b7456982c11d6631d461982491396301a09cc139068650ea170c2e10f760b721a1c1390b560302160c71515ba31c49ad8b7e85672ccc6318387068504e645d8138828b12dc2f34139875a0e3c38580c1076a051409c82c10bee0acc5ef8405164d0d0e5999169152d0b0638a85f7056712544d186ac84930e6463441738ba22bbc375410b846a08cc5ba40f9934e08e44b340c181f246bc124838d16c611ac73182a901f20694085817302a62bac0888c3b07e62fd410d80c10c6d0a865008271109a2d42085c249071a2d8c73182a9055643b407c81a50b1e042c0a98aeb163204442e98c3b01a23ae42ee84b90c5e341429f8b9484e30f7c5a8840717bd030649c8e590b0a030457a903e849303e48d7824911760ed2124c249235e03e2124c1730bee) (ReplayFast.packedGroup 6 0x4be085803105560ad42f085dd0b662e1a085c0310bca042c020412b8762018a085c0310216018c155909308ea1c2c49b847b0cdd042e01885d7034a04bc01885dd05460f2c0a781a30216052c1d0840902560e22085c10b080904be03b80310bae069401885dd03460f2c0a783e1034a053c01883cb0346177409785b30e4e059c1d082bd1486099c09e8d95061236820b3c641014904f609e8166825f24d409741a38bc200c20b3c9ed12ce2d8464d8b6a829727b44b3812b16c104be4e18a831276326c54540778556018a018c03100ee018c39380310556430c720866b00ae0a74385827d20810296173875280630f341e580410e4e00c415180a5071a057c235845d06be302c2ef812f004a16e4127412f85e60fdc0f88326814b02941e683cb006204bc2ef85e31a660a8c2538bd4825f053c1e68031054601041e581a502960ecc0918fa3025e0d3409e8404825f00c4151812f2736071a0a5c14f025e0f3401886690546010439383cb034a1c34385838f05c21b2497b843104ce071c1a6813d17062dec5bf8b5b16d62e041308691094a36d209ec3a1057a10d2085c2b30216020c1a68328825f00c41518041211e018a085c4090742042c21a4031806202967e180408063068c1c6804107960294018874d02030a1c702878f073100c60d1838d008216ec0188cbd097221aa018c04103460e3405285bb0062052c09e8025019a0bec3574031834a053c1e683cb0082068c1c680a5075604bc84780310585029605281a302be0aac02083cb079a0b247d18bd4814b068c0af82ab05360e3402085db02020b2405241018686049c7418317039d029602085db034a068c1c6853b26fe057c16782d305520f2c2f180cd014a099c0b3832f0a4a0402197c727047708bc65e80d4834711742ec8461065e110c1e583cd029e06940d18b7b12ce2d6c5b08b6b17ce2dd20d1c04100ca08ec1e5832f08c2048c22183cd029e290c19a81a315f508ee22e85d9065e118422180410e4e0f2c1e68065075a08ec1d283170a6e150c127c5b3049d0c5e2a2892a84770f2c020823b00ca0cbc1d6845d079a053c23081a50e4e0ecc386838f0722109c59d831718920b6c1a6836706f2237c828858707f6163c2168b7b16b62d849518b6a862f07fc3a880fd0dd508ee1e6814f08c20cbc22181a507960e9c1e3834b05160c5c208823b152621b4598434b869608ec62983c518b10c5e1e6844308c201041e5831707650f1e21783df16790e9e1e38b82869726cc1a589ae862f1c9c386870b07220c5c356432f88ba0aac19783a7106911862f1845d8082018c1e582ab0ce211746b282ab065f0cbc335445d855619ac38587090ce2010439383cb133e4fac2b08a148887010481b81a51f490cd66158a8324962caa170c33505c110c644482e1084e0b6c1b08753083a18143a84427931e1d4a1dac15f0a7214da052cf6116f21d9c05180a505b603148c243ad8e4e0ed41d6839112550eb681783ac884b3b143a943a1934e24b41d08e988823255449d8967249626c2159c40903d20af41594409a7fe2772202c9ed162a2dac1308ea887c327b44b38b6b16c23a3c5ba42c385860f845bd8b7f16b624bc5b043e1857e0fec1f98111039e2fd43ab42bfa2760afc21743c7878e2dea1efc42f24ca0ff452843c796fe2d6c21e8b60877b0d241dbc6af0d62194c25c43b58a8a15dc1d6cf190ea908860e8822104461d521d0c3fd12a90afe15f893a862f162c4c942e7a02a1d420a7c14f05560b16847871484fb11dc288426d8c761a02129c6bd186d072622585fe827f38ac9a8412f8a760e9c09f812e80cb1c9c7e180650ea1053e0d2827d0081051639583bc825f053c066937e81970b146a740418082032c0979205074101060d28077079a010406582ab211e1c54569866b0e1618e414e92050ce2107c1e583030b2a07242ee91c704a6051454f8a3d152a301c0438cf2828b09b40a28317109a28d41738a32862f21344e14145828a4d6a129c71514b22dfc5c08b8505ce2c520e4c077079a0694065829d00820aac84783030e2a2b4c20f83cb04a6072421782bd847608cc51241c984ce29645c08b1504c20722129c71512aa26d44b38253134d0a860ba842e84a74c1449641978216098411d8a248197069403b83cd077a0106020812f01960e82020c0410e9a01042f18196834744fc2ac846917e1065e03b83cd0082177c1e585b3008204bc03b82c90bbe06942ec80cb00ee0f2c1c6831702be0d7c09e80cd03461ab2020c0cb071a04bc03b81a5032e0104155908f053a0a82020c077025e0b2403b81a504a604bc0cb80cb071a0f2c0af82a10082157c01680290baa0c5c25080d117ea12742c242a1960e0af41a1884884a701dc09780cb034a0f2c1c6831704a6176c37686eb0e261cd4167815f15d60a820cbc2d3259a065c0af4253825e01dc1648077079a069406583cb071a0c5c0af8253239e053c59280cd05f61ab4288898d096e1c440d1866d0b1e14fc5d98bbf16a2101c9da425382be01dc1e681a501960e341e58252850f2324143839994fa0d0c29442a1a07e1612130c967021627b2129c31715d616cc4f786ad091216145fa92931875068e5fb84890b09032e1c6812f0196068c15183b7080a1a340af41a38196068c3a640cb834a04bc03b83cb071a)))) (q (q (ReplayFast.packedGroup 6 0x10b49d38fea87a30b3c39f43cd8b9a4592172c1dd0076041c03e806109fa0ccc3c38f3d0f4e1de40db808b0b6a130c25c428d8efa13dc04080db1dc21e1c11f828d05ca2d5c18843cb81a249da1e3c199078b158462043c3804a2b02165c48b07860b2c1688b411b7a374c41f8dfa8787327c33b8c9c87771b1425543b58e56178c97043b193f643ca1d6c3b1075a2f6c1ba8019211e00949db8abe87630ec45ee8063075a009455f8bdb07674edc16243b1875a10845ed43af9c461cc21d6c7f1004a2afc8cc89850e0a27fa1d5c5930c850e9e09482351d510e9638d83ba85930f5c16443a185ee28b21cdcad700dd0e662ea90dc84f71c3c13d811d15190e4e07788308723018404084f51df50e2e0878fab161d09c60b589e704e208d45b7438993d608d450c8b728603049c1804385a07e1baa18cc3190dd90dfe2098f7a86f70d841c5929886c7132c72387ec8273265c8928521075204e21b0c4ed098a3d021afc5e30bc21fa21acc3eb22250d2e3cb87e509f651549354343807201bca0f80e11b310cd610d821d25d90cbe57c8d27065e2bdc0bd8c8a865f349c63e8c80864b2e9c98b831780c625a40e58b968613007424242fb931a12e2179c0c520390bbe6e484fb1ba10b9e13d82cc85c3144c5c642998bda18720e0c9690bda2eaa066c6530382033414c809707810b4e537829115850b368b3837e859316bc72b42bfa85201a215ec5e5028906ce86481b285530a4c3a8424d849a2832116c5e3028907a62ef8145804a05140d9c65906e9051632c806303d21c540a281a703661c54326919b0d261a5c34e88e9056e2d1c1168a070cc508b64e28ac310ca21a411641458366466c1548693028a2f4c20385d7175a4de47928bb9069a3d92154c69316950a8e17b88c2849b0bec52341b3804a06cc32c83d0836706cc11bc65900c506ce0a282370bc2466c34b82a30366432412642a38e5642a497090b3126509365868c5a846f19641ba81450a3e468a0f4c659028d051632c8025049a07a42148145046e4dea0f4c1e9049b4edc05241e9954a0514864937a8367432451d4145945202960128065058a051456482a9058a05140328b59140a02945f982c3231a2f9490885ed0baa2fba052c025057d021e24f82e30d6501960128715014a0afc0d982a30552019411782bd045e051416282a9059a1e7474c82c918a101961518145058a01941668087151e279454c4087810e093462883810472465c4d685a503d2048c169926518cd0b4e86384651376134a126d0a910320e14483919923923c9456d921126b60d3c12642cd943a0e6c51742c9845e05141628b2f0baa38f461a41b3857e0a8c052814505520b1451081b323922c04032c375165a01920d9c2c5028a08bc55189cd17c606cc2ea8ae4857f176c052c715057e0b14154814505460b2436a82cd06ea0e048cf8c211f862cb405242cd870242a48cf8819181d0b2615f82c5028a1ba215fc2c5028a0a8c4fc82bf261e2e7215fc3751f4617c458042a3858a05141548b48827b04f446041458546051415f42c380c62e5a15fc0250e2a0b143958ab1216629743ea81e2857b3f0c0524145828a466a11bc6930e2a1b64012869d145627144348865154a08b68e48407085a08b411b8eb51d4e0ccc27f8924849b13fc93a41458e2a00941628145049a41743758a2b093e143c15f424d828a0aa4162872b07ea09320a2c02505521c540a2905d0dda1bac24f834d0a1e0af415fc4cd0cba436215ecf251549051634982a90e2a0b140a287d5057a1a4c1e142bd804a2aea15ad0c906e90ace0128ab885632b841bd8ad085571b7c85f42a9a1920a8e1628374849b1cac12641cb8cb2072a124c3d704910a6e15884a68513030c33041e7867e079a143c0e91d5509f6226896284e310a44af42618c8a128a127c3c1012e424438580cd038242f2117c2f7286a00742ea90910e164e3485e41cb88d2283a0e3c53d122611020d1c60d1b6504f6027813c82cf14ec2d28b2282bf2b14017414b866210ac1ac413f8e4e253c9bf413d86fe12440628304825f423c00c412b842632b2092c99d094a2622085c5a5218d040602886f6814b1c9c052905081972fa42528c2a814b029409287508193459c444407797f22fa42c98988808303141b1834908aa0c9427286f0806340a400c40258082290402080c9071a00c445b810100ee032c1518289004a057a065c03101920e3402088b7020201dc065815f04e21d32065c0c907c60e34018853701964fca080c03101920e3402088b70c1204043fa85d723390406020812b01920e342a0937f0c1200c43928b5f039604bc7d188e511f901de018804100ee042c064838d006204ac39281010c9a1c3c946857523c901de064804100ee057a097c0c902be0aa414d80310a8e193c1da40c980621d0c0f182ab0191042e6ab8062819348bc0184099827e353a018c0411482042c018804101321c9c20d8cbd045e26f204cc0310bca0104393812f02160e3401880c90546213c04a815f08d604f40a588c501320ca41b0814f91be1d420a5c13d0e4e14ec2ea937f0726232432b82ef208a237c3b2413d8bae0bdc46440c98082042c1c68031027a0f2c06483af0b76505c2eb8286827b053c0d28031034617742eb83e100821c9c0a780310bba06948dc82bf0599) (ReplayFast.packedGroup 6 0x3d43978c971b860cc41dd820d042235c46ac857d1b92100c69d876b0fca20dc83084491b960f3413d84c30835100e0b58b5e8777325c019807b01ae3d521c5cdc5006e035c11582070716325c07b8dc3087e0cc41dd8dcf0ad615bc6e48d5900220fde0b68d49078f009408983c687770e2c64b80f71b8610ac198820700ea33b41fa8dcd0186186c1dd816b02f605d46a48fc11ab10eee03d888f16210e2e103807519da01ec1fa8dcd01ae016c01983631b9e0d0c3c0876b0806206a03ac3f51b9a03b407880ef192e370c6cb842b040e0d8c03a8dce86c715ac2348dc88687186c0bf8f630f0100de1fa8dcd006e0b962798dd4806f0fdc67682e51b9e11d464b80ef1b2e05fc1fa8dcd0c3603c46e1803706c6517201bc3431b8e0fdc67680ef1b2e11d464b83bb07ea37340028035006e35246dc84051b921f3c6ac857f0aee0e2a202c3f719da03bc6cb8475192e0b946e783bb01ae15f46ac82051dc90d0e1728dcf08ea325c1fb8ced01de365c0bf83f51b9a186c0788dc306861dd440089db1ba90fde23a8c9705ca373c1dd83f51b9a11ec6e383f702ee4a1420243f78826031c1dd80c507ee365c3978dc308ea325c1fa84951b9911ee20980c7077603141fb8d970e5e370c23a8c9707ea373423d84959a761dd44008fa71ba912162768dca88f7104c06383bb018a0fdc6cb872f08ea325c1728dcf07ea37340bb817d1a92043c2bf85771f562c3c20d441387760fd46e684c71b96132c90e8dc687ef11d464b803305ca373c1dd83f51b9a186c3c0817f0eda1dc43ba87790f5e20046528d710826371c1fb84c3098e11ea1fbc3f51b9a035c061925f011614546a484ed07ed104e23a8c9705ca373c01987810eea20043b6877907ea373430d83bb0186132c5b2836124be104a23ac0f71b860fd46e68dd308d71b84242446181da33b407a8d9724be352406b80c3011611d40eb81db0b6a11762948d7085cb0fd46e680d708c237242358ced08ba03dc6e182e51b8e132c6e986e10906202a242c6ef0759120e722909e85cb117407a8d9701ee370c2358ced07ea37342308dc90776035c063804d0906130c2638dcb08a60f342408d710ac2080c6a482e51ba9120e22e80f71b8611ac67683f51b9a11846e484ef01ae120c6dc8ef70efe20041b18516890711741dd804d0ada159c7d5870f0cce4ae4800445d88d633b41fa8dcd08c2372427783bb018e031464b84831b2e1cbc6e1848508b9106e6e18db908363cdc77b448588d6325c676844709860eec2358ced07ea37342638dcb0996371c22983cd1ae2031c06284611b92120c6cb872f1b8613bc030856f1ab2082c8f78dd48907325c1fa84691b9911ee98e8dca88eb035c061925f01163774209446b87ea37341dd84611b9203b464b80ef1b2e11a62b787cf1ab1118e3f2909e88c315ac1dd445d87ea373406b8dd31a521b8489043bb877610461fa8dcd1ba218646cb80f501f60b7a1ddcdd10822372422e818919d90d8e3708dd2858f01ac11580c30ede34ec143c16b058d062603083f51b9a13c406b8dd508c2370c07d8d970312372c22784c70a2a3b443fd87f908c61fcc1dd41899baa11846e180fb1b2e01841fa8dcd050e0d8c79c87fb0fee118c40786cd03110d8e2308dc301f6365c10483f51b9a13c406b80c70d7e1b041b18dc708c61fec40885150bf6130c2da91f288c73be4a3a42879b2e375403d83f51b9a0a1c36d8dd288c301ec03083f51b9a13c406b80c306661b7c4ed82870ff61fdc6cb876f10363b4c07a82131ae2325c6ac8d3b022e1e2222ec0f101da0b7a20dcc97290a36e2208c41b082233b407884428823374420d8411192e03dc221c4551b8510461fa8dcd09e210446e180fb0885104620887fb088f1dbc69444438886372c05c83f51b9a13c406b84470ed61dd4407880115e1111e6cb803300d6111a221c3f51b9a13c422187fb0ede11546e180f101f603dc6768d97192e00cc223cd3b0f02111a22ac3331ba9110e1fa8dcd01ae14542638ced01e2110c6e1441b87ea37346e884f100e233b407680f101de370c2218c971b2e0fd46e680d7083605fc223c9c70ae6373a20dc05b0ff61fdc3b7806d000601ba208c3f508863732038c3f51b9a374427880d700f601c46ac805d04261042038c3f51b9a374427880d7018e031420d8d9701ea525c64b8dc3006601c43ba8801088751ec6e9443182fa352220dcdd1041201ec1fa8dcd09e2035c20d8411903649343fb85b50a2a130c2638410883708ac1fa88af0ae618da209cd4907ef0fdc6e544118b16372a204c1df1dbe3bfa202c57d1b910fde0eb81db1ae2044493e43f581fe31321f1c56f138d0e261f68dc0865315bc6ac42c79b2e325c4e381791f823522138c71f263640543a9426b866a09aa090c55312da27cc0948ab2817b362c3b9801b1f16048204ac2a70ce20ca423d92f70e1627c4847829f0bca38ec6ab83070cb2177404a84e109ce0c9c46083e31f0e00940aa8267160e09c41fa82c7017a0e244b2427182aa099c36b80bd04e2111a1fac2e327d205541338949125202f669a8d431a6e02f464043e3854e19c4273832705c6423c97b870313e2179471d8d57004a0b145448bd107c64fa455e934518550f8e6178b0b261e28e2194c36b09ce0ca21f0c2e307f63a5a1efcf110516)) (q (ReplayFast.packedGroup 6 0x1246dc8d491ba61974265803f05ca023c3da87df008a00f4239408f8996037c0198d9702d61dec3fd8b650a2a075c0ee8613050235c2046c16b00023e1a01ec017025a0a5a019c03d1ab205b46a48033192e00040ba8d631b9d022623187da80eb132c401403d82d62d7c0198c9702d600f46a4817b1b9e3524000807104563f1c03c802503fe374c6dc856f1b8e197402185731b920bbc225900b0aa63bca038c04d18120b4437d403d82d600cc64b80011ead00ce115806b02fe271c6e78573006500de0128154806701ac115817f1b9e0f8c1778dc902f235244e3810f01c205ac01283c51b8e00e4833900a800b01ec17e83071baa022419f8efc8003030c03a800119da03b4143800119da03b464b805b01e2370c0028dd100ea365c10483f51b9a186403884f1006e035c061803d1b8200cc1838f4b02961dac3b887751b8a1ebc4008359048a3ce46b883511da500f602d820909e20cb43b78f4a8067000467680ed192e016c0788dc3000a374403a8d9704120fd46e6861909e200dc38587070e1a035c062828505fa19941f48d711b8a01f421592f8800300146e880751b2e0fd46e6861909e2035c03d84130a2a1fe43fb87fd0ef21ebc04682430116000401e803300da36e464b82d11b860d3c047408d811a352403a8d9700e2030c0eb81db08b902361fa8dcd000a374403a8d970c3213c406b803b03be095c6e3808d1306022a046c07107ea373406384c3098e47cc6e54075800a374401b80c7018603142bd80fb19da370c05c8d4901ee1e940468307061601d46e08d71041e0a1417e81dd020e3f42046c0f70ef6030c06280c70af633b407a8c97006601c41fa8dcd01ae412c785808d1b8e372c26191f281ef02e46a480c3018a031c2bd8ced01ea325c0028dd10ede34ec0b7817d1ab2373c2b98dc90822062205cc071000a37442608d71041e030c06280c70af633b403d80f5192e00cc07d8dc307ea37340028dd109e211545aa40718b6a01c405c8d7101ee33b40ed81dd1b2e352407a80fb0232015416b4119806e16d403880b91ae203dc67681dd1a92044c2ea827a81ef001401b870d0b6a02e42eb85d50ba235c403881d701de365c0ec8d490226013c9e7946507520e3449b838f096e04f205cc07103ae0fd46e680051ba213c401b80c3023a277c0e68dc507de08546e080b919da03b407880ef192e370c6cb8e170c3210ac3d78287154d02e601b807103ae277c6e2811d018607341f78dc1000a374410a83f51b9a13c406b80b91b8603ec07b8d97192e016c163948a817300dc03881d7023a030c0e683ef1b8201fc4ef8dc5066e00146e8821507ea373406b80b9192e03d46cb861904a210ac0ef82451a9205ac024815081730fd46e680051ba213c4019949a80e301c4002841080e3055c67680051ba2046405c80710312372208cc3f51b9a00146e884f102ae33b408c8d9701ea325c2fc8447102104660ab8ced07ea37340028dd109e200dc06b80c30456186410481191ab2095c6e385f9102220543cd87b11dfe09046a489c702ea0f1c6e742578996260c5b24251800a374410483f51b9a186427887a9101e17ec3a28dd482af0fd46e680051ba213c401b80d7018603bc6cb861902ae046608c820902d217e40b588150f6209020abc3f51b9a00146e880ef1b2e186407680d71ab2271c3e687ad0ede055a0e4c7c31ae101d601b870b0e0e1c34062830706160942002c03707ea373403a8dc70392095c64b941f0ed61dc43ba87e50f2e1f643d78801213e37242b5857d1b9e35640028fbf1b8a35c4a108211023a352412d8d97098216d42e692991b95096e30d8f9d06c2075c96b8dca84af01d46e383f51b9a03dc07680f504ae370c6768d971b9201ec265857d1ab2017410286c71ba907260e480f51b2e095c6e4856b0afa373c0ba8d5884af01d46e380ed19da00fc1fa8dcd0996427c3f387f30ef211820e4c0751b8e0fd46e68c9704ae07246e442578ad615f40bb42518cca37020abcf4b192d01d61fa8dcd05ca00dc1fa8dcd018601d412d8dcf0ad615bc6e48d5902ae09dc64b83631e56365c732862b1f7e35c44ef83eb06b2094412b860915d909de0ab8dc901ae03dc07a8dc31b2e081422a801082af00dc0ab80f507ee365a0abc16b006e030c0628c9707c605bc6a4811300ae15840a9815704ae0e3420e425b80ea163c13b8c9704b605fc0bb817d1b2e09fe76b8d4884ef163c01b87070e1a0fd46e680f701ea01346e18d970c3609dc2c48451114e2b8c75b86730e8209fc6ea427781ea365c0768ced01ee370c02680370e0e1c341fa8dcd023215f44398dc9030635240ef803b2432372c22989a3196a0a143db832114c6177c4dc425b8b1e01d401b83f51b9a030c64b825b1b2e186c13b8d59023215f48278dc900ae3cac3d787dd0b32152c1a182031ae20fac8f88358868736bc13dc1d702b300940ac42778b1e096c6cb80051cca09763b88f4a800b163c12d8d97040a00dc1fa8dcd01ae20a47df80051ae2445c214834284b700dc06380c3018a15ec6768d3b0ed61f943cb825b1ab23efc6b889df07d60d6412b860926cd096e01b870b07ea373406381190afa40bc6e4825d04b6094441b90610bfa1cdc2248dcb07d24adc13b4075806e1c2c383870d07ea373406380c51b8a01d4676838b1b2e) (q (ReplayFast.packedGroup 6 0x18546768dd103ee51a410e81a504d10026261811301ee372402b8045000a0004830848d1b96112400490df13462c640378ced0c961db403487791ae2022c7df81d71c9a35620a6c4ef12a21fec77c876f091a00243c0414b800a052627184d519da00cc6e5414381ee37240228005000234e42298dcb0066418467687eb095e1fa40f887af1b2e075c6b88d4d040637446d78a751b9904fe02b80011f0e01140128dcf0246460408ad19525c1044e07b8dc9008a001408a810f02223a141848d591ae2130c1058fbf0f3e1e6c73288010f5a044c6e788c70b0a04fc2c485e90e46270408c8c971cd6365c4a88dcd09c633b40ed80db242208fa08cc771000a3cac69d8dcd09c633b2089c10f1ab204446b880051f7e1e643bc80451d0a130c18480f71b92044c2d98e4f0332365c64b80e10f9e3734271904719d9044e00085ab0e463d5c4cb866705b903de02b80451f66114424084c301ee35c408c812d0052040c089810f1ab2050c3228af48287082c2288005091212745718b891b96034c2758dd11f7e16dc3cc87a30fe606ec25683db060a4712096c02528c10466022805708a2368a07bc04500ae3ecc0888a8108a212042f280571f6600946184069822207ac97481a5186101162b18119192e01146e680691b9e03dc6ac854b000a371c2ea941f0ed61e5c0a1861b0259050e00292e5283d04660228dcd00d2373c7358d970c3601240008f870286374c08c82d10e7e2efc0a2812f176d04666e98dcd08d6370a07bc0691b9e01146e680f71b9215f46e88615000a25c40c18c9700d2373c0228dcd01ee37242a580050afa374430a89710b3206043ee825d1b2d03de0348dcf008a373407b81190a7601a46e780451b9a122c0008d590b121c9c0a58c971cd601247c38d970292186c40e8ab7178210341c083a48297001479587cf1cca04b66cb8fbf098235c208cc0691b9e01146e684ef0916001400081191ab21614305860701aa0cac40e8d971cd6325c07287851bbe08446b88dc503d6056c20792e8823301a46e780451b9a03de07b861b01f73b5c6cb40f780d2373c0228dcd0a9600144b8859903061f747958c9681db427c01f84cb057d01a60228dcd00d2130c2d185a501d901a62d280451b9a15846e3854b000a00044b88f57192e00e4a0f876b0eda1e5c3d9806908da11cc6e480150cb2018c2b5897d0ae637442f981611ab103b62b08dc70b1e048c0028001099633b4248814d127a48d44bd4045800a00042f080451b8e03b46e5844d1fda149c53a8dd10baa03dc2d28cbd174103de6e88dc90a9600146e786d32702365a07ad0611b9103b62f080010559035e36c869d1b92000406a832b1baa2d0427e921e80ef50ac2cd40458bc200047f6856100ae250c1798a9104ea374c39f868b168200645e84033889e13d490d8d3a800b00cc6cb8045192e00146e7817702fa09fa002c045192e00cc6cb800102d600146e6863500ee099410c8d5902de352413381a503f101de0198d97000a37340b580c0808b00146e680331b2e05ac00080451f8e01dc060c635018101de31a826504ce250c4ea9321246101160028dcd0066365c31980051b9a05ac02292db1a9101166e780051b9a05ac71c8dc70066365c00081711ab2086472a8cc50bc617940228dcb15221404295853d0dd901166e7804519da05ac2648aaf0e7e01da022c0331b2e07ec0028dcd0066365c0b580011f22325c06b82650c6a373c0bb817d008a352206bcf91192e016c0028dcd196e371c0198d9702d6080410b821d043608646b88dd11b8a356403e816f1a92408c2578dc30986136407183311b96113427b87830c0100160198d9702d6000400280d701da325c82c87670bba20b41b5826681db035c00280331b2e05ac00080ed04ca18c42ee8dcf092210c2076c0d7000a00cc6cb816b043608640768d5904ce05bc2208eeb1a9103b6002816b00f200cc6cb82191ab2001464b816f1a92177425740d7800a00cc047c1fb1b2d011602781f7204a069473a403d8c060b7a002c16b007a371c0028d59008a034406b8c9702ee05bc6a480570ac2023c2288b191cda12742b486450872265c1e2408f99da00cc6cb8045043a37440028d590436371402e80df00f6023c6e940d7807a371c0b580b98002449a022c0051ab200cc6cb80451b9e05dc0b88c971cd63522047cdd516821b6c0f34045807a371c0028d590066365c0b5800100e2325c0b78d49209200040b580331b2e00f46e38045000a35640388c9702de35240478561017242dc01b40b9808a00cc6cb80051ab200040b5803d1b8e01c464b816f1a92023c87c8264811f10ec13185df143d00160198d97043205ac00081691f8200746a480050ae6373c0be8f87192d001667680331b2e08640b58fc11a9200ec5af8d7103ba011417280df1b92018400292191b9500160198d97043205ac7e08d4900762d7c6b881dd02d2040c015801d005200040478dc5041a3cec6e0834110ce0012047c3450876180c11887270551023608783c48097037ca2d808a808b05ac00086fa807b33b401e8045069a325c02d84cb007e037c0198d9702d60b9422d91fb0eda1dd43b786130ef220045b288270a2e075c18386d91ed226841008dc5291621dc1884045807a325c6e18ced088e132c3fd92d91ba900f6676808d0096) (ReplayFast.packedGroup 6 0x372427780091a9200040268f870902130c0ad8dcf0022061c6cb925f1e6a2542008cdc9001200140008d590b0a48b40d4850905260cac0088ddf042235c46e28c830f161aba0adc0091a920014729818f1b2e356492f820500ae1dda0acc4db0912114c28391590c9a0e642c54139801235240ee81070ed61db43d08779036e00246a481dd0002083c1068dd11b8a14243c586030271054e2f2933e82a3356409ac20500123524082805d03be036c01d8081000a000477f84090f321e6c73286130ef23b3c3d6925f026e04d426184c90a96371c026848114ea11246e8828d0ec505260048d4909b20524676877b0efa1de403d80db0f221e6c3d781511ae2054c2b9815682a3036c0048d4903be0544002925d0a963efc6ac818f0505054e0048d4902a615bc0abceff1ab1054e6e480610012352400280011ba20bbc1048f3d24da0cac6ac821f1521054600286130c5209041048dd0829b002475f8d4882971404000924e825b00246a481d9020e00146e7812d1fbe325c0a08dc6829300246a484c309b2497c676414380022a4428080091a921e947cc81431b861d841a283dc828700246a4810704061e940db85b500022a446ea8005022237141a481431b92116473c911b0c9a40fa0a1c20300fa018427e818c8283114c0269268825b00246a482030f96373407086851b8e38dc2da87c28227080c0048d49020e35640898c9701c232cc34287a51b8e06dc08ac5b51c6d044e11580090b1e06a46ac8d49020e001471c8dc71fbe3fd43c6411181ce3dd2087c105248a49aa07dd0a7130e3f7a02ad0b11ab1013e6b881070b6e06da024c04d246d00fe26184c70902014c67640398a3200de36d8dd4804f507c7a883608013002409681511b8e00fc6e480271ab200dc6e685db254a325c0a084f1022500de01f8dc90a06009c6ac810f025a002401c8e6d0bb615e49528036807304b400485db029900de58782dc804f00040048027025a052c01c402782ba04b400480271ae200dc0278049192d013e6cb81511b8e05246e7812d0012184c002800100d601140d687710f5e3294676804f1f2900de0138d710292373c09680090c2600147df879f1cca20343b885990a96015464b8193006d01560968009000a000469d8039828633b2013c1511b8e04b40888dd1004e130482685d501f6064c64b80391b9a13c40a040398c660022013c1111ba205246e7815d02a2371c09680090c2600146cb8049192e06b401c8045004e1dc43ee85990a9603ec0a981d30bae015405240498092176c0ac411182ba0524096800904464b5c0ad85291b96176c2da80fb022206b40248158822305446e380090c2618b40c98dcd06f6325a07dc15502a60154731404580721e0201fc0090bb600fc2ee8008807f01146e584f5000204b42488ced02a2371c264803f089605246e780090c26001480587e70fd61ecc3ee846f028a1672022c001025a124467680451b9a122c0048613000a03ec6ac811105de18b46cb8115280235c208ac9d9194903ee0a88dc7025a00149528c971a761dac3f290a71ba2284c07d4111825a05246e781511b8e0024309800520161fac73287dd1f7e16746b880a502220452022c1511b8e04b4004861309de011406f84830a29054600485dd0ac604b40128994829b009456f414b821e35640888d710416040c0048613000a05843cd8e650f5a1dc46528d971cd634ec64b4149801204b42d485db006d050e2ee8490828304b40048613000a0114a0f8f511e8104fe26184dd090a145209ccdc11392370a07dcd710012184c0028d3b0ee21ebc65280fa825b177c00441199a7603648194115804a4ad2089c57d1ba1043619580d480af1f943cb848d002a0582022c0010986132c2488cec8013011402b80091b2e065414140f789ae149a004c057000a002408681a5022616ac07b4113838a2482086c00900ae03dc02285ab02a9002600080571ac6325c0048dc7000a075c0868dcd03fa40d4676410d80ae10dc64b80e103fa00246e38057086e325c01c81d7000a33b4086808b0ef61dbc7a2410d8002130c264894305e62a446e540f780ae163c0048dc7008a00142d98e4f033206146cb8c971ab2038401c80f70db201bc08a876b0eea1e5c40088291f7e044c0868d71023207cc0a28ba515824c345004119828206940a28b51177e4b7c500411580720384002800100de1dac3b687750fca1e5c3d988011052005423784c3022637347f68a751b920bbc805411386c63ce46e840f78012371c02b80450b66066464b80391c9e365c07081851ab2163c091800500de1dac3b687970f6620a400a810d01ee19642aa847081ef00941ba8069a32a2b0202bc123008a50ec6e780250229009e30b91330f01002608980f71b920114000806900ae325c004847f023206542d581851b2e35643e78dcd0a4a149c65e802702590466022800100d2015c0048d3908ae11fc0898b93188216cc3918139094d015e0cc8070801303dc6e48005192e00240a48dcc801301a407b8dc9000a00246cb83630f9e37446ac8619030a25c2004c00501ee37247958e6501ca13bc034811300ae01140ca800902a61fbc0fb87751a7633b2034c11301ee372402280050002373c09f8c970286130c08c8e6502963734277814d01ca365c0048ef90fde1fec3ba85151a76))))) (q (q (q (ReplayFast.packedGroup 6 0x246a4800503ae416426184dd1b8e010c2a880a90a2a1fec3ef880908e605142cf40a9817a37346e7806719da075c24f810f20b213746e380091a92010c26187670c2a13c40d880050152029c07480eb1b2e370c0b7831b1e1235646e08db904e604ac29785c0821f325c0728022817b171c05e40fd808e312417a802e81ef185c0048d49000a112422984591b8e37242a880ae817b00040338ced017a374426c85011b9e00246a48005112e47d42c584b903da371c6e484491b2e154436940bd89b2173411183cd055e00ac010865303aa424405040679b9e00246a48005000200ec05e8d9701b6077c0b4804b1ba2140407b8d710b9a088c71b8a911b8e15440338d59020a17ac6b6861309864a4c39387d280cf17342808153197212f417c806681ef02f46cb81691ba200246a481df0096373c08382030226089c07687910f8e04b46e387ab1c6e1e8c34740ed8f5a050a05ecdcf0012352400280ed192e036469d80bd1ae207743428139009604546e340bd81da325c0028dcf017a372469d87710fba1db43d9876b0fca127c0ae8dd1001235242e680f71c6e371c2a8844b1fb6166c96e854881ef127c076815d1ba2173464b8dcf017a372410e850901b2373402581d71c4e284c73081711ab102f624f80ed02ba374410e80010526142464b8dcf0012116407b8d710b9a091c07e804b03ae389c0e781d11426007408e82f903561aa405e40fd8c5a4a4c2be81ab082a03f207bc0d9001235240ee868502b2371a076c0ed01ee03b40048d490096075c0ee8d71042e05bc22c85071cda043c96b8df9039d043e22c85071cda1224014801d023e04742c38b91048d03b60768dc70282043a076cdc91b9e05dc6ac80091a92154407681751ba505de6e780091a92001400081871f0e01346e390c7289d05d66e480091a9208ac002817502ee2d047ed41778aa21fac3ee86210b3105d66608e67214d043e6e48dcf001235240028dcd0096037c0eb81dd1ae205bc6ac817102ea374430a810e82eb173428490551cc105c60048d49000a184c08786271ba1043e08284ef04260d2c780810f0fee201428c934d0b3905be10b8e55022e4dba0b4c49f02ba00246a4803b1b9e001400080db0412077c30b90030096090426181410f5a371c77c90a713d2372207bc00113d2135407b848882bb325c06c802281ef00246a48dcf1b8e15442f085dd1f42474ca0982bd1749037600084d913d1022e22c85072979008e6e78dcb0012352464b8035000a008c6e6861509e201bca2e876b0ee21f7406b808b01b9035e3f286151b9600142838dc91baa1b6ca3a867d0e621672045cdcf0046373430a8c9709e200140048d49006a01bc3ba88010a2a130c3b58797198235643b887dd00b600048f985b50baa035c06a832b1da635c408b847f28222a3404540d78012352410c821f0392365a011c0010a0203dc2878dcf0012352464b8035000a184c06b84c309b213542f0851f19da371c2a8806f075a45e44b6876d0ee21a8c3d987dd168611cc2cf83550045035e3098dcf0012352464b8035000a01bc3b887dd01ae037688c8dc681af38dc41285d521ba191c23f409181ae02446e940d79b720c3c6e18083061a375402580050002035c28f82dd0bb60134622847e81af0d0418383ad067a0df401285df0496248485c825f17da27f49ed86b9140502460048d49007600546dc8dd501ae370c0418091061a0d041838db901ba0c1c012824b211e09e2048c0091a9200ec00a8db91baa035c6e1809106de0d9c0ae89b9067203746e04091809600246a4803b002a36e46ea80d71b86000456c8525067a37245a084c31b964b44835809082bb012c6dc80091a9200ec1b78367137203746e089790cb2423c7bb882523890376180908f12f1035e18783330dba037200ac015192e0b446e18dd500b31b7437683ac802b012c0048d490076001403581191a76296c261876b0eda1f947678f1b00b200246a48005120a375406b8fb51b924424224801524c2519a06bcdd50cce24fc4128dcb01ae37244748e3e81af113c884404b8096373401bcdd3006e0eb2045c2c50b3901d622992670b1501c630a85988097373406f80091a9200ec00280711b9e012c6e3855116ca01d43bd80150385012e36c8dcd0012352401d808b1b96131c276804a8117056404540b98afa06a2045cdcd0db201c46e78dc909de00246a4803b0096131c6e5845301ae365c002808b1ba2161430a945d192e061c05c408b8db2373c6e484ef0012352401d804b098e372c22980d71b2e130c2848e7f043a022a06bc4ef0012352401d804b098e372c26180df000a186c71287fd0f5e090465282091ae20f346e8408b81ae374a038c6d91b9a037c0048d49007600040ae816f1b9205a46e38e5300e200446cb818f1b9635642638eff20c6022a0b4c4ef02d105be06f80091a9200ec002856b0ae637446ac8055020a1e643bc8ecf16ca022c09b8dc70986152c0268fe682d3132c025415d9b9a00246a4803b000a325c81a8dc70232131c0088dca80ab00246a480050ae601520adc4dd00021fa42f1800100a6137422984870fd21ee42ec895d032100460ac80111b9a13540a540118002056c64b80110b4a01c20adcdc909de00140048d490076037c037876b0fca124c5a08dd28023437c67680df08a6) (ReplayFast.packedGroup 6 0x2c6e3801319da00ec06d81df004601ac64b8e39035215f46e48061089e123c83782cb0f5204446e1406b80b601aa036ccb709c6177c7f6401380b2371419f8207002e373c0088dcb010200246a48013192e016c01a80e100d73aec3c040138016371c02c8dc5067e005c6e78dd10456002400080131b9201840358dcd0a0a138c312852680d7081c0088dcb0102001400080e90c363a947f1880103ae04fc3f440138afa2dc2005c0591b8a0cfc10380171b9e00446e58081001235240028551008a325c009805d001635640338ced00d6130c82c85e3114901ae0088dcb089a00246a48043000a11b43ed87e10fb21e4c25481370b6a075c0ec933f1ae1019e2648d6c8027005c6e780591b8a374400980e901b637346af8cec802700446e58081040e0cfc0228c97089a00246a485510086001477d8f3d20de1e443ef8f070f5211b426184c919da011c82c8c4903ae0c1c0888fdf1b86004c8a882b91b81011602d80e11d76011202ccdd51ba2019c2ab8dc300b2374a00ac0151ba5019e00b8dcf0022372c0048d49000a00046e6802301d2186c6768dd500ce325c01a80270f0251746e3876b0eea1b7c02987c51002370c09f80a122a204041838dc11b7209cc15c40678022372c6e88dcd01d2005c6e7861b00ce3724227806b1baa01b41658dd325a21b6c77c87fb1c4901b600b802319da37446e680e91b9e186c0338dc900c2011c0008dd50022372c0408dc30f820d72033c0011baa08a40088dcb0a16019c06a867506560d146e08dc313b61b7c3ff827d1026371c36884512009019e0088001045219d48e24017802e3742011c0091a92077c02540178ad637240088dcb001235242b7906100ea3562008c06719da008c6cb80091a92077c02580111b8e010c00b80050296130c0a48119192d019e26f80671b9a008c6cb80111b8e005c0048d4900da15ac2b78dc91ab213bc80580759cce3bfa036c0231b2e019c6e680e90022371c0028dd10412186403a824103ae416464b941f00da1daa03ac06d0f51019e0a580168047005c0118ced00ce140426c8a2680cf019c6e64071819e373464b80e500b6000401e8dc504220b7c172876129163702033c0111b8e005c002806d0ed6507c64b819f00cd01b60088dc7002e1f943cb909f1b9215ac02a8dd080cf008c03c8cec804700446e3801700123524011819f011637240338dcd0096037c265909f09de075c0ee8ef91ae21fec64a828080cf067c2808635144e01462f082828047020c0088dc7002e001464b80d9004615ac6e880551cca1dc47a24023992e00446e38017001235240028dc907361dac3f28797201602ec177926d06510076935879f0fde402a008c01702b60044676401780ce33b40118047003a005c6e384dd00e9005e03681d7003a116428380171ae201446e8820f00123524083806719da373c00285511fbe1e343ca87a1101a06dc2da84b909b201c46e6406d80ce33b4011804700a2374400b8d711b9e00246a480050002027c26c84dd1b9a371c30a85510b32185427880470002027c26180091a92041c0028807100a202476787970ff63f7c660851503b235640758d971cb6370a00ec06719da008c0238dcf001235240008dc900da027c26184d909ba373400e8dc680db01446e88dcf1b9200246a480171ae2041c0338ced000a075c07d815b1b8d008e0288dd100ce33b46e7849f192e008c08780e301c237346e18d9709b203740808dc903f600246a48005196e02946e3855100ee429a028c05100ce137c67640518a1200246a480171ae2041c0338ced1b9e0014000806d1b8e014405180a11892075c0108c971fbe1a1425c878d015616d47fc4051801235240368dc70086142400b8d71020e01f40338ced000a000418380890042011c02884b91cfe325c6dc85b50d3a016c3e18d9705260cac1788dc104e60bac3e4876f0ebe507c2258dcd01ba3722044c06d1b8e019c6768001013e075c04780091a92373c00b8d71020e00147ef879104061a646e680ed044e044a036c06702b633b200ec08911d9005e0338ced000202f46e6806d1ba214242e6822301aa0cac00b81d725ae074400e802b023a027c04e8c83211a130c18383451baa370c27982aa802f02f46e68dcf00ce33b40368dd10a1217348fa8dc7001235242a880430446000406a8005015235640828fdf0f1a1e543e287e50fc6427c6e4858b048e130c2368017015e3a240f68d970c3627d2057c69d06560f6c17c82ed1b8102a60368dd100ce33b40048a13022e07b4827806719da01b46e88a1303da365c2e68cb9022e14248fa8dc70446000406a80bd1b9a373c02380a9098602bc64182f9164902be0048d490aa2010c224845908da37243ef87fb12a102a60338ced1b9e02f46e6806d1ba2284c0f68d970c36173428491f51b8e00246a48551000a45944a28449015e3722036c0bd1b9a019c6768dcf093e00246a480050c2a043c054811503da365c10480f701d209043d687a90f621e6c40488011982356410f811700da371c26e8f3901ae03f425d406d81d21854002820904821ec440087ad10121e443d4849f0012352400087c71e72002c00680d7021a01b208ac0a900ce33b424f80bd1b9a043c6e780091a92416426e8dc70bc215444f940a980ce33b424f80bd1b9a043c6e7861509e2)) (q (ReplayFast.packedGroup 6 0x374c39f801d19da132423687db0fc21e5c3c98cc124ba37446b8821d202e39240e385c4803b416401285e1174a00648148145184d005e0048d491b9e371c2a880111b96113402180130016365c002800103ae005c0c382551ab23fb408284c3026e1e543f1846c802f00242f18d491b9e371c2a880111b96001403c8ced099217944bf40138016365c0088dcb001235240028dc909ea004c00b81d7003a008c0c38e391b8e009c6e7900b0fce3b3c7ef81031f25009e0c380c08047325c0048d49006a00446e58dc9000a3dc200ec0170016365c0eb804b03f633b200bc0131b92002c6cb80111b9600246a48005003a373400b8e55192e00d40729138802f00746e68dc90022372c30980171e0633b406f84c7284d005e00e8dcd0022372c6e484f5002e325a00ec00b1b2e18cc0058d97002608640088dcb1b92113c0048d49000a000472a8265192e062c01a8dcf006633b483086bb196e1fac3d98dc70fba23b42a884c30b3620c403240178016365c0088dcb00123524002803501ca009c0378dc70eea200428a84c3098e32ac676401583da33b2009c0131ab200446e58dc920c200246a481050022372c22784f5000a1f9c3f587f31cca12ac9358fbf28421a746e88d711b8a471420c8f2307da1d3c0644013801235246ac80111b96372427a80050986004c6e680151b8e13246768017192e010c80587eb0fde39943ba868724d9005e0048d49020a00446e584f50016365c002804720b232a472881d71ae2373c1058fdf00ae1e3200acd59002637342618dc90016365c000801519da005c64b8e530b0a18b453a40178022372c0028032802b35640098dcd0016365c0fd8cb68027130c0048d49020a00446e58dc9089e01840058d970102001400084c7098a33b46e380530f7232a46b8820b002603ac6e1831b063e37046dc8e6904e63fc2009c20b1b9200446e580130f360e446ea83330672370c18d8dc08027082c0048d49000a49b2005c013004633b40058dcd0c3217a4115801500ba016c6ac8c9700f2063c31b88ae802b002c0098dcd0c3203a40088dcb09ee082404080091a92001400b8efb1e7a3f8c78381d703b235c400e8013002a371c6e680e90022372c00584f7041202040048d49000a114401d920d1ab100ee0008013004633b400a8dc700a602741838117267e415c0178a8707b60fb413782e91b81005e6ea8333002e370a00ecdc90022372c2278ef9002620dc6e640178026008c67680151b8e014c19c8dc109ce454200ac013004633b40058dcd0c3200446e584f7041200246a48005089a13140138c97004a010c07485150ff61ff43ef87af08da090409881d71e062ada009c0170026371c00580111b9600246a4801519da132492f877b0ef21e6c01d80551b91005600a801d1b91005600b80150022372c0098dc7089a00246a48043001613dc1048081000a0004281857300aa35643cc8e6500ba04143f987870ec649d40708dc3192e013c02383671da9007600a800b041200446e5801d0f820e4201dc0150022372c00584f7041202040308f3d003b005c0098dc70022372c00584f70012352400280db01c233b464b92a71ab2041400e4017802a00446e580131b8e002c27b8209010200246a48dcf0aa2011464b80171ae201642da803b043e045c99f85e30016373c30b936f173501666e78059100a00246a4800b0026371c2a88617000a166202cc0111b96002c407869a802f041c0ec85b70f8e496c65f4015815a00246a480131b8e010c0088dcb000a005c6ac8015192e01642b991391b9101666e3800b045600246a480051b9e06bc30b855112e2176c4b64015802e35640048d4900b2041c6b880151972176482b405980b2370419c8dd480b3005c6ac84551b860cac0098dc7001600446e580091a9200146ea833f1b8a08944158dc900b203ec6e792a719da13246e9925f20d6317a02cc0091a92075c0ef942f19d9005e05b832b0022372c0098dc7089a00246a48043001613dc1048081000a041477f8ff10f321fcc00b8c97026a33b4221804f808e09bc0088dcb05a236e41398dc10636454417f84c30d3a12aa00bce650ee2053200acdd5067e0ce41c48dc48027004c6e780151ae2005c10f804f28e2325a027c0111b96002c0048d49000a000402d803501c201bc3b587e502360cac06a850301e9005e0048d49000a356400b8c97006a03847214017802a35c40088dcb02a233b40fa8cb6802b004c6e7800b0022372c0048d490b6e1f0c65f8c970f4a38e43cd818f02ad004e009800b0412001430b80150482036c0738ced1b8632dc2718eed06de177c29240158026002c10480111b9600246a487ab0f46013c3d58779002a32dc00084e30012352400582090026185c00b8c971dda0f2c026858f191a08ac71c81a9022e00446e982d91b6645442818b25238a4ebc5a08bcc802b004c67680150012352477080130121005e01a87811e2a3e72009c0091a92075c0ef8cb719d9002e0088dcb001235246e880171b9e002c27a8dc90026325c01a87810ed61e5c2be8156802708ac6e880170022372c00584f51b9213b46e680090026371c2be803b801235246e78551045600446e580051ab206a4082807900ce33b2009c0b91c71002e6ea80591b8a081c00b8dcf1ba208ac0088dcb010200246a48005067e) (q (ReplayFast.packedGroup 6 0xeb4012893d052234cc4984017802e00cc4bd8043006e1a5c031842112f9010e9db8033058a25ea019c04307a64aec4ba8045126200cc1b583b1006d011602192bb12ea069449e801912ee0f540dc803680872564021897d008a491c4ba404592b2009449e804312fa011401b90b312623c941a6801912ee01249db9286809319cc4ac8025127a010c4be84071e4a0e0400c895321b2266440b83a4808b00640dc89768087009449e801912ee06e40314019803201244be80431bd60eb2021c04912fa011400c80430d6e246c4ba4043804a24f49db8019008a01244be871f0096010c4988d57053e109a021c025127a0064022804912fa479c2c780430bca19c44f8892108ca4bc44b640438032010c4ac91230db20ffc373404b8096010c4ac8019009225f438f939f0ea5012e00c804912fa35740218959069a0d5416d893100f24c9a024c04312b2012c0248045008625649ad86c30dda25d4167922e80930114012893d00321ce43818bfa808b0064031803712fa011402483d3257628dc4ba83ad0e321a44396404980c625f44ac8049009722cc1d640499a66011601b8025127a42cc4984043a42e006600b869d12f6006402183af05160b12021c69d00c622a44be4035880e3c942178357006901061e4893c80774364145803a807f2d441aa8a6c807704bc3984039a812423a01bc037007e2e7401c8b49034a2ae41c0839f130a309c34f89728073010402181d70072184c4b484070e3600ec532803f173a22d445c91c9085a1d24104834f06a613fc01285831fc5010e01f8b9d13f24c3c1594041a42225a201fc969007e2d2420388e1006d00fe0d28ab90bc2178c4fc919921b225cc1458249014a2f2201ec5df05460104846403b9a6600de01d8037007a175401b403d8382068201bc0371692069455c8b9d06ea2f24967898512e500ee01d80371692069455c89f906ea2f248cc88aa807700ec5db803716920dd45e4803d07f60f4c85b403d9d3e25a201dc03716920dd45e483ad0bca0b8430e803b0bc62e7201dc593115500de01b8039976e25a4012803913f248442ec81c080732ae44b481d7242246540e085d5184d00de1ba9123179100d61c0935b2422436474384ff0412489a00dce3b054e178c00d403386d62ce4153910e804f1c847c194588047292404388dc803b0e5c2dd401b9c760dbc1df4017804a24f200ad0d91279004e2e991230dd6177c2ed80150e6a006c00e803300261774011802502aa253400b8035004e2ecc64d80ca806b2ecc693817f267e351c2db8d2c802f006c00e8025129a055400985dd0066008c00b8735002a3224317832f17664cfc2db8c7e806717740099397003a009400d80170066176c0aa894d190900ce2ee8013272e0074012801b002a00cc2ed8155129a3502019c01b003a25ec0bc817f1766176c89f8ba4804f28d450d84a51415008e09289b0803b004c38a401b8b52007401187350042006a011cb670cd500762ee85db188a0a2c009802523021c544c5401b8c8a0e149a140178bba005c16886ec802f19ac3388649009a49c200ac6330dd5004e2ee90b90ba62bfc28e86ea8023191c3358319127d002e1d189c08013061404640059822306460a800914f600140d98c16801300941ea8ad4800b304435e87192682500a000c01b1ba200246a48015192e00d4009800500021da402a4001802e371c00a80130016365c0088dcb0012352400280011b9e431c2a8896d0356160400e84c3099233b401184c51fda3732011c4c31a8a09545d2839300c900760028009002e431c6a48dc71b9e15444b680150356058c91980111b96006c6e884f7089a325c01a800b1b2e11b43ed87e30fb21dd425486011a7616d46b8927f19d9006e00b8dc7002a004c0048d49000a15f42b585750356373c2b2944e802f004c00080171b9a006c6ac806d19da00246a48105002a325c0028d3b0ed61e5c0b09421042637146e8855705bd006e0098e3f0a0611442be85732876006c6e28dd1002639b46ea88e90eb21d14326871517bd006e0098503002a002c01e8d96802f374c0048d49002a325c01a80130022372c00284ed01ca01bc3ba8801002e35642be85730072374430a8dce802f001400a8c970012352401a80e500de1dac3cb876f0a1e004c0058d97000249b47df82131ae2374428580710035005600980111b96000400b8dcd0046114400a84c7007e0d7c67640158026008c22880150bb6012200ac0130046114402680151ba2009c2ea85d709010056011801d1b9e002c6cb8001009a3e1c0c38d59004a00446e580171b9a13b40048d49000a18546608ab702562e2c3cf85e10b6e20044068b9b1ae214542ce813101be00544eb40278026008c22880171b9a002c6cb821d0a162b8c3088a77006d008e00e8dcf002e37340088dcb001235240028dc700861134262855108da1f6c3f087d90fba36a434e8dd30032166a00ec0170016365c0088005033e394c03c8d0509d225aa00bc0130016365c00b8635033e014465740178026140c0058d97002e38fc0268e390e52061c00e8fb3118e1a2200ec5e10bb63d7a00bcdcf0016365c0048d49000a371c2a88017003a35640c38e5500f2176c2e98ced12464cfc0ee8d70803b005c0048d491b9e371c2a880111b96113402180130a06002c6cb80050002) (ReplayFast.packedGroup 6 0x7d474880030e3e01f4040807f1aee10941a4874a800f3a4403d808100fe33d488285c88007007498d805b000600a42e4807b010201fc67a800700e2343c54d8aca80e30204014807b0006347c2ec8007003a346c3a2808480b7001c0018029003a4c6c03d808101a617249b38d0f010201ec68d8d1f0e8a2332014c01d000e176401480d301a24fb4211807500b601ac25880708053007400385d9000600a42f28071197501d600e80072636107c001801d2636001c2ec8087121e01be03b890280531c8c00e80070bb24c6c01490a500b6444c8f689a500d5016e00e931b000e000c03e807b19ba338466a87450097228c1fe888c8053179400e80070bb2162c17d8071003a4c6c003800300fa01ec1b2837119a900762ec800300fa01ec391801d01860344111821d044e17242f281ff1996331c2c58cd70fa6358c58b8c7b0f9e336a00ec5d9000e000c2f280290a12439c8b2801d0c2100a6391808100f601fc67a85c903aa444c2e580290e1e016c308804b1111016e03d808100fe33d4069850b155a347c68a88bd0cee3472003c5e523061764001800700b61c7c9f693ef05f60bdc7bd83eb1975016e003805b0bb2000c03780bf046212f42fa8ee280df000c2ec800700de3dec03a408780f601fc67c8cf70e8a33ca037c07d00f601fc873929305ee333a003c00300f6016c00385d900fa020403f8cf50b920fb46878e9100de264467485e32706022468d808710763a8441c4089810201ec3a28d1e80df000c03d80810b9201fc67a83ed1a1e06f42ec861100de346c2f18373270607bc67d8ce90856226c2f6889c810f020403d816d02f633242b78d1880b7000c02d81f30b9101be03d80810c22347c68d8745010e247202dc5d90006016c068850900de0bdc84880cd1975016e25e8ee305ee32ec0de8db2808b227c48e8401110d000e2ec8003004a178c03e807f008a42ac4418f2710e1011603e807f00b62202001c04503ea025c04d8307014e003c00180b300fa020403f80a10bb24fbc6bb831d063602246b7922f1b02196445e82950f6a1f441ad93e911aa4214484408983ea176404b80a100fa020403f808911ee4b244884089812e02842f1807d010201fc83b88e6808b07d404d807d010202242f185d901164e0c022809d11a642b4468409d813e0272022c5e3012e026c03e808100fe250414d80451aee0c74622409f80fa020404f88f520ea2e6a04fc08100f642bc86988da813b01f448388f722f6238a047d07511e1022e2ec808b010b0214487408b8bb202140454089813601f403f85d9013a021c047808501122272043c087121d023e0fa85d9013a025c04d808100fe027c04780970141027e04f80a1a17a0bdc1ca8b24813f020484288d123b2235204ec07d0102242c48e90ad11f5024636e8d8e811f1a9c484408d921e022e44e807d00fe02268688b1c810f421446c406d80fa01fc036408580fa01fc03b889b12064344441407780fa020403f90ad0b820f9c4464075897a12fc06884d080e332e42c587232486163417d80d123d901be26884be80db227c48e90d1110d01ae9b5936d03a901866668ce10cf2337a010c02111fe0182033c5db11dd0186010807d0102174c2ed806b120101762ec92c912010086040807d00c2019c02e8901004201ae83a88ee80430184033805d00fa01ec2f1885103ca019c030805d120201ac420806d123e178c03e808100fe17042df85310bd2185c2d28727004206d43aa8221262635ea036c06100ce0174857890080d70184033805d120242ac477802500ce018402e88790bc64664428405d804a22b4855805d010201f42df90ad0bd243c42d1872311e24f4c9c2406780c2243447a90f10b4601968558b9a80c3485c028405da1e2168c437405b9e4e21ba02cc07b0cf219ec68b405180a21764428405180a20156012887880a323e42ea88ee80873c9c445400b845a010c38a800b0cb24b745318bb9034e051a021c0430b2222c402182bd0cb242d416140438e2a002c32c814714be4b740d38b9e801705142f180430e520094021823703661c540a29137056e14fc395800b24920ed2021c2bd004a42cc11b8ab700861a4c2a6404388420ac2019d2c1104100be83d884680572d449088bde80430084015802f003b009400e402f804217842ea8033097242e4031402b8bc2175401082f7197a0eda010d3e30e2a178c028804300420db4393802b02ca08ea015c5a50e4e14ec2c3860f0345008601092f300c5008602885a500860154010872700c600bc015826114fd00be02a8021005e2a0423b930680430084029816680ab1694393853b003e00b49e686a10baa288a021c0510e4e14ec021801f0bc20b9a021c05d00b61c9c29d85e10086042c02a8058808716942f080430e4e009494e8053195604ec0af405d8e4e14ec064405b864e0156153806280a301442ed836b00aa21149ee826501de4cbc03140558bb600942ea805480a314ec2ea85db0e4e1784028826700321b241c38da480b304f400f82cc80af303400a4055976600545608b27177e0e9c5004051832e03e2027c691075901360128ab680973a441de8270809300945524045810a176487340438bc24162019c0c70339006601283d8802f4aec20f4015804a00644bb8017006e423c1458014802f009449e90d9002e)))) (q (q (ReplayFast.packedGroup 6 0x3b0200ec001244d00660009274802f4fc455f4011a59e0102007cbb50022018c00783b3176500460128ab4801f4f8c38f8b99001e2a244b783ab22462ea2007c71f23aa2d12005c1e9001500369178bd08007472c0014007a33e1bfc98640039aae2f42000c0030e2e1cc4000812f05160034008801d128243640034001801a000400187170e621a5445e8697002200740d3885e801b005c8678001803a000c00b84290e56003405a80b10e2e14fc398858f003e101c9ad92110bd2003c3398679004249241dc8031217224fc70f8001003205ac0b0879f102a472411586170bf201342da8e370c6d003e00b80030a7e007434e800f001a02d405880b30da2207c3cd87bd05760ee415081608043000c38b873125ba19e49248020803f000c00f88bd25ba009c0318916804f009c0128868804f0ecc001401f875a00740018011034e29dc431801f21660ecc48b40118006005c01380290e2e1cc4446801d005a10b41fd802f110e46f400888bd25ba2212017c003004e00a438b8731111a007434b8695110a22f46ab8098805b007400b8003069a1bb444383550d2e21544ae8884805301fc7108016804f21fc03e807f21a2005a00ec7150005005e00b801c8043009443a40179126000c01081b30e62009401d801710e9008638b8002802f000c097828b054e005c429401d80060ad4449401780f601fc18a40038006005a003c02510a5000e0108007003a000c83d883c8007001c0128003004e00bc55b4027803a08cc03e807b02520782003d123000d00868c18006803f009443d401d8006212a00bc0211125001e028800310a20084450890120f6001c48640038bbe000a003c07d010241d4033400380060154001800710c2000c03e808100fe005c02e8918802f000c963888b070225042ec89151202069c45e871d236214cc2f188ee800f000c03e807f00860c1c093800321b242cc145908f1229000e0109123002e1764003801d0e3e000c47a85e311b60eac1eb883a8007000c00b85e50bc6020403d807f2156216c4678313212e133c1a68b0311d5007600385d9002e007400f90ab0bc62e6a00fc0170bb2001c00e807d0102178c857808e803b23d448183d7180220ea003c73f0b4600741fd8006803b176400f85ab0039007e2ec801f1d3a005a00fc06511e9007603e8081107641d441c40078bb216ac00e802716be001c748801e800f00942ec8003000e049c03d80291a063434748807b2526342c3a2890f10f6240c8c488f0805307c40f68c0d008e3124259824c804f00942ec8003000e01f403d83f3072a3a4400f8cd3047a34bc2f281fb189235a40bc8c90803f01f441d883d107245ec421401d8b5601f40408d8716be00740f881ed00f2015a00ec08100f6341a00bc0170bb2226a00bc5e321562262003c017000e01f4040807b083e0074013888d080e36240fa8d0e803b01f443e8f211145005e03e801f002e3c8443e4017802e17a4908801e802f01fc00e8017000e00a4025841f1bc500a603f801d002e001c014887d083e101c6f1402980fe005c00e8007083e102c6f14027804e01f403f83e4804f009c00f4017803e009c00b802903e200740f6800700fe107c6cf8d4b005a2d7c6ad816d002900b603f85ab1bc2185c0464029803a007c003807b00fe009c20f8cf2804f101c205887c803f001c446807d00fe012c1f2401d802e000c00e806b0b9e1c8c147401d800638ac355801d11d222f42448dd6803b1aac0018e2b002e007400f80270052001c04681bf00da00b445e86bd00dd00b63908688805347b43558029096a444c9924029a3da1aac29587230cc9009e00186ed0a022db4016895a803f1bac00f801d0d56000c00b802716da16b414291ed2649009e0018007011a4da403d80270052186402c91ed008a1b7c36d8d00808b01ec02287230b563394621932a80b301ec10b806d0dbe338a014c07b004e185467f8d130dbe0112013c07b19fa34443a2804511460d54431401f83ea005a00ec01703ea005c3918003000e0234355807b003a348430a86191a4633ac2d58217188647b4332401d802e01ec0018007011a007428086ab003e14b429289d5018a12d45fe401f80f6009c45e848900b2349200ece2b19de07b400f8d9d0c32376200bc003002e0074180830301a600b48ac401d802e001c001807d00f61aac00e8cdd1b26007c6c686eb079e361436f806c803f1aac871805b289a33c200ec017000638ac03e807b003a00a45b6834101fe007c1be8027117a018402dc4d921c100a634e80290dda438a014c00f016a02cc03e807b199a338466f8cd11ffa19e4804401d802e1aac003800300fa01ec00e8cdb1b221bac03683cf0122360a00ec0170d56000c003808d003a1bac036401d8a26007486788a3112a17b425a889a803b216443184b50bda217200bc07d00fe32ec6be8017005235e4003801d011900a626c85010bb20eda00eccbb00fa01fc00e401780fe01f46bf80070052243c48487450d8635d400b88bc805301f403f8cbb000601cc6bc801d8c3207ec6b34007a636001c9f6871f004a00743048ca6803b001c001801d00524fb430485e5076d00a69f6871f00fa01ec71584250d563a4411493130cea117c0498ccd19c215d492a92d319ad007600393ed0e3e4c6c2e682232226179417d4007800e) (ReplayFast.packedGroup 6 0xeb40129247154900060098007009e0eb435e871900160c1c136805f0002007a002c005000f002c4ae8036800b000c87880130b4e006c339800500322e2a002c1a5156e000c878858f0bca17844fb8007000900661d6800321e219cc2d1843d0009004e699800b8006002c00c8009075a491c0098019003600940dc8ac28027000c00c8009075a002c0118355003600949238ac30026280c3a693d91651008e00c800b003629bc0018009075a00940008a3e803300dc00d80230cc600dc011800b0e3218ec941935b232a101c56d842f1e4a042436686cb02da0062011c00b004a006c5618a3f00460eb402782528047009400d85f11585002e0058022804f2aac001401f8d7a1c643a486e30e8e085413686e50676007a011ca55004600dc0128980804701240018009075a006c5a986bd0e321d2486c8371051619ac847870b21fe2d3200dc01b27c6000a00dc0210046006c01280030e3e460c00a91e70b1e009c4c28643232a2e6c2ef8120804f000c0319183002a00241d68025147e0d5493285ef04662adc2ef89c4803700940018aa51686261400d40238006006c01280210006018c38f867302d6479c2c782a725fe025414e8c4508ca109c32d834d06da1d4c1fd8023004e048421685591685009e029819b220a0c9a011c3351f9209aa010d2bd0005004e00189e323322f042d88014801b19640318ba70396215a005d2170007000c38a800d0016000a006c00d0006009438b87310e6600c400984790bba0ecc97040138e2e1cc4097828b00621194399864700260ecc55880231389004e2ef83b30769003600180250c8e4bdc1d98a3e80070f0c009802116a20eb4001806317be00069238000800700845a8800d00062c9c6cd83de8007004c1d6800d005625045eb8029070e000a006ca6d0042004c1d6803f005e0a2c8478bd7004e003459340278042004c1d68a6d007e00bc145908f004e1d34500402f80260eb40108b511e2244ec18883e1164d00ae01385e51401009e01383db00422d440158ddb177d009e593801300420eb45a8802714da278c5df802b870200ca013c3810042467c5d28b51004e018c5ef84071d32197a013c381233e2e9432f802116a2004c1d68239073a0a2c21a8941069a2f5c6ab8027064500860d28ac1005e2804010930f1749008600983ad004229b40d28ac1005e280401580370bc2176c5ca8bbf184606e401c402b834a2b04465802180422efc01a802a807317541c34035805e0694560930f140100ce8cf802b8bb62e92010c1a5158200ac5eb802117be018c1bf8039164d00860178a01034a2b040108ba502620694034402180562f5c0178a01034a2b040108b27232a048c09490d912f60a2c08583c109ce08ba010c02f07b611140108bb28057004c1d6803317be00ac0314033805e28040d28ac100260eb49f3930f0bda119c5d2402f80260eb42ef8bbf0066018c5ef802f17ae4f9c2f68432805f00cc01b802f164e004c1d681a51582232c127828b034e43cc5e84033834a2b0401981b917ad00ce2f285d90bbe2efc5ca869d005e2c9c00983ad17660e1c9e58bdf0bc604cc2998ba4805f004c1d681a5158200bc5368033006a2f5c006cf110516170c0064035834a2b0401781b9006700d4536402f834a2b0400985df1e2200bc1458bd70bca4c445ca8acf0106423c26985e304b100be1ed8013075a078c015cd571672009e1608bd080270f0c013801300c62f7c38d802f17660e040158f1d1749009e0138013006e00cc31e863b17ae069c5e8402b8056004c0318bdf0e3600bc5d985e30bb628045df93b507f6466420b402b8026018c5ef8b51080e1c6c0178bb30caa009c1b7801300c62f7c019871b006e00bc5d985db174a14cc9fc8bd705ee1f54771803d0bba177c079870b072a0a2460983a0804f004c01b8a6d004a2a72009d0c9004e004c5df802f17662f7c2f6802a80672c9c0f1802700262efc0178033176500d69e28036806711145ef402f878600a62ec80291401008659381a5158228041c1919f004100a698780218baa2e92005c00b006d002601280088037460c00a40098012004c375850f0dda00bc2c785e90b56168c8da82cf0ce2119400a861d00510026376801b0026009414e837706f20d9c017858f0b56168c3918033236a0b3c931922f211e19c4384870b0c922bf423283850b1a00245af817326364a2c1fc803b006a00840ff85e709b6130c2708040804300d400986ed06ee0de41b3802f0b561c8c2d191b524c61c24167922f0c920e142c6931b251600ec385801b053a423c57e8b5f07f205cc012867100121194019858f1dda00840c884c30083010400a83711b62328c0bc8d5080830dc400a8029008618640208ca0808736ac69e8d6a808305e4584403580261bb41bb837906ce00bc2d58723236a498c38482cf245e19241c2858d0076006c33880351dda1baa01dc9911f1500d6376802f0b5646d4931870b00360a74167908f15fa1c8c384922f0c920e142c68b5f06ee0d9c98d928b07f205cc01286710012339c0ff8035054a37fa01ac0131fe500ce16882d5207a19aa017c3d121b500769ad921109fe101c1c0842d085e436474380e704120072016c0330c4500a65cd9215156d009e3938347029e0de43764021820203c43dc86708003000401a401f8002)) (q (ReplayFast.packedGroup 4 0x60058001003a0132005c00b18020052005c0071b4e000a003c001000e2d2c0028bd3004a007455d4007804e00045cf81a5157611f40008b9f034a2aec0018bb90bb22eb496791890029001600080030e3e00840038b4b1772001400a91e70756168c5cf40078006246c0314005a306000a000c00b000e001438c8001003619cc0018a372806293c9a04007800a000400d867300260eb4527930b07f60dc400382e306d2001400092471699001e005801b000219cc52783ad07e21c2c97b8037009e43cc9d486e4800b006c38e800500022f6431f802515864a0c2f18ba70a66176400740058036280c001802515864664987801504922e9a000c001003600945618381000e2d4c38e8005006e002c00883ad21e64cc48d891950516153c9ff8ba71652178c2f0822e8023009456190d905161f549ff8b28800f000400d800321e2163c00280070022280c2ec85e30649004600280370002006c005800705860694561800321e2163c60e8ba7146e0f4c2ed83ad009e00b45e04007834a2b0c2f285e114064c3c5d3400592ba002a000c013075a000c002800721e206942c78001002217642f28ab5002e0a62008c1a5000643c42c789c5002208d431190d50c3e2ac2003c013075a1af438c87490016006c1fd8f7b06e1001600080050026) (q (ReplayFast.packedGroup 2 0x40128aa5000e000c4c28da700290006012800300160eb40048037000a00045618381073a34cc169400b800a00040038ac30016280c2f28001000a2b0c0038bc10016280c00780370db2000c16185250a26178c18b800d08fe37c41eb8014801f0e04a23800680170e04001919f232a2e9c09482c90029) (ReplayFast.packedGroup 1 0x91230005000600180072576001c0018da7000200144f0801523320122002c001159a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35070 : (runProg 6 (evenMask 217) (s35070,get4 s35070 0) p35070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h54 h58 h61 h64 h69 h84 h91 h94 h100 h107 h110 h116 h119
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z705,(R (R Z5000 u36 36) u100 100),Z705,Z705⟩,⟨Z1557,Z5746,Z1557,Z1557⟩,⟨(R u107 Z2428 107),(R Z7781 u119 119),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4383,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z851 65),Z5274,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z6733,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2635 u179 179)⟩,⟨⟨Z386,Z4643,Z386,Z386⟩,⟨(R Z1073 u69 69),Z5407,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2007 71),(R Z6990 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z573,Z4851,Z573,Z573⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5648,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u107 Z2235 107),Z7347,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),Z5038,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u91 91),Z5778,(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z296 u69 69),Z4463,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z899,(R (R Z5328 u36 36) u100 100),Z899,Z899⟩,⟨Z1874,Z6851,Z1874,Z1874⟩,Z2735⟩,⟨⟨Z436,(R (R Z4739 u36 36) u100 100),Z436,Z436⟩,⟨(R Z1123 u94 94),(R (R Z5527 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,(R Z7030 u119 119),Z2072,Z2072⟩,(R u121 Z3046 121)⟩,⟨⟨Z591,Z4884,Z591,Z591⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5668 u36 36) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2269 107),Z7430,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z780,Z5197,Z780,Z780⟩,⟨(R (R Z1654 u94 94) u128 128),Z5826,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z2524 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4502 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z969 u91 91),(R (R Z5361 u36 36) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1923 u69 69),Z6898,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2834⟩,⟨⟨Z478,Z4789,Z478,Z478⟩,⟨(R u71 Z1158 71),(R (R Z5587 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7076,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3211⟩,⟨⟨Z631,Z4933,Z631,Z631⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R Z5692 u36 36) u100 100),(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7568 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z804,(R (R Z5250 u36 36) u100 100),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5856,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z339 7),Z4563,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5381,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u110 Z1961 110),(R Z6931 u119 119),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z2897⟩,⟨⟨(R Z515 u43 43),Z4833,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1209 84),Z5615,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2177,(R (R Z7255 u28 28) u116 116),Z2177,Z2177⟩,Z3322⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z4979 u36 36) u100 100),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5709,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7656,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z5008,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,Z5761,Z1563,Z1563⟩,⟨(R u107 Z2439 107),Z7791,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z268,Z4414,Z268,Z268⟩,⟨Z859,Z5287,Z859,Z859⟩,⟨(R Z1764 u100 100),Z6745,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2661 u116 116) u119 119)⟩,⟨⟨(R u1 Z396 1),Z4659,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1077,Z5414,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z6996 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z578,Z4857,Z578,Z578⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z5655 u36 36) u100 100),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u107 Z2239 107),Z7364,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),Z5042,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5783,Z1606,Z1606⟩,Z2485⟩,⟨⟨(R u7 Z303 7),(R (R Z4475 u36 36) u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z904 84),Z5342,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z452,Z4747,Z452,Z452⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5531 u36 36) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2079 u100 100),(R Z7043 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z595,Z4888,Z595,Z595⟩,⟨Z1322,(R (R Z5680 u36 36) u100 100),Z1322,Z1322⟩,⟨(R u107 Z2275 107),(R (R Z7452 u28 28) u119 119),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4074 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,Z5204,Z787,Z787⟩,⟨Z1659,Z5837,Z1659,Z1659⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4507 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1001 84),Z5367,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,Z6911,Z1931,Z1931⟩,Z2840⟩,⟨⟨Z482,Z4795,Z482,Z482⟩,⟨(R u71 Z1169 71),(R (R Z5592 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z641,Z4942,Z641,Z641⟩,⟨Z1433,(R (R Z5696 u36 36) u100 100),Z1433,Z1433⟩,⟨Z2332,(R Z7590 u28 28),Z2332,Z2332⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4267 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z808,(R (R Z5254 u36 36) u100 100),Z808,Z808⟩,⟨Z1729,Z5862,Z1729,Z1729⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z343 7),Z4578,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1044,Z5393,Z1044,Z1044⟩,⟨(R Z1973 u118 118),Z6940,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z540 u91 91),Z4837,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1217,Z5627,Z1217,Z1217⟩,⟨(R u107 Z2217 107),(R Z7297 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3327⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4987,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5715,Z1484,Z1484⟩,⟨Z2401,(R Z7737 u28 28),Z2401,Z2401⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1582,Z5769,Z1582,Z1582⟩,⟨Z2451,Z7808,Z2451,Z2451⟩⟩,⟨⟨Z272,(R (R Z4422 u36 36) u100 100),Z272,Z272⟩,⟨Z882,Z5294,Z882,Z882⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6769 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2667⟩,⟨⟨(R u65 Z418 65),Z4679,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5509 u36 36) u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2032,Z7004,Z2032,Z2032⟩,Z3018⟩,⟨⟨Z582,Z4864,Z582,Z582⟩,⟨(R u121 Z1271 121),(R (R Z5659 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z7391 u119 119),Z2254,Z2254⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3986,Z35,Z35⟩,⟨Z768,Z5047,Z768,Z768⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5787,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u110 Z2493 110)⟩,⟨⟨(R u7 Z308 7),(R (R Z4486 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z908,(R (R Z5352 u36 36) u100 100),Z908,Z908⟩,⟨Z1900,Z6890,Z1900,Z1900⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨Z459,(R (R Z4772 u36 36) u100 100),Z459,Z459⟩,⟨(R u7 Z1137 7),Z5570,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z7059,Z2083,Z2083⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z599,Z4899,Z599,Z599⟩,⟨(R Z1338 u122 122),(R (R Z5684 u36 36) u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2287,Z7458,Z2287,Z2287⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,Z5233,Z795,Z795⟩,⟨(R u65 Z1689 65),Z5842,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z331 71),Z4523,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),Z5372,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6921,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2848⟩,⟨⟨Z487,Z4813,Z487,Z487⟩,⟨Z1191,(R (R Z5596 u36 36) u100 100),Z1191,Z1191⟩,⟨Z2151,Z7142,Z2151,Z2151⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R Z649 u69 69),Z4948,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1437 84),(R (R Z5700 u36 36) u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2347 u125 125),(R Z7594 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4283,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z814 1),Z5258,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u36 36),Z5868,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 Z363 71),Z4587,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1053,Z5398,Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z6972 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨Z550,(R (R Z4842 u36 36) u100 100),Z550,Z550⟩,⟨Z1223,Z5634,Z1223,Z1223⟩,⟨(R u107 Z2223 107),(R Z7322 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3355⟩,⟨⟨Z683,(R (R Z4991 u36 36) u100 100),Z683,Z683⟩,⟨(R (R Z1495 u94 94) u125 125),Z5730,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2409,(R Z7743 u28 28),Z2409,Z2409⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z736 71),Z5020,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1594,Z5773,Z1594,Z1594⟩,⟨Z2463,(R Z7831 u119 119),Z2463,Z2463⟩⟩,⟨⟨Z292,Z4431,Z292,Z292⟩,⟨(R u84 Z891 84),Z5302,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u107 Z1805 107),(R Z6841 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u65 Z427 65),Z4715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,(R (R Z5522 u36 36) u100 100),Z1103,Z1103⟩,⟨(R Z2055 u36 36),Z7023,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3029 57)⟩,⟨⟨Z587,Z4876,Z587,Z587⟩,⟨Z1288,(R (R Z5664 u36 36) u100 100),Z1288,Z1288⟩,⟨(R (R Z2264 u36 36) u43 43),Z7418,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z774,Z5054,Z774,Z774⟩,⟨Z1638,Z5819,Z1638,Z1638⟩,Z2507⟩,⟨⟨(R u7 Z314 7),(R (R Z4491 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u27 Z935 27),(R (R Z5357 u36 36) u100 100),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1919 u69 69),Z6894,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2827⟩,⟨⟨Z469,Z4777,Z469,Z469⟩,⟨(R u7 Z1145 7),Z5580,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2105 u43 43),(R Z7072 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z624,(R (R Z4925 u36 36) u100 100),Z624,Z624⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R Z5688 u36 36) u100 100),(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨Z2313,(R Z7491 u28 28),Z2313,Z2313⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z800,Z5245,Z800,Z800⟩,⟨(R u65 Z1698 65),Z5850,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2560⟩,⟨⟨(R u7 Z335 7),Z4551,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5377,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,Z2878⟩,⟨⟨Z491,(R (R Z4826 u36 36) u100 100),Z491,Z491⟩,⟨(R Z1203 u20 20),Z5602,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7217 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨Z653,Z4966,Z653,Z653⟩,⟨(R Z1443 u91 91),(R (R Z5704 u36 36) u100 100),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7626 u119 119),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3613⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4307,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z843 65),Z5269,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z6713,Z1755,Z1755⟩,Z2620⟩,⟨⟨(R u71 Z367 71),Z4635,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1064,Z5402,Z1064,Z1064⟩,⟨(R u7 Z1993 7),(R Z6981 u119 119),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z557,(R (R Z4846 u36 36) u100 100),Z557,Z557⟩,⟨(R u84 Z1227 84),Z5639,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2230 107),Z7338,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3373⟩,⟨⟨(R u110 Z691 110),(R (R Z4996 u36 36) u100 100),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R Z1499 u125 125),Z5736,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2423 u43 43),(R (R Z7764 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R (R Z5001 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u27 Z1558 27),Z5748,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u107 Z2433 107),Z7787,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z247,Z4391,Z247,Z247⟩,⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),(R Z6738 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2655⟩,⟨⟨Z387,Z4647,Z387,Z387⟩,⟨(R Z1074 u69 69),Z5408,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2010 71),(R Z6992 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z574,Z4852,Z574,Z574⟩,⟨(R u57 Z1242 57),Z5650,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2236 107),Z7348,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z5039,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1603,Z5779,Z1603,Z1603⟩,(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z297 u69 69),Z4467,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z901 84),Z5334,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1877,Z6853,Z1877,Z1877⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z440,Z4741,Z440,Z440⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5528 u36 36) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2076,(R Z7033 u119 119),Z2076,Z2076⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z592,Z4885,Z592,Z592⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5669 u36 36) u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2271 107),(R Z7446 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4047,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z782,Z5198,Z782,Z782⟩,⟨(R (R Z1655 u94 94) u128 128),Z5830,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z2525 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4503 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),(R (R Z5362 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R Z6899 u116 116),Z1924,Z1924⟩,Z2836⟩,⟨⟨Z479,Z4791,Z479,Z479⟩,⟨(R u71 Z1161 71),(R (R Z5588 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7077,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3228⟩,⟨⟨Z632,Z4935,Z632,Z632⟩,⟨(R (R u27 Z1367 27) u155 155),(R (R Z5693 u36 36) u100 100),(R (R u27 Z1367 27) u155 155),(R (R u27 Z1367 27) u155 155)⟩,⟨(R u110 Z2323 110),(R Z7578 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4251,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z805,(R (R Z5251 u36 36) u100 100),Z805,Z805⟩,⟨Z1706,Z5858,Z1706,Z1706⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),Z4567,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1023,Z5390,Z1023,Z1023⟩,⟨Z1963,Z6935,Z1963,Z1963⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u107 Z523 107),Z4834,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1212,Z5616,Z1212,Z1212⟩,⟨(R u110 Z2180 110),(R (R Z7256 u28 28) u119 119),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3323⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4981,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5710,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7657,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1566 27),Z5764,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u107 Z2440 107),(R Z7793 u119 119),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z269,Z4415,Z269,Z269⟩,⟨Z864,Z5290,Z864,Z864⟩,⟨Z1765,Z6749,Z1765,Z1765⟩,(R (R Z2662 u116 116) u119 119)⟩,⟨⟨(R u1 Z398 1),Z4663,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,Z5415,Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z6998 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z579,Z4860,Z579,Z579⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5656 u36 36) u100 100),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u107 Z2240 107),(R Z7375 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,Z5043,Z758,Z758⟩,⟨Z1614,Z5784,Z1614,Z1614⟩,Z2487⟩,⟨⟨(R u7 Z304 7),(R (R Z4482 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z905 84),Z5344,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1894,Z6887,Z1894,Z1894⟩,Z2764⟩,⟨⟨Z453,Z4748,Z453,Z453⟩,⟨Z1129,Z5549,Z1129,Z1129⟩,⟨Z2080,Z7049,Z2080,Z2080⟩,Z3071⟩,⟨⟨Z596,Z4892,Z596,Z596⟩,⟨Z1328,(R (R Z5681 u36 36) u100 100),Z1328,Z1328⟩,⟨(R u107 Z2278 107),Z7455,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4075 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z790,Z5206,Z790,Z790⟩,⟨(R u1 Z1663 1),Z5838,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4510 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1002 84),Z5368,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z6917,Z1937,Z1937⟩,Z2842⟩,⟨⟨Z483,Z4796,Z483,Z483⟩,⟨(R u71 Z1172 71),(R (R Z5593 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z7109,Z2136,Z2136⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z644,Z4945,Z644,Z644⟩,⟨(R u84 Z1434 84),(R (R Z5697 u36 36) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2334,(R Z7591 u28 28),Z2334,Z2334⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z4270,Z141,Z141⟩,⟨Z809,(R (R Z5255 u36 36) u100 100),Z809,Z809⟩,⟨Z1732,Z5864,Z1732,Z1732⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 Z344 7),Z4579,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1046,Z5394,Z1046,Z1046⟩,⟨Z1977,(R Z6945 u119 119),Z1977,Z1977⟩,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z546,(R (R Z4838 u36 36) u100 100),Z546,Z546⟩,⟨(R u84 Z1219 84),Z5630,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2220 107),Z7298,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3351⟩,⟨⟨Z679,Z4988,Z679,Z679⟩,⟨Z1485,Z5716,Z1485,Z1485⟩,⟨Z2403,(R (R Z7739 u28 28) u116 116),Z2403,Z2403⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z5017,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1583,Z5770,Z1583,Z1583⟩,⟨Z2454,(R Z7810 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z288,(R (R Z4423 u36 36) u100 100),Z288,Z288⟩,⟨(R Z885 u20 20),Z5296,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6783 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2668⟩,⟨⟨(R u65 Z421 65),Z4686,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2044,Z7005,Z2044,Z2044⟩,(R u57 Z3019 57)⟩,⟨⟨Z583,Z4865,Z583,Z583⟩,⟨(R u121 Z1279 121),(R (R Z5660 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z7396 u119 119),Z2255,Z2255⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4002 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z770,Z5049,Z770,Z770⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5788,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,(R u110 Z2495 110)⟩,⟨⟨(R u7 Z309 7),(R (R Z4487 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z910,(R (R Z5353 u36 36) u100 100),Z910,Z910⟩,⟨Z1903,(R Z6891 u28 28),Z1903,Z1903⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z460,Z4773,Z460,Z460⟩,⟨(R u7 Z1139 7),Z5575,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z7061,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z609,Z4901,Z609,Z609⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5685 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2294 u100 100),Z7470,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4191,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z796,Z5234,Z796,Z796⟩,⟨(R u65 Z1692 65),Z5845,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z332 71),Z4527,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1010 84),Z5374,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6922 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2849⟩,⟨⟨Z488,(R (R Z4814 u36 36) u100 100),Z488,Z488⟩,⟨Z1196,(R (R Z5597 u36 36) u100 100),Z1196,Z1196⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7158,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R Z650 u69 69),Z4949,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u84 Z1438 84),(R (R Z5701 u36 36) u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3548⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4286,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z817 1),Z5260,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1738 u36 36),Z5869,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2613⟩,⟨⟨(R u71 Z364 71),Z4621,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1054,Z5399,Z1054,Z1054⟩,⟨(R u7 Z1987 7),Z6973,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z551,(R (R Z4843 u36 36) u100 100),Z551,Z551⟩,⟨Z1224,Z5635,Z1224,Z1224⟩,⟨(R u107 Z2224 107),(R Z7333 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3357⟩,⟨⟨(R u110 Z685 110),(R (R Z4992 u36 36) u100 100),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5732,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2411,(R (R Z7753 u28 28) u119 119),Z2411,Z2411⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z739 71),Z5034,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,Z5774,Z1595,Z1595⟩,⟨Z2472,(R Z7835 u116 116),Z2472,Z2472⟩⟩,⟨⟨Z293,Z4439,Z293,Z293⟩,⟨(R u84 Z892 84),Z5308,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u107 Z1808 107),(R Z6844 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u65 Z428 65),Z4722,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,(R (R Z5524 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2059,Z7024,Z2059,Z2059⟩,(R u57 (R u27 Z3031 27) 57)⟩,⟨⟨Z588,Z4880,Z588,Z588⟩,⟨Z1296,(R (R Z5665 u36 36) u100 100),Z1296,Z1296⟩,⟨(R (R Z2266 u36 36) u43 43),Z7419,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4019,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z777,Z5055,Z777,Z777⟩,⟨Z1640,Z5820,Z1640,Z1640⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4494 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z940 u20 20),(R (R Z5358 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u69 69),Z6895,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2828⟩,⟨⟨Z470,Z4782,Z470,Z470⟩,⟨(R u7 Z1146 7),Z5582,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7073,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z625,Z4926,Z625,Z625⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R Z5689 u36 36) u100 100),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7502 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z801,Z5246,Z801,Z801⟩,⟨(R u65 Z1700 65),Z5851,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2563⟩,⟨⟨(R u7 Z336 7),Z4559,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5378,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u110 Z1955 110),Z6927,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z2884⟩,⟨⟨Z492,Z4827,Z492,Z492⟩,⟨(R Z1205 u20 20),Z5606,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2166,Z7229,Z2166,Z2166⟩,Z3317⟩,⟨⟨Z654,(R (R Z4967 u36 36) u100 100),Z654,Z654⟩,⟨Z1447,(R (R Z5705 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7630 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4311,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z845 65),Z5270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z6715,Z1757,Z1757⟩,Z2623⟩,⟨⟨(R u71 Z368 71),Z4639,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1067,Z5403,Z1067,Z1067⟩,⟨(R u7 Z1995 7),Z6986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z559,(R (R Z4847 u36 36) u100 100),Z559,Z559⟩,⟨Z1228,Z5641,Z1228,Z1228⟩,⟨(R u107 Z2232 107),Z7339,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3375⟩,⟨⟨(R u110 Z693 110),(R (R Z4997 u36 36) u100 100),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨Z2425,(R (R (R Z7768 u28 28) u116 116) u119 119),Z2425,Z2425⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5006,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u27 Z1559 27),Z5750,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2437,Z7788,Z2437,Z2437⟩⟩,⟨⟨Z265,Z4399,Z265,Z265⟩,⟨(R u65 Z854 65),Z5276,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z6742,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2659⟩,⟨⟨(R u1 Z389 1),Z4649,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1075 u69 69),Z5412,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2012 71),(R Z6993 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z576,Z4853,Z576,Z576⟩,⟨(R u57 Z1245 57),Z5652,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2237 107),Z7350,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u91 91),Z5780,(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u110 Z2482 110)⟩,⟨⟨(R Z298 u69 69),(R (R Z4473 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z902 84),(R (R Z5340 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z6884,Z1879,Z1879⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z446,Z4745,Z446,Z446⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5529 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2077 u100 100),(R (R Z7036 u116 116) u119 119),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨Z593,Z4886,Z593,Z593⟩,⟨Z1316,(R (R Z5670 u36 36) u100 100),Z1316,Z1316⟩,⟨(R u107 Z2272 107),(R Z7447 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z783,Z5200,Z783,Z783⟩,⟨(R (R Z1656 u94 94) u128 128),Z5833,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4505 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z998 84),Z5365,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,(R Z6900 u119 119),Z1925,Z1925⟩,Z2838⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨(R u71 Z1163 71),(R (R Z5590 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7078,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3231⟩,⟨⟨Z635,(R (R Z4940 u36 36) u100 100),Z635,Z635⟩,⟨(R u84 Z1431 84),(R (R Z5694 u36 36) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u110 Z2325 110),(R Z7588 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4265 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,(R (R Z5252 u36 36) u100 100),Z806,Z806⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),Z4574,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1024,Z5391,Z1024,Z1024⟩,⟨(R u110 Z1965 110),Z6937,(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u107 Z526 107),Z4835,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1213 84),Z5625,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2186 u122 122),Z7279,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3325⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4984,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5711,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7659 u119 119),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),Z5011,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u27 Z1571 27),Z5766,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u107 Z2444 107),(R (R Z7796 u116 116) u119 119),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z270,Z4419,Z270,Z270⟩,⟨Z869,Z5291,Z869,Z869⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6754 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u1 Z402 1),Z4667,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1082,Z5416,Z1082,Z1082⟩,⟨(R Z2024 u119 119),(R (R Z7000 u28 28) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u121 Z2963 121)⟩,⟨⟨Z580,Z4862,Z580,Z580⟩,⟨(R u121 Z1268 121),(R (R Z5657 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2241 107),Z7389,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z761,Z5045,Z761,Z761⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5785,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2489⟩,⟨⟨(R u7 Z305 7),(R (R Z4483 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z906 84),Z5345,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1895,Z6888,Z1895,Z1895⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨Z456,Z4749,Z456,Z456⟩,⟨(R u7 Z1132 7),Z5564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),Z7053,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3079⟩,⟨⟨Z597,Z4893,Z597,Z597⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5682 u36 36) u100 100),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2280,Z7456,Z2280,Z2280⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z791,Z5222,Z791,Z791⟩,⟨(R u1 Z1666 1),Z5839,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4511 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),Z5369,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6919,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2843⟩,⟨⟨Z485,Z4797,Z485,Z485⟩,⟨Z1182,(R (R Z5594 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2140,(R Z7133 u28 28),Z2140,Z2140⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z646 u69 69),Z4946,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 Z1435 84),(R (R Z5698 u36 36) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z7592 u28 28),Z2336,Z2336⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4274,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z810,(R (R Z5256 u36 36) u100 100),Z810,Z810⟩,⟨(R Z1734 u36 36),Z5866,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨(R u71 Z361 71),Z4582,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1049,Z5395,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z6961 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z547,(R (R Z4839 u36 36) u100 100),Z547,Z547⟩,⟨(R u84 Z1220 84),Z5632,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2221 107),Z7300,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3352⟩,⟨⟨Z680,Z4989,Z680,Z680⟩,⟨Z1487,Z5725,Z1487,Z1487⟩,⟨Z2404,(R (R Z7740 u28 28) u119 119),Z2404,Z2404⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z5018,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,Z5771,Z1588,Z1588⟩,⟨Z2459,(R Z7815 u116 116),Z2459,Z2459⟩⟩,⟨⟨Z289,Z4427,Z289,Z289⟩,⟨(R Z887 u20 20),Z5297,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1791 u43 43),Z6789,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2671⟩,⟨⟨(R u65 Z422 65),Z4687,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2052 u36 36),Z7016,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z585,Z4866,Z585,Z585⟩,⟨(R u121 Z1280 121),(R (R Z5661 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,Z7407,Z2258,Z2258⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,Z5052,Z771,Z771⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5817,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2498⟩,⟨⟨(R u7 Z310 7),(R (R Z4489 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z915,(R (R Z5355 u36 36) u100 100),Z915,Z915⟩,⟨Z1905,Z6892,Z1905,Z1905⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨Z461,Z4774,Z461,Z461⟩,⟨(R u7 Z1141 7),Z5576,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z7068,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z620,Z4903,Z620,Z620⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5686 u36 36) u100 100),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2295,(R Z7477 u116 116),Z2295,Z2295⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z797,(R (R Z5235 u36 36) u100 100),Z797,Z797⟩,⟨(R u65 Z1694 65),Z5848,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4539,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1013 84),Z5375,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1951,Z6923,Z1951,Z1951⟩,Z2850⟩,⟨⟨Z489,Z4824,Z489,Z489⟩,⟨Z1197,Z5598,Z1197,Z1197⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7192 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4950,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1439,(R (R Z5702 u36 36) u100 100),Z1439,Z1439⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7596 u28 28) u119 119),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4291,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u1 Z823 1),Z5261,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5871,Z1744,Z1744⟩,Z2618⟩,⟨⟨(R u71 Z365 71),Z4623,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1056,Z5400,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6976,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z553,(R (R Z4844 u36 36) u100 100),Z553,Z553⟩,⟨(R u84 Z1225 84),Z5636,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2226 107),Z7334,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3359⟩,⟨⟨(R u110 Z687 110),(R (R Z4994 u36 36) u100 100),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5734,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2415,(R Z7754 u28 28),Z2415,Z2415⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u91 91),Z5775,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7852 u116 116) u119 119),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z294 u69 69),Z4443,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z894 84),Z5309,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),(R (R Z6846 u28 28) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2719⟩,⟨⟨(R u65 Z430 65),Z4727,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1108,(R (R Z5525 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2064,(R Z7025 u116 116),Z2064,Z2064⟩,(R u57 (R u27 Z3033 27) 57)⟩,⟨⟨Z589,Z4881,Z589,Z589⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5666 u36 36) u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z7422 u119 119),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4023,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z778,Z5056,Z778,Z778⟩,⟨Z1649,Z5821,Z1649,Z1649⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4495 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z947 84),(R (R Z5359 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u69 69),Z6896,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2830⟩,⟨⟨Z472,(R (R Z4787 u36 36) u100 100),Z472,Z472⟩,⟨(R u7 Z1148 7),Z5584,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z7074,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R Z5690 u36 36) u100 100),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7529 u28 28) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z802,(R (R Z5247 u36 36) u100 100),Z802,Z802⟩,⟨(R u65 Z1701 65),Z5852,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2576⟩,⟨⟨(R u7 Z337 7),Z4561,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5379,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,Z6929,Z1957,Z1957⟩,Z2885⟩,⟨⟨Z493,Z4828,Z493,Z493⟩,⟨Z1206,Z5612,Z1206,Z1206⟩,⟨Z2171,(R Z7250 u28 28),Z2171,Z2171⟩,Z3318⟩,⟨⟨Z657,Z4977,Z657,Z657⟩,⟨Z1461,(R (R Z5706 u36 36) u100 100),Z1461,Z1461⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7631 u119 119),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4371,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z847 65),Z5272,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,Z2630⟩,⟨⟨(R u71 Z369 71),Z4641,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1070 u69 69),Z5404,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1996 7),Z6987,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z561,(R (R Z4848 u36 36) u100 100),Z561,Z561⟩,⟨Z1232,Z5642,Z1232,Z1232⟩,⟨(R u107 Z2233 107),Z7340,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3376⟩,⟨⟨(R u110 Z696 110),(R (R Z4998 u36 36) u100 100),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u27 Z1554 27),Z5741,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2426 u43 43),(R Z7775 u119 119),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3726,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),Z5007,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u27 Z1560 27),Z5752,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u107 Z2438 107),(R Z7790 u119 119),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z267,Z4411,Z267,Z267⟩,⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z6744,Z1763,Z1763⟩,(R (R Z2660 u116 116) u119 119)⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5413,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6995 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z577,Z4856,Z577,Z577⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5653 u36 36) u100 100),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u107 Z2238 107),(R Z7356 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z749 71),Z5041,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u91 91),Z5781,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R u110 Z2484 110)⟩,⟨⟨(R u7 Z302 7),(R (R Z4474 u36 36) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z903 84),Z5341,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z6885,Z1885,Z1885⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨Z450,Z4746,Z450,Z450⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5530 u36 36) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),Z7038,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z594,Z4887,Z594,Z594⟩,⟨Z1317,(R (R Z5671 u36 36) u100 100),Z1317,Z1317⟩,⟨(R u107 Z2274 107),(R Z7449 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z785,Z5201,Z785,Z785⟩,⟨(R (R Z1658 u94 94) u128 128),Z5835,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4506 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z5366,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z6901,Z1928,Z1928⟩,Z2839⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨(R u71 Z1167 71),(R (R Z5591 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z7079,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z637,Z4941,Z637,Z637⟩,⟨Z1432,(R (R Z5695 u36 36) u100 100),Z1432,Z1432⟩,⟨(R u110 Z2330 110),(R Z7589 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4266 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z807,(R (R Z5253 u36 36) u100 100),Z807,Z807⟩,⟨Z1717,Z5861,Z1717,Z1717⟩,Z2596⟩,⟨⟨(R u7 Z342 7),Z4575,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,Z5392,Z1032,Z1032⟩,⟨(R u110 Z1968 110),Z6939,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u107 Z532 107),Z4836,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1215 84),Z5626,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2216 107),Z7295,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3326⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4986,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5713,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u110 Z2396 110),(R Z7734 u28 28),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1581,Z5768,Z1581,Z1581⟩,⟨(R u107 Z2446 107),(R Z7806 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z271,(R (R Z4421 u36 36) u100 100),Z271,Z271⟩,⟨Z873,Z5292,Z873,Z873⟩,⟨(R Z1788 u36 36),Z6760,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2664 u116 116) u119 119)⟩,⟨⟨(R u65 Z415 65),Z4671,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1088,Z5417,Z1088,Z1088⟩,⟨Z2030,Z7003,Z2030,Z2030⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z581,Z4863,Z581,Z581⟩,⟨(R u121 Z1270 121),(R (R Z5658 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z7390 u116 116),Z2242,Z2242⟩,Z3413⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z764,Z5046,Z764,Z764⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5786,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u110 Z2491 110)⟩,⟨⟨(R u7 Z306 7),(R (R Z4485 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z907,Z5346,Z907,Z907⟩,⟨Z1897,Z6889,Z1897,Z1897⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨Z457,Z4750,Z457,Z457⟩,⟨(R u7 Z1135 7),Z5566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),(R Z7058 u28 28),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z598,Z4896,Z598,Z598⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5683 u36 36) u100 100),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2284,Z7457,Z2284,Z2284⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z794,(R (R Z5223 u36 36) u100 100),Z794,Z794⟩,⟨(R u1 Z1672 1),Z5841,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z330 71),Z4515,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),Z5371,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6920,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z2847⟩,⟨⟨Z486,Z4798,Z486,Z486⟩,⟨Z1184,(R (R Z5595 u36 36) u100 100),Z1184,Z1184⟩,⟨Z2145,Z7140,Z2145,Z2145⟩,Z3256⟩,⟨⟨(R Z647 u69 69),Z4947,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1436,(R (R Z5699 u36 36) u100 100),Z1436,Z1436⟩,⟨Z2339,(R Z7593 u28 28),Z2339,Z2339⟩,Z3546⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4275,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z811,(R (R Z5257 u36 36) u100 100),Z811,Z811⟩,⟨(R Z1735 u36 36),Z5867,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u71 Z362 71),Z4583,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1051,Z5397,Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z6970 u119 119),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2927 u116 116) u118 118) u119 119)⟩,⟨⟨Z548,(R (R Z4841 u36 36) u100 100),Z548,Z548⟩,⟨(R u84 Z1221 84),Z5633,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2222 107),Z7314,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3353⟩,⟨⟨(R u110 Z682 110),Z4990,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1490,Z5726,Z1490,Z1490⟩,⟨Z2405,(R Z7742 u28 28),Z2405,Z2405⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),Z5019,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,Z5772,Z1589,Z1589⟩,⟨Z2461,(R Z7830 u116 116),Z2461,Z2461⟩⟩,⟨⟨Z290,Z4430,Z290,Z290⟩,⟨(R Z888 u20 20),Z5301,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1802 107),(R Z6808 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2677⟩,⟨⟨(R u65 Z424 65),Z4691,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5521 u36 36) u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2053 u36 36),(R Z7021 u119 119),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 (R u27 Z3022 27) 57)⟩,⟨⟨Z586,Z4867,Z586,Z586⟩,⟨(R Z1282 u91 91),(R (R Z5662 u36 36) u100 100),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2261,(R Z7413 u28 28),Z2261,Z2261⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z772,Z5053,Z772,Z772⟩,⟨Z1637,Z5818,Z1637,Z1637⟩,(R Z2505 u128 128)⟩,⟨⟨(R u7 Z312 7),(R (R Z4490 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z917,(R (R Z5356 u36 36) u100 100),Z917,Z917⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,Z2826⟩,⟨⟨Z462,Z4776,Z462,Z462⟩,⟨(R u7 Z1143 7),Z5579,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z7069,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z621,Z4921,Z621,Z621⟩,⟨(R u27 Z1358 27),(R (R Z5687 u36 36) u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2310,(R Z7484 u116 116),Z2310,Z2310⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4206 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z798,Z5237,Z798,Z798⟩,⟨(R u65 Z1695 65),Z5849,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2556⟩,⟨⟨Z334,Z4545,Z334,Z334⟩,⟨(R u84 Z1017 84),Z5376,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u110 Z1952 110),Z6925,(R u110 Z1952 110),(R u110 Z1952 110)⟩,Z2851⟩,⟨⟨Z490,Z4825,Z490,Z490⟩,⟨Z1202,Z5601,Z1202,Z1202⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7198,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨Z652,Z4951,Z652,Z652⟩,⟨(R u84 Z1440 84),(R (R Z5703 u36 36) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7615,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3551⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4306,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5872,Z1746,Z1746⟩,Z2619⟩,⟨⟨(R u71 Z366 71),Z4627,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1058,Z5401,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6979,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z555,(R (R Z4845 u36 36) u100 100),Z555,Z555⟩,⟨(R u84 Z1226 84),Z5637,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2228 107),Z7337,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3372⟩,⟨⟨Z689,(R (R Z4995 u36 36) u100 100),Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),Z5735,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2417,(R (R Z7761 u28 28) u116 116),Z2417,Z2417⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u91 91),Z5777,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z295 u69 69),Z4459,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z897,Z5312,Z897,Z897⟩,⟨Z1871,(R (R Z6847 u28 28) u119 119),Z1871,Z1871⟩,Z2731⟩,⟨⟨(R u65 Z431 65),Z4731,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R (R Z5526 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2070,(R Z7026 u119 119),Z2070,Z2070⟩,(R u121 Z3045 121)⟩,⟨⟨Z590,Z4883,Z590,Z590⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5667 u36 36) u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2268 u36 36),Z7425,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z779,(R (R Z5196 u36 36) u100 100),Z779,Z779⟩,⟨(R Z1653 u94 94),Z5822,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4501 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z950 84),(R (R Z5360 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u69 69),Z6897,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2832⟩,⟨⟨Z476,Z4788,Z476,Z476⟩,⟨(R u7 Z1149 7),Z5586,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z7075,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨Z629,Z4931,Z629,Z629⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R Z5691 u36 36) u100 100),(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7538 u119 119),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z803,(R (R Z5248 u36 36) u100 100),Z803,Z803⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z338 7),Z4562,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5380,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u110 Z1959 110),(R Z6930 u116 116),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2888⟩,⟨⟨(R u27 Z499 27),Z4831,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R Z1207 u20 20),Z5613,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u110 Z2175 110),(R Z7253 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3321⟩,⟨⟨Z663,Z4978,Z663,Z663⟩,⟨Z1464,(R (R Z5707 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7633 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4375 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z849 65),Z5273,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z6732,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2632⟩,⟨⟨(R u71 Z370 71),Z4642,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1072 u69 69),Z5406,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1997 7),Z6988,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z564,Z4849,Z564,Z564⟩,⟨Z1235,Z5645,Z1235,Z1235⟩,⟨(R u107 Z2234 107),(R Z7342 u119 119),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3380⟩,⟨⟨(R Z699 u94 94),(R (R Z4999 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1556,Z5745,Z1556,Z1556⟩,⟨(R Z2427 u43 43),Z7779,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35070 ok35070)
